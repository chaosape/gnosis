import Verifier.Limits
import Verifier.ChainRegistry
import Verifier.ServiceTrace

/-! A finite service schedule must have an actual model execution.
The memory and output projections share the exact entry calls. Argument
probes before the schedule are checked separately against the initial view.
The environment chooses file contents, opening results and output replies. -/
namespace Gnosis.Verifier.Stream.Schedule
open Gnosis.Language Gnosis.Libraries
open WindowAdapter Symbolic.Resource

structure Handles where
  count : Nat
  selected : Bool := false
  inputs : List Int32 := []

def Handles.readable (s : Handles) (fd : Int32) := fd == 0 || s.inputs.contains fd

def destination (fd : Int32) := fd == 1 || fd == 2

def handle (s : Handles) : StreamCall -> Option Handles
  | .mk .selectInputs [.i32 first] (.i32 n) => do
    let k := first.toInt
    if s.selected || k < 1 || k > s.count + (1 : Int) then
      guard (n == -1)
      return s
    let left := s.count + 1 - k.toNat
    guard (n.toInt == (left : Int))
    return {s with count := left, selected := true}
  | .mk .openInput [.i32 index] (.i32 fd) => do
    guard (index > 0 && index.toInt.toNat <= s.count)
    if fd == -1 then return s
    guard (fd >= 3 && !s.inputs.contains fd)
    return {s with inputs := fd :: s.inputs}
  | .mk .close [.i32 fd] (.i32 status) => do
    guard (s.inputs.contains fd && (status == 0 || status == -1))
    return {s with inputs := s.inputs.erase fd}
  | .mk .read (.i32 fd :: _) _ => do guard (s.readable fd); return s
  | .mk .write (.i32 fd :: _) _ | .mk .putByte (.i32 fd :: _) _
  | .mk .putInt (.i32 fd :: _) _ => do guard (destination fd); return s
  | .mk .report [.i32 i] .unit => do guard (i >= 0 && i.toInt.toNat <= s.count); return s
  | .mk .newBuffer .. | .mk .freeBuffer .. | .mk .bufferByte .. => some s
  | _ => none

/-- A linear descriptor cannot be closed twice or aliased by a second
open. Closing consumes the handle even when close reports an error. -/
theorem close_owns {s t : Handles} {fd status : Int32}
    (ok : handle s (.mk .close [.i32 fd] (.i32 status)) = some t) :
    List.Mem fd s.inputs /\ t.inputs = s.inputs.erase fd := by
  simp [handle,guard,bind,Option.bind] at ok
  split at ok <;> simp_all
  subst t
  rename_i h
  exact .intro h.1 rfl

/-- The first observation constrains an unknown input byte. Later
observations are checked against that same byte by Linked.run. -/
private def hints (i : Int64) : Calls -> List (Prod Nat UInt8)
  | [] => []
  | .mk .read [.i32 _,.i64 j,.i64 _] _ :: cs => if i == j then [] else hints i cs
  | .mk .bufferByte [.i64 j,.i64 off] (.i64 b) :: cs =>
    if i == j then (off.toInt.toNat,b.toInt.toNat.toUInt8) :: hints i cs else hints i cs
  | _ :: cs => hints i cs

-- Bound concrete replay storage before materializing any block.
def budget : Nat := Limits.payload

private def command (tail : Calls) : StreamCall -> Except String Command
  | .mk .newBuffer [.i64 n] (.i64 r) => do
    if r == -1 then return .refuse n
    if n.toInt.toNat > budget then throw "execution replay buffer budget exceeded"
    return .alloc n.toInt.toNat
  | .mk .freeBuffer [.i64 i] .unit => return .free i.toInt.toNat
  | .mk .bufferByte [.i64 i,.i64 off] _ => return .load i.toInt.toNat off.toInt.toNat
  | .mk .read [.i32 fd,.i64 i,.i64 n] (.i64 r) => do
    if r.toInt.toNat > budget then throw "execution replay payload budget exceeded"
    let known := hints i tail
    let bytes := (List.range r.toInt.toNat).map fun k => (known.lookup k).getD 0
    return .read fd i.toInt.toNat n.toInt.toNat bytes r
  | .mk .write [.i32 fd,.i64 i,.i64 off,.i64 n] (.i64 r) =>
    return .write fd i.toInt.toNat off.toInt.toNat n.toInt.toNat r
  | _ => throw "unsupported memory operation"

private def commands : Calls -> Except String (List Command)
  | [] => return []
  | c :: cs => do
    if memory c then return (<- command cs c) :: (<- commands cs)
    commands cs

def Legal (argc : Nat) (cs : Calls) :=
  (exists t, cs.foldlM handle {count := argc} = some t /\ t.inputs = []) /\
  OutputTrace.Guarantee cs /\
  exists cmds t, Linked.run ceiling {} cmds = some (cs.filter memory,t) /\ t.nodes = []

private def outputs : (cs : Calls) -> Except String (PLift (OutputTrace.Valid cs))
  | [] => return .up (fun _ h => nomatch h)
  | c :: cs => do
    have dec : Decidable (OutputTrace.Good c) := by
      cases c with
      | mk op args v =>
        cases op <;> simp only [OutputTrace.Good] <;>
          repeat' first | split | infer_instance
    if yes : OutputTrace.Good c then
      let .up tail <- outputs cs
      return .up (by
        intro e h
        cases h with
        | head => exact yes
        | tail _ h => exact tail _ h)
    throw "invalid output request or reply"

/-- The finite replay checker can supply a 64-bit address witness.
Keep this separate from legality for unrestricted model executions. -/
def small : Command -> Bool
  | .alloc n => decide (n <= budget)
  | _ => true

def Representable (cs : Calls) :=
  exists xs t, Linked.run ceiling {} xs = some (cs.filter memory,t) /\ t.nodes = [] /\
    xs.length < 2^32 - 1 /\ xs.all small = true

def checkSized (argc : Nat) (cs : Calls) :
    Except String (PLift (Legal argc cs /\ Representable cs)) := do
  let .up out <- outputs cs
  match h : cs.foldlM handle {count := argc} with
  | none => throw "invalid descriptor or argument view transition"
  | some endState =>
    if clean : endState.inputs = [] then
      let cmds <- commands cs
      if size : cmds.length < 2^32 - 1 /\ cmds.all small = true then
        match run : Linked.run ceiling {} cmds with
        | none => throw "invalid memory transition in execution schedule"
        | some (events,t) =>
          if ok : events = cs.filter memory /\ t.nodes = [] then
            have path : Linked.run ceiling {} cmds = some (cs.filter memory,t) := by
              rw [<- ok.1]; exact run
            return .up (.intro
              (.intro (.intro _ (.intro h clean)) (.intro out.guarantee
                (.intro cmds (.intro t (.intro path ok.2)))))
              (.intro cmds (.intro t (.intro path (.intro ok.2 size)))))
          throw "impossible buffer reply or live buffer at return"
      throw "memory replay address budget exceeded"
    throw "open descriptor at return"

def check (argc : Nat) (cs : Calls) : Except String (PLift (Legal argc cs)) :=
  match checkSized argc cs with
  | .error e => .error e
  | .ok p => .ok (.up p.down.1)

theorem checkedSize {argc : Nat} {cs : Calls} {ok : PLift (Legal argc cs)}
    (pass : check argc cs = .ok ok) : Representable cs := by
  unfold check at pass
  split at pass
  . contradiction
  . rename_i p _
    exact p.down.2

theorem Legal.resources {argc : Nat} {cs : Calls} (ok : Legal argc cs) :
    exists dev, ServiceTrace.Buffer ceiling cs dev /\
      forall i, Memory.lookup dev.heap i = none := by
  let .intro cmds (.intro t (.intro run empty)) := ok.2.2
  let .intro dev (.intro transfer (.intro _ rep)) := Linked.refinement run
  refine .intro dev (.intro ((ServiceTrace.buffer ..).mpr ?_) ?_)
  . rw [Transfer,List.filter_filter] at transfer
    simpa [Transfer] using transfer
  . intro i
    have slot := rep.slot i
    simpa [Linked.abstractState,empty,Runtime.Registry.lookup,Slot] using slot

end Gnosis.Verifier.Stream.Schedule
