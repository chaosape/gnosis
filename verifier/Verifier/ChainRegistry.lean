import Runtime.Registry
import Verifier.WindowReplay

/-! The chain stores only live nodes. The abstract registry instead
has a slot for each token. Memory commands must reject exactly the
same invalid inputs in the two representations. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Linked
open Gnosis.Runtime.Registry
open Gnosis.Runtime.Window (Block)
open Gnosis.Language

theorem source : (include_str "../../runtime/platforms/posix/registry.h") =
    Runtime.Registry.source := by decide +kernel

theorem allowed (i : Nat) (n : Int) :
    allocatable i n = true <->
      0 < n /\ n.toNat + headerSize <= sizeMax /\ i < 2^63 := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,allocatable,tests,Runtime.Registry.Test.eval]
  unfold headerSize sizeMax intMax
  omega

/-- Success reserves a positive token and both the payload and the
header fit in size_t. The next counter fits even on its last increment. -/
theorem allocation (issued n : Nat) (size : n < 2^63) :
    allocatable (issued+1) n = true <-> 0 < n /\ issued+1 < 2^63 := by
  rw [allowed]
  unfold headerSize sizeMax
  omega

theorem noWrap {i : Nat} {n : Int} (ok : allocatable i n) :
    n.toNat + headerSize < 2^64 /\ i+1 < 2^64 := by
  have h := (allowed i n).mp ok
  unfold sizeMax at h
  omega

variable {xs : Chain} {v : Option Block} {i j issued : Nat} {b : Block}

theorem keys (xs : Chain) (i : Nat) (v : Option Block) :
    List.Sublist ((edit i v xs).map Prod.fst) (xs.map Prod.fst) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases x with
    | mk k b =>
      simp only [edit,List.map_cons]
      split
      . cases v
        . exact List.Sublist.cons _ (List.Sublist.refl _)
        exact List.Sublist.refl _
      exact List.Sublist.cons_cons _ ih

theorem absent (miss : Not (List.Mem i (xs.map Prod.fst))) : lookup i xs = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons] at miss
    cases a with
    | mk j b =>
      have ne : Not (i = j) := by intro eq; subst i; exact miss (.head _)
      rw [lookup,ite_eq_right ne]
      exact ih (fun h => miss (.tail _ h))

theorem change (unique : (xs.map Prod.fst).Nodup) (hit : lookup i xs = some b)
    (v : Option Block) (j : Nat) :
    lookup j (edit i v xs) = if i = j then v else lookup j xs := by
  induction xs with
  | nil => cases hit
  | cons a xs ih =>
    cases a with
    | mk k old =>
      simp only [List.map_cons,List.nodup_cons] at unique
      rw [lookup] at hit
      simp only [edit]
      by_cases same : i = k
      . subst i
        rw [ite_eq_left rfl]
        cases v with
        | some => rw [lookup,lookup]; simp only [eq_comm]; split <;> simp_all
        | none =>
          by_cases eq : j = k
          . subst j
            exact (absent unique.1).trans (by rw [ite_eq_left rfl])
          rw [lookup,ite_eq_right eq,ite_eq_right (Ne.symm eq)]
      rw [ite_eq_right same] at hit |-
      rw [lookup,lookup,ih unique.2 hit]
      split
      . rename_i eq; subst j; rw [ite_eq_right same]
      rfl

theorem editValid (ok : valid issued xs) (i : Nat) (v : Option Block) :
    valid issued (edit i v xs) := by
  have sub := keys xs i v
  refine .intro (ok.1.sublist sub) ?_
  intro pair h
  have present : List.Mem pair.1 (xs.map Prod.fst) :=
    sub.subset (List.mem_map_of_mem h)
  let .intro y (.intro found eq) := List.mem_map.mp present
  rw [<- eq]
  exact ok.2 y found

theorem addValid (ok : valid issued xs) (n : Nat) : valid (issued+1) (add (issued+1) n xs) := by
  refine .intro (List.nodup_cons.mpr (.intro ?_ ok.1)) ?_
  . intro h
    let .intro p (.intro hit eq) := List.mem_map.mp h
    have := ok.2 p hit
    omega
  intro p mem
  cases mem with
  | head => exact .intro (Nat.succ_pos _) (Nat.le_refl _)
  | tail _ h => exact .intro (ok.2 p h).1 (Nat.le_succ_of_le (ok.2 p h).2)

structure State where
  issued : Nat := 0
  nodes : Chain := []
  history : List Gnosis.Libraries.Memory.Channel.Event := []

def abstractState (s : State) : Registry :=
  .mk s.issued (fun i => lookup i s.nodes) s.history

def Good (s : State) := valid s.issued s.nodes

def replace (s : State) (i : Nat) (v : Option Block) := {s with nodes := edit i v s.nodes}

def push (s : State) (n : Nat) :=
  {s with issued := s.issued+1, nodes := add (s.issued+1) n s.nodes}

theorem abstractReplace {s : State} (ok : Good s) (hit : lookup i s.nodes = some b)
    (v : Option Block) : abstractState (replace s i v) = (abstractState s).set i v := by
  unfold abstractState Registry.set replace
  exact congrArg (fun f => Registry.mk s.issued f s.history) (funext (change ok.1 hit v))

theorem abstractPush (s : State) (n : Nat) :
    abstractState (push s n) = (abstractState s).grow n := by
  simp only [push,abstractState,Registry.grow,Registry.set,add,lookup]
  congr 1
  funext i
  simp only [eq_comm]

open Gnosis.Runtime.Window (byte send)
open Statement.Buffers (request release)

def step (limit : Nat) (s : State) : Command -> Option (Prod StreamCall State)
  | .alloc n => do
    if n <= limit /\ n < 2^63 /\ allocatable (s.issued+1) n then
      return (request (.ofNat n) (.ofNat (s.issued+1)),push s n)
    else none
  | .refuse n => some (request n (-1),s)
  | .free i => do
    if i < 2^63 then
      let _ <- lookup i s.nodes
      return (release (.ofNat i),replace s i none)
    else none
  | .read fd i n bs r => do
    if i < 2^63 /\ n < 2^63 then
      let b <- lookup i s.nodes
      let next <- Runtime.Window.receive b (.mk 0 n ceiling) bs r.toInt
      return (Statement.IO.input fd i n r,
        {replace s i (some next) with history := .received fd i bs :: s.history})
    else none
  | .load i off => do
    if i < 2^63 /\ off < 2^63 then
      let b <- lookup i s.nodes
      let x <- byte b (.mk off 0 ceiling)
      return (Statement.IO.byte i off x,s)
    else none
  | .write fd i off n r => do
    if i < 2^63 /\ off < 2^63 /\ n < 2^63 then
      let b <- lookup i s.nodes
      let part <- send b (.mk off n ceiling) r.toInt
      return (Statement.IO.output fd i off n r,
        {s with history := .accepted fd i part :: s.history})
    else none

def run (limit : Nat) (s : State) : List Command -> Option (Prod Calls State)
  | [] => some ([],s)
  | c :: cs => do
    let (event,mid) <- step limit s c
    let (events,out) <- run limit mid cs
    return (event :: events,out)

variable {s t : State} {c : StreamCall} {limit : Nat} {xs : Chain} {x : Command}

def forget {A : Type} (p : Prod A State) := (p.1,abstractState p.2)

theorem preserve (ok : Good s) (h : step limit s x = some (c,t)) : Good t := by
  cases x <;> simp [step,Option.bind_eq_some_iff] at h
  case refuse => rw [<- h.2]; exact ok
  case alloc n => rw [<- h.2.2]; exact addValid ok n
  case free i => rw [<- h.2.2.2]; exact editValid ok i none
  case read fd i n bs r =>
    let .intro _ (.intro _ (.intro _ (.intro next (.intro _ (.intro _ eq))))) := h
    subst t
    exact editValid ok i (some next)
  case load =>
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ eq))))) := h
    subst t
    exact ok
  case write =>
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ eq))))) := h
    subst t
    exact ok

theorem abstractRead (ok : Good s) (hit : lookup i s.nodes = some b)
    (next : Block) (log : List Gnosis.Libraries.Memory.Channel.Event) :
    abstractState {replace s i (some next) with history := log} =
    {(abstractState s).set i (some next) with history := log} := by
  rw [<- abstractReplace ok hit]
  rfl

theorem stepAgreement (ok : Good s) (limit : Nat) (x : Command) :
    (step limit s x).map forget = x.run limit (abstractState s) := by
  have slots (i : Nat) : (abstractState s).slots i = lookup i s.nodes := rfl
  cases x with
  | refuse => rfl
  | alloc n =>
    have test : (n <= limit /\ n < 2^63 /\ allocatable (s.issued+1) n) <->
        0 < n /\ n <= limit /\ n < 2^63 /\ (abstractState s).issued + 1 < 2^63 := by
      by_cases h : n < 2^63
      . rw [allocation _ _ h]; simp only [abstractState]; omega
      simp [h]
    simp only [step,Command.run,test]
    split
    . simp only [pure,Option.map_some,forget,abstractPush]; rfl
    rfl
  | free i =>
    simp only [step,Command.run,slots]
    split
    . cases hit : lookup i s.nodes with
      | none => rfl
      | some b =>
        simp only [bind,Option.bind,pure,Option.map_some,forget,abstractReplace ok hit]
    rfl
  | read fd i n bs r =>
    simp only [step,Command.run,slots]
    split
    . cases hit : lookup i s.nodes with
      | none => rfl
      | some b =>
        simp only [bind,Option.bind,pure]
        cases Runtime.Window.receive b (.mk 0 n ceiling) bs r.toInt <;>
          simp only [Option.map_some,Option.map_none,forget,abstractRead ok hit] <;> rfl
    rfl
  | load i off =>
    simp only [step,Command.run,slots]
    split
    . cases lookup i s.nodes with
      | none => rfl
      | some b => simp only [bind,Option.bind]; cases byte b (.mk off 0 ceiling) <;> rfl
    rfl
  | write fd i off n r =>
    simp only [step,Command.run,slots]
    split
    . cases lookup i s.nodes with
      | none => rfl
      | some b => simp only [bind,Option.bind]; cases send b (.mk off n ceiling) r.toInt <;> rfl
    rfl

theorem agreement (ok : Good s) (limit : Nat) (cmds : List Command) :
    (run limit s cmds).map forget = execute limit (abstractState s) cmds := by
  induction cmds generalizing s with
  | nil => rfl
  | cons cmd cmds ih =>
    rw [run,execute,<- stepAgreement ok]
    cases h : step limit s cmd with
    | none => rfl
    | some pair =>
      let (event,mid) := pair
      have next := ih (preserve ok h)
      simp only [Option.map_some,forget,bind,Option.bind,<- next]
      cases run limit mid cmds <;> rfl

theorem initial : Good {} :=
  .intro List.nodup_nil (fun _ h => nomatch h)

theorem empty (noneLeft : forall i, (abstractState s).slots i = none) :
    s.nodes = [] := by
  cases h : s.nodes with
  | nil => rfl
  | cons pair xs =>
    have fail := noneLeft pair.1
    simp [abstractState,h,lookup] at fail

theorem finalState {cmds : List Command} {cs : Calls} {u : Registry}
    (exec : execute limit {} cmds = some (cs,u)) :
    exists t, run limit {} cmds = some (cs,t) /\ abstractState t = u := by
  have eq := (agreement initial limit cmds).trans exec
  let .intro pair (.intro h same) := Option.map_eq_some_iff.mp eq
  cases pair with
  | mk events t =>
    have both := Prod.mk.inj same
    rw [<- both.1]
    exact .intro t (.intro h both.2)

theorem refinement {cmds : List Command} {cs : Calls}
    (exec : run limit {} cmds = some (cs,t)) :
    exists dev, Symbolic.Resource.Transfer limit cs dev /\ t.history = dev.history /\
      Represents (abstractState t) dev := by
  have eq := agreement initial limit cmds
  rw [exec] at eq
  exact (WindowAdapter.refinement (u := abstractState t) (cs := cs) eq.symm).2

end Gnosis.Verifier.Stream.WindowAdapter.Linked
