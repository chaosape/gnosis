import Compiler.IRSlice
import Verifier.ProtocolBase

/-! An untrusted invariant describes stable local slots at a decoded
label. Scratch slots omitted from a row can contain arbitrary bytes.
The input argument and all event counts are universally quantified. -/
namespace Gnosis.Verifier.FileProof.Loops
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream.ProtocolLoop
open IR.Pattern
open Blocks.Frames (Bank view)

def environment (argc : Nat) (counts : Counts) : Env :=
  { narrow := fun key => match key.toList with
    | [] => (Int32.ofNat argc).toBitVec
    | _ :: rest => (Int32.ofNat (counts (String.ofList rest))).toBitVec }

def key (k : String) := String.ofList ('#' :: k.toList)

def cell (extra : Option Counts) : Cell -> Value
  | .lit w => .literal (Word.encode w)
  | .argumentCount => .counter "" 0
  | .accumulated name =>
    match extra with
    | none => .literal (.w32 0)
    | some inc => .counter (key name) (Int32.ofNat (inc name)).toBitVec

def zeros : Counts := fun _ => 0
def advance (counts : Counts) : Option Counts -> Counts
  | none => zeros
  | some inc => fun k => counts k + inc k

theorem meaning (argc : Nat) (counts : Counts) (extra : Option Counts) (c : Cell) :
    value (environment argc counts) (cell extra c) =
      value (environment argc (advance counts extra)) (cell (some zeros) c) := by
  cases c with
  | lit => rfl
  | argumentCount => rfl
  | accumulated k =>
    cases extra <;> simp [value,environment,key,advance,cell,zeros,Int32.ofNat_add]

abbrev Frame := List (Prod Nat Cell)

-- A row is a stack, newest first. The two entry slots hold the
-- scratch word and argc. The checker verifies every claimed location.
def layout (inv : Invariant) (state : String) : Frame :=
  (inv.layout state).reverse.zipIdx.map (fun p => (p.2 + 2,p.1.2))

def abstractSlots : Frame -> Slots
  | [] => empty
  | (i,c) :: tail => put (abstractSlots tail) i (cell (some zeros) c)

def covers (actual : Slots) (extra : Option Counts) :
    (required : Frame) -> Except String (PLift (forall x argc counts b,
      Aligned x (environment argc counts) actual b ->
      Aligned x (environment argc (advance counts extra)) (abstractSlots required) b))
  | [] => .ok (.up (fun _ _ _ _ frame => .intro frame.1 (by intro _ _ h; contradiction)))
  | (i,c) :: tail => do
    if slot : actual i = some (cell extra c) then
      let .up more <- covers actual extra tail
      return .up (by
        intro x argc counts b frame
        refine .intro frame.1 ?_
        intro j v read
        by_cases same : j = i
        . subst j
          have eq : cell (some zeros) c = v := by simpa [abstractSlots,put] using read
          rw [<- eq,<- meaning]
          exact frame.2 i _ slot
        . exact (more x argc counts b frame).2 j v (by simpa [abstractSlots,put,same] using read))
    throw s!"invariant fails at frame slot {i}"

structure Site where
  fn : IR.Proc
  label : Nat
  code : List IR.Line
  found : IR.seek label fn.layout.code = some code

def At (site : Site) (frame : Frame) (argc : Nat) (n : Counts) (b : Bank) :=
  Aligned site.fn.layout (environment argc n) (abstractSlots frame) b

def runAt (m : IR.Module) (site : Site) (b : Bank) (fuel : Nat) :=
  IR.executeFrom m fuel site.fn.layout b site.code

def Revisit (m : IR.Module) (site : Site) (frame : Frame) (argc : Nat)
    (n : Counts) (bound : Nat) (tr : Trace Word) (tape : List Event) :=
  exists b k, At site frame argc n b /\ bound <= k /\
    tr.follow tape = some (runAt m site b k)

variable {m : IR.Module} {site : Site} {gas : Nat} {cs : List Event}
    {cells : Slots} {code : List IR.Line}

def checkVisit (m : IR.Module) (site : Site) (gas : Nat) (cells : Slots)
    (code : List IR.Line) (cs : List Event) (extra : Option Counts) (target : Frame) :
    Except String (PLift (forall argc counts b n k, Aligned site.fn.layout (environment argc counts) cells b ->
      n + (gas+1) <= k -> Revisit m site target argc (advance counts extra) n
        (IR.executeFrom m k site.fn.layout b code) cs)) := do
  let part <- slice m gas unrestricted site.fn.layout (some site.label) cells empty code (cs.map Request.fixed)
  if done : part.rest = [] then
    match hit : part.out with
    | .finish _ => throw "returned before loop label"
    | .visit actual =>
      let .up valid <- covers actual extra target
      return .up (by
        intro argc counts b n k frame fuel
        cases k with
        | zero => omega
        | succ j =>
          let .intro tr (.intro path finish) := part.sound _ b (fun _ => none) n j frame
            (by intro _ _ h; contradiction) (by omega)
          rw [hit] at finish
          let .intro l (.intro ls (.intro u (.intro k' (.intro cut (.intro pos
            (.intro slots (.intro _ (.intro enough endAt)))))))) := finish
          cases Option.some.inj cut
          cases Option.some.inj (site.found.symm.trans pos)
          have same : cs = part.used.map (Request.event (environment argc counts)) := by
            exact (Request.literal (environment argc counts) (cs)).symm.trans (congrArg _ (by simpa only [done,List.append_nil] using part.split))
          refine .intro u (.intro k' (.intro (valid _ _ _ _ slots) (.intro enough ?_)))
          change (IR.segment m (IR.executeFrom m j) _ _ _ _).follow cs = _
          exact (congrArg _ same).trans (path.trans (congrArg some endAt)))
  throw "unconsumed calls at loop label"

end Gnosis.Verifier.FileProof.Loops
