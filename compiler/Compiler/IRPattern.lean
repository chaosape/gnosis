import Compiler.IRExecution
import Compiler.Replay

/-! Symbolic machine words for an induction at a decoded IR label.
Counters range over arbitrary words. A signed sample has only the
specified sign. Missing slots grant no read permission to the checker. -/
namespace Gnosis.Compiler.Machine.IR.Pattern
open Blocks.Frames (Bank view set view_set)
structure Env where
  narrow : String -> BitVec 32
  wide : Nat -> BitVec 64 := fun _ => 0
  positive : {w : BitVec 64 // 0 < w.toInt} := .mk 1 (by decide)
  negative : {w : BitVec 64 // w.toInt < 0} := .mk (-1) (by decide)

inductive Value where
  | literal (w : Word)
  | counter (key : String) (offset : BitVec 32)
  | wide (key : Nat) (offset : BitVec 64)
  | positive (offset : BitVec 64)
  | negative
  deriving DecidableEq

def value (r : Env) : Value -> Word
  | .literal w => w
  | .counter k n => .w32 (r.narrow k + n)
  | .wide k n => .w64 (r.wide k + n)
  | .positive n => .w64 (r.positive.val + n)
  | .negative => .w64 r.negative.val

structure Request where
  symbol : String
  args : List Value
  answer : Value
  deriving DecidableEq

def Request.event (r : Env) (q : Request) : Event :=
  .mk q.symbol (q.args.map (value r)) (value r q.answer)

def Request.fixed (e : Event) : Request :=
  .mk e.symbol (e.args.map Value.literal) (.literal e.answer)

theorem Request.literal (r : Env) (cs : List Event) :
    (cs.map fixed).map (event r) = cs := by
  induction cs with
  | nil => rfl
  | cons e cs ih =>
    rw [List.map_cons,List.map_cons,ih]
    simp [fixed,event,List.map_map,Function.comp_def,value]

abbrev Slots := Nat -> Option Value
def empty : Slots := fun _ => none
def put (s : Slots) (i : Nat) (v : Value) : Slots := fun j => if j = i then some v else s j

def Models (r : Env) (s : Slots) (f : Registers) :=
  forall i v, s i = some v -> f i = some (value r v)

def Aligned (x : Layout) (r : Env) (s : Slots) (b : Bank) :=
  b.size = x.slots.length /\ Models r s (view b)

variable {r : Env} {s : Slots} {x : Layout} {b : Bank} {f : Registers}

theorem Models.putAt (ok : Models r s f) (i : Nat) (v : Value) :
    Models r (put s i v) (store f i (value r v)) := by
  intro j w h
  by_cases eq : j = i
  . subst j
    have same : v = w := by simpa [put] using h
    simp [same,store]
  . simpa [store,eq] using ok j w (by simpa [put,eq] using h)

theorem Aligned.storeAt (ok : Aligned x r s b) {i : Nat} (inside : i < x.slots.length)
    (v : Value) : Aligned x r (put s i v) (set b i (value r v)) := by
  refine .intro (by simp [Blocks.Frames.set,ok.1]) ?_
  rw [view_set _ (by rw [ok.1]; exact inside)]
  exact ok.2.putAt i v

def update (s : Slots) (dst : Option Nat) (v : Value) :=
  match dst with
  | some i => put s i v
  | none => s

theorem Models.writeAt (ok : Models r s f) (dst : Option Nat) (v : Value) :
    Models r (update s dst v) (write f dst (value r v)) := by
  cases dst with
  | none => exact ok
  | some i => exact ok.putAt i v

def fetch (s : Slots) (a : Atom) : Except String
    {v : Value // forall r f, Models r s f -> a.read f = some (value r v)} :=
  match a with
  | .imm w => .ok (.mk (.literal w) (fun _ _ _ => rfl))
  | .reg i => do
    match h : s i with
    | none => throw s!"unknown register {i}"
    | some v => return .mk v (fun _ _ ok => ok i v h)

def concrete (s : Slots) (a : Atom) : Except String
    {w : Word // forall r f, Models r s f -> a.read f = some w} := do
  let .mk v h <- fetch s a
  match eq : v with
  | .literal w => return .mk w (by rw [eq] at h; exact h)
  | _ => throw "expected a constant operand"

def inputs (s : Slots) (args : Args) : Except String
    {ws : List Word // forall r f, Models r s f -> arguments f args = some ws} :=
  match args with
  | [] => .ok (.mk [] (fun _ _ _ => rfl))
  | (_,a) :: tail => do
    let .mk w h <- concrete s a
    let .mk ws t <- inputs s tail
    return .mk (w :: ws) (by intro r f ok; simp [arguments,h r f ok,t r f ok])

def argumentsAt (s : Slots) (args : Args) : Except String
    {ws : List Value // forall r f, Models r s f -> arguments f args = some (ws.map (value r))} :=
  match args with
  | [] => .ok (.mk [] (fun _ _ _ => rfl))
  | (_,a) :: tail => do
    let .mk w h <- fetch s a
    let .mk ws t <- argumentsAt s tail
    return .mk (w :: ws) (by intro r f ok; simp [arguments,h r f ok,t r f ok])

def arithmetic (op : Op) (a b : Value) : Except String
    {v : Value // forall r, op.eval (value r a) (value r b) = some (value r v)} :=
  match op,a,b with
  | .add32,.counter k n,.literal (.w32 w) => .ok (.mk (.counter k (n+w))
      (by intro r; simp [value,Op.eval,BitVec.add_assoc]))
  | .sub32,.counter k n,.literal (.w32 w) => .ok (.mk (.counter k (n-w))
      (by intro r; simp [value,Op.eval,BitVec.sub_eq_add_neg,BitVec.add_assoc]))
  | .add32,.literal (.w32 w),.counter k n => .ok (.mk (.counter k (w+n))
      (by intro r; simp only [value,Op.eval]; rw [<- BitVec.add_assoc, BitVec.add_comm w, BitVec.add_assoc]))
  | .add64,.wide k n,.literal (.w64 w) => .ok (.mk (.wide k (n+w))
      (by intro r; simp [value,Op.eval,BitVec.add_assoc]))
  | .add64,.literal (.w64 w),.wide k n => .ok (.mk (.wide k (w+n))
      (by intro r; simp only [value,Op.eval]; rw [<- BitVec.add_assoc, BitVec.add_comm w, BitVec.add_assoc]))
  | .sub64,.wide k n,.literal (.w64 w) => .ok (.mk (.wide k (n-w))
      (by intro r; simp [value,Op.eval,BitVec.sub_eq_add_neg,BitVec.add_assoc]))
  | .sub64,.positive n,.literal (.w64 w) => .ok (.mk (.positive (n-w))
      (by intro r; simp [value,Op.eval,BitVec.sub_eq_add_neg,BitVec.add_assoc]))
  | .sgt64,.positive 0,.literal (.w64 0) => .ok (.mk (.literal (.bit 1))
      (by intro r; simp [value,Op.eval,r.positive.property]))
  | .slt64,.positive 0,.literal (.w64 0) => .ok (.mk (.literal (.bit 0))
      (by intro r; have h := r.positive.property; simp [value,Op.eval,Int.not_lt_of_ge (Int.le_of_lt h)]))
  | .sgt64,.negative,.literal (.w64 0) => .ok (.mk (.literal (.bit 0))
      (by intro r; have h := r.negative.property; simp [value,Op.eval,Int.not_lt_of_ge (Int.le_of_lt h)]))
  | .slt64,.negative,.literal (.w64 0) => .ok (.mk (.literal (.bit 1))
      (by intro r; simp [value,Op.eval,r.negative.property]))
  | op,.literal u,.literal v => do
    match eq : op.eval u v with
    | some w => return .mk (.literal w) (fun _ => eq)
    | none => throw "invalid scalar operation"
  | _,_,_ => .error "unsupported symbolic operation"

structure Initial (fn : Proc) (ws : List Value) where
  cells : Slots
  valid : forall r, exists b, enter fn (ws.map (value r)) = some b /\ Aligned fn.layout r cells b

def position (x : Layout) (key : String) :
    Except String {i : Nat // address x key = some i /\ i < x.slots.length} := do
  match a : address x key with
  | none => throw s!"unknown slot {key}"
  | some i =>
    if ok : i < x.slots.length then return .mk i (.intro a ok)
    throw "slot outside frame"

private def setupCells (x : Layout) (code : List Line) (n : Nat) (ws : List Value) (s : Slots) :
    Except String {t : Slots // forall r b, Aligned x r s b ->
      exists u, setup x code n (ws.map (value r)) b = some u /\ Aligned x r t u} :=
  match code,ws with
  | [],[] => .ok (.mk s (fun _ b ok => .intro b (.intro rfl ok)))
  | .parameter slot j :: ls,w :: more => do
    if idx : j = n then
      let .mk i (.intro found bound) <- position x slot.1
      let .mk t next <- setupCells x ls (n+1) more (put s i w)
      return .mk t (by
        intro r b ok
        let .intro u (.intro eq h) := next r _ (ok.storeAt bound w)
        refine .intro u (.intro ?_ h)
        simp [setup,idx,found,eq,guard])
    throw "parameter index mismatch"
  | _,_ => .error "incorrect helper arity"

def initial (fn : Proc) (ws : List Value) : Except String (Initial fn ws) := do
  match code : fn.layout.code with
  | .store slot (.imm w) :: tail =>
    let .mk i (.intro found bound) <- position fn.layout slot.1
    let .mk cells init <- setupCells fn.layout (tail.take fn.args.length) 0 ws
      (put empty i (.literal w))
    return .mk cells (by
      intro r
      have blank : Aligned fn.layout r empty (Array.replicate fn.layout.slots.length none) :=
        .intro (by simp) (by intro _ _ h; contradiction)
      let .intro b (.intro eq h) := init r _ (blank.storeAt bound (.literal w))
      refine .intro b (.intro ?_ h)
      simp only [enter,code,found]
      exact eq)
  | _ => throw "missing frame initialization"

end Gnosis.Compiler.Machine.IR.Pattern
