import Verifier.SymbolicStatus

/-! Symbolic execution between certified blocks. A symbol denotes the
same value throughout one run. Caller observations are read-only.
Local writes, shadowing and scope exit use an explicit stack. -/
namespace Gnosis.Verifier.Stream.Symbolic
open Gnosis.Language

structure World where
  base : EvalEnv
  ints : String -> Int32
  longs : String -> Int64
  bits : String -> Bool
  segment : Calls
  params : String -> Int32 := fun _ => 0
  prior : String -> Int64 := fun _ => 0
  extra : Nat -> Calls := fun _ => []
  suffix : Calls := []
  probe : Int64 := 0
  replies : Replies := fun _ => false
  stopped : Int32 -> Int32 := fun _ => 0

-- Split on a projection without fixing the underlying integer.
def signed (i : Int32) (b : Bool) :=
  if decide (0 < i) = b then i else if b then 1 else 0

theorem signed_test (i : Int32) (b : Bool) : decide (0 < signed i b) = b := by
  unfold signed
  split
  . assumption
  . cases b <;> decide

-- A bounded parameter minus a constant, in wrapping word arithmetic.
def parameter (v lo : Int32) := if lo <= v then v else lo

theorem positive (v lo shift : Int32) (low : 0 <= shift) (high : shift < lo) :
    0 < parameter v lo - shift := by
  have floor : lo <= parameter v lo := by unfold parameter; split <;> first | assumption | exact Int32.le_refl _
  rw [Int32.lt_iff_toInt_lt, Int32.toInt_zero, Int32.toInt_sub_of_le _ _ low
    (Int32.le_trans (Int32.le_of_lt high) floor)]
  rw [Int32.lt_iff_toInt_lt] at high
  rw [Int32.le_iff_toInt_le] at floor
  omega

inductive Term where
  | lit (v : Value)
  | param (key : String) (lower shift : Int32)
  | index (key : String) (positive : Bool)
  | long (key : String)
  | prior (key : String)
  | plus (a b : String)
  | stopped (i : Int32)
  | charge (width : Nat) (bad : Bool) (fees : Charge)
  | except (value : Int64)
  | nonneg
  | bit (key : String)
  deriving DecidableEq, Repr

def Term.val (w : World) : Term -> Value
  | .lit v => v
  | .stopped i => .i32 (w.stopped i)
  | .charge n bad fees => .i32 (fees.value (restrict n bad w.replies))
  | .param k lo off => .i32 (parameter (w.params k) lo - off)
  | .index k b => .i32 (signed (w.ints k) b)
  | .long k => .i64 (w.longs k)
  | .prior k => .i64 (w.prior k)
  | .plus a b => .i64 (w.prior a + w.longs b)
  | .except k => .i64 (if w.probe = k then k + 1 else w.probe)
  | .nonneg => .i64 (if w.probe < 0 then 0 else w.probe)
  | .bit k => .bool (w.bits k)

def Term.check (ty : Ty) : Term -> Bool
  | .lit v => valueOfType ty v
  | .index .. | .param .. | .stopped .. | .charge .. => ty == .i32
  | .long .. | .prior .. | .plus .. | .except .. | .nonneg => ty == .i64
  | .bit .. => ty == .bool

theorem Term.typed {v : Term} {ty : Ty} (h : v.check ty = true) (w : World) :
    valueOfType ty (v.val w) = true := by
  cases v <;> cases ty <;> first | exact h | contradiction | rfl

abbrev Cells := List (Prod String Term)

def extend (w : World) (env : EvalEnv) (g : Cells) : EvalEnv :=
  .mk (g.map (fun r => (r.1, r.2.val w)) ++ env.locals)

def frame (w : World) (g : Cells) := extend w w.base g

def Satisfies (w : World) (env : EvalEnv) (g : Cells) :=
  forall row, List.Mem row g -> env.lookup? row.1 = some (row.2.val w)

def get (g : Cells) (x : String) :=
  (g.find? (fun r => r.1 == x)).map Prod.snd

def set (x : String) (v : Term) : Cells -> Option Cells
  | [] => none
  | (y,u) :: g =>
    if y == x then some ((x,v) :: g) else ((y,u) :: .) <$> set x v g

variable {x : String} {v : Term} {g h base : Cells} {w : World}

theorem get_eq (w : World) (g : Cells) (x : String) :
    (frame w g).lookup? x = ((get g x).map (Term.val w)).or (w.base.lookup? x) := by
  induction g with
  | nil => rfl
  | cons r g ih =>
    by_cases eq : r.1 = x
    . simp [frame, extend, EvalEnv.lookup?, get, eq]
    . simpa [frame, extend, EvalEnv.lookup?, get, eq] using ih

theorem lookup (ok : Satisfies w w.base base)
    (found : (get g x).or (get base x) = some v) :
    (frame w g).lookup? x = some (v.val w) := by
  rw [get_eq]
  cases eq : get g x with
  | some u => rw [eq] at found; cases found; rfl
  | none =>
    rw [eq] at found
    change get base x = some v at found
    unfold get at found
    cases hit : base.find? (fun r => r.1 == x) with
    | none => rw [hit] at found; contradiction
    | some r =>
      rw [hit] at found
      cases found
      have yes := List.find?_some hit
      have same : r.1 = x := beq_iff_eq.mp yes
      rw [<- same]
      exact ok r (List.mem_of_find?_eq_some hit)

theorem store (w : World) (hit : set x v g = some h) :
    (frame w g).assign x (v.val w) = some (frame w h) := by
  suffices EvalEnv.assign.go x (v.val w) (frame w g).locals = some (frame w h).locals by
    rw [EvalEnv.assign, this]
  induction g generalizing h with
  | nil => contradiction
  | cons r g ih =>
    by_cases ne : Not ((r.1 == x) = true)
    . rw [set, ite_eq_right ne] at hit
      cases e : set x v g with
      | none => rw [e] at hit; contradiction
      | some ys =>
        rw [e] at hit
        cases hit
        change EvalEnv.assign.go _ _ ((r.1,r.2.val w) :: (frame w g).locals) = _
        rw [EvalEnv.assign.go, ite_eq_right ne, ih e]
        rfl
    . have eq := Decidable.not_not.mp ne
      rw [set, ite_eq_left eq] at hit
      cases hit
      change EvalEnv.assign.go _ _ ((r.1,r.2.val w) :: (frame w g).locals) = _
      rw [EvalEnv.assign.go, ite_eq_left eq]
      rfl

inductive Event where
  | call (op : StreamOp) (args : List Term) (result : Term)
  | block
  | part (i : Nat)
  | reuse (key : String) (script : Calls)
  | suffix
  deriving DecidableEq, Repr

abbrev Trace := List Event

def calls (w : World) : Trace -> Calls
  | [] => []
  | .block :: t => w.segment ++ calls w t
  | .part i :: t => w.extra i ++ calls w t
  | .reuse _ script :: t => script ++ calls w t
  | .suffix :: t => w.suffix ++ calls w t
  | .call op xs v :: t => .mk op (xs.map (Term.val w)) (v.val w) :: calls w t

structure Block where
  code : Stmt
  before : Cells
  after : Cells
  needs : Cells

structure Summary where
  code : Stmt
  before : Cells
  after : Cells
  needs : Cells
  parts : List Block := []

def Summary.main (d : Summary) : Block := .mk d.code d.before d.after d.needs

def Block.Valid (d : Block) (p : Program) (w : World) (cs : Calls) : Prop :=
  forall tail rest, Satisfies w tail d.needs ->
    Runs p d.code (extend w tail d.before) (cs ++ rest)
      (.continued (extend w tail d.after)) rest

def Summary.Valid (d : Summary) (p : Program) (w : World) :=
  d.main.Valid p w w.segment /\
  forall (i : Nat) (b : Block), d.parts[i]? = some b -> b.Valid p w (w.extra i)

def Meets (g req : Cells) := req.all fun r => get g r.1 == some r.2

theorem meets (w : World) (ok : Meets g h = true) : Satisfies w (frame w g) h := by
  intro r mem
  have hit := beq_iff_eq.mp (List.all_eq_true.mp ok r mem)
  rw [get_eq, hit]
  rfl

theorem frame_append (w : World) (g h : Cells) :
    frame w (g ++ h) = extend w (frame w h) g := by
  simp [frame, extend, List.map_append, List.append_assoc]

end Gnosis.Verifier.Stream.Symbolic
