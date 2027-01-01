import Logic.Reasoning.Higher.Replay
import Logic.Reasoning.Higher.Soundness

/-! Proof schemas for R. A slot stands for an arbitrary R formula in
the current term scope. Both the schematic theorem and every consuming
goal are checked by the ordinary R checker, with no new rules. -/
namespace Gnosis.Prover.Reasoning
open Logic.Reasoning.Higher
open Logic.Reasoning.BinderTrial (Ty)

inductive Form where
  | atom (slot : Nat)
  | bottom
  | both (a b : Form)
  | either (a b : Form)
  | arrow (a b : Form)
  deriving DecidableEq, Inhabited

variable {V : List Ty}

def Form.fill (f : Nat -> Formula V) : Form -> Formula V
  | .atom n => f n
  | .bottom => .bot
  | .both a b => .conj (a.fill f) (b.fill f)
  | .either a b => .disj (a.fill f) (b.fill f)
  | .arrow a b => .imp (a.fill f) (b.fill f)

def Form.sub (f : Nat -> Form) : Form -> Form
  | .atom n => f n
  | .bottom => .bottom
  | .both a b => .both (a.sub f) (b.sub f)
  | .either a b => .either (a.sub f) (b.sub f)
  | .arrow a b => .arrow (a.sub f) (b.sub f)

theorem Form.fill_sub (a : Form) (f : Nat -> Form) (g : Nat -> Formula V) :
    (a.sub f).fill g = a.fill (fun n => (f n).fill g) := by
  induction a <;> simp [sub, fill, *]

def slot (n : Nat) : Formula [] := .rel n (.atom 0)
def Form.formula (a : Form) := a.fill slot

def Form.holds (facts : Nat -> Prop) : Form -> Prop
  | .atom n => facts n
  | .bottom => False
  | .both a b => a.holds facts /\ b.holds facts
  | .either a b => a.holds facts \/ b.holds facts
  | .arrow a b => a.holds facts -> b.holds facts

def model (facts : Nat -> Prop) : Model [] where
  frame := trivialModel.frame
  test := fun n _ _ => facts n
  future := fun _ h => h

theorem interpretation (facts : Nat -> Prop) (f : Form) :
    Forces (model facts) () Subst.empty f.formula <-> f.holds facts := by
  induction f with
  | atom | bottom => exact Iff.rfl
  | both _ _ l r => exact and_congr l r
  | either _ _ l r => exact or_congr l r
  | arrow a b l r =>
    constructor
    . intro h x
      exact r.mp (h () trivial (l.mpr x))
    . intro h w _ x
      cases w
      exact r.mpr (h (l.mp x))

abbrev Context := List (Prod String Form)

-- Semantic interfaces supply implications. A proof must discharge
-- every one as an explicit antecedent of a closed theorem.
def close (rules : Context) (goal : Form) :=
  rules.foldr (fun rule rest => Form.arrow rule.2 rest) goal

def claim (rules : Context) (goal : Form) : Wire.Claim :=
  .mk .free [] [] (close rules goal).formula

def Replayed (rules : Context) (goal : Form) (raw : Wire.Raw) :=
  Wire.replay (claim rules goal) raw = true

theorem Replayed.sound {rules : Context} {goal : Form} {raw : Wire.Raw}
    (accepted : Replayed rules goal raw) (facts : Nat -> Prop) :
    (close rules goal).holds facts :=
  (interpretation facts _).mp ((Wire.replay_sound accepted).soundness
    (model facts) () Subst.empty (by intro _ h; cases h))

structure Pattern where
  params : List String
  body : Form
  deriving Inhabited

def Pattern.args (p : Pattern) (name : String) (args : List Form) :
    Except String (Nat -> Form) := do
  if p.params.length != args.length then
    throw s!"'{name}' expects {p.params.length} arguments, got {args.length}"
  return fun n => args[n]?.getD .bottom

inductive Term where
  /-- Complete evidence for one closed export. It cannot supply a
  schematic builder or be instantiated as a lemma. -/
  | certificate (raw : Wire.Raw)
  | use (name : String) (args : List Form)
  | intro (x : String) (body : Term)
  | pair (a b : Term)
  | first (t : Term)
  | second (t : Term)
  | mp (f x : Term)
  | bind (name : String) (value body : Term)
  | left (t : Term)
  | right (t : Term)
  | branches (t : Term) (x : String) (l : Term) (y : String) (r : Term)
  | absurd (t : Term)
  deriving Inhabited

-- Builders are untrusted certificate producers. They have no access
-- to the caller's local names when a closed lemma is instantiated.
abbrev Builder := {W : List Ty} -> (Nat -> Formula W) -> Tree W

structure Lemma extends Pattern where
  build : Builder
  checked : Replayed [] body (Wire.tree (build slot))

abbrev Library := List (Prod String Lemma)

private def extend (ctx : Context) (lib : Library) (x : String) (a : Form) :
    Except String Context := do
  if (ctx.lookup x).isSome || (lib.lookup x).isSome then throw s!"duplicate premise '{x}'"
  return (x,a) :: ctx

private structure Result where
  type : Form
  build : Builder

private def elaborate (lib : Library) (ctx : Context) (goal : Option Form) :
    Term -> Except String Result
  | .certificate _ => throw "expected a complete exported claim for a certificate"
  | .use x args => do
    if let some a := ctx.lookup x then
      if !args.isEmpty then throw s!"premise '{x}' takes no arguments"
      return .mk a fun f => .hyp (a.fill f)
    let some l := lib.lookup x | throw s!"unknown premise '{x}'"
    let g <- l.args x args
    return .mk (l.body.sub g) fun f => l.build (fun n => (g n).fill f)
  | .pair a b => do
    let (p,q) := match goal with
      | some (.both p q) => (some p, some q)
      | _ => (none,none)
    let l <- elaborate lib ctx p a
    let r <- elaborate lib ctx q b
    return .mk (.both l.type r.type) fun f =>
      .pair (l.type.fill f) (r.type.fill f) (l.build f) (r.build f)
  | .first t => do
    let .mk (.both a b) d <- elaborate lib ctx none t | throw "first needs a conjunction"
    return .mk a fun f => .first (a.fill f) (b.fill f) (d f)
  | .second t => do
    let .mk (.both a b) d <- elaborate lib ctx none t | throw "second needs a conjunction"
    return .mk b fun f => .second (a.fill f) (b.fill f) (d f)
  | .mp t u => do
    let .mk (.arrow a b) d <- elaborate lib ctx none t | throw "mp needs an implication"
    let v <- elaborate lib ctx (some a) u
    return .mk b fun f => .applyImp (a.fill f) (b.fill f) (d f) (v.build f)
  | .intro x t => do
    let some (.arrow a b) := goal | throw "intro needs an implication goal"
    let v <- elaborate lib (<- extend ctx lib x a) (some b) t
    return .mk (.arrow a b) fun f => .introImp (a.fill f) (b.fill f) (v.build f)
  | .bind x t u => do
    let v <- elaborate lib ctx none t
    let w <- elaborate lib (<- extend ctx lib x v.type) goal u
    return .mk w.type fun f =>
      let a := v.type.fill f
      let b := w.type.fill f
      .applyImp a b (.introImp a b (w.build f)) (v.build f)
  | .left t => do
    let some (.either a b) := goal | throw "left needs a disjunction goal"
    let v <- elaborate lib ctx (some a) t
    return .mk (.either a b) fun f => .inl (a.fill f) (b.fill f) (v.build f)
  | .right t => do
    let some (.either a b) := goal | throw "right needs a disjunction goal"
    let v <- elaborate lib ctx (some b) t
    return .mk (.either a b) fun f => .inr (a.fill f) (b.fill f) (v.build f)
  | .branches t x l y r => do
    let .mk (.either a b) d <- elaborate lib ctx none t | throw "cases needs a disjunction"
    let p <- elaborate lib (<- extend ctx lib x a) goal l
    let q <- elaborate lib (<- extend ctx lib y b) (some p.type) r
    return .mk p.type fun f =>
      .casesOnSum (a.fill f) (b.fill f) (p.type.fill f) (d f) (p.build f) (q.build f)
  | .absurd t => do
    let some a := goal | throw "absurd needs a goal"
    let v <- elaborate lib ctx (some .bottom) t
    return .mk a fun f => .absurd (a.fill f) (v.build f)

def prove (lib : Library) (p : Pattern) (t : Term) : Except String Lemma := do
  let v <- elaborate lib [] (some p.body) t
  if ok : Wire.replay (claim [] p.body) (Wire.tree (v.build slot)) then
    return .mk p v.build ok
  throw "R rejected lemma"

def encode (lib : Library) (rules : Context) (goal : Form) (t : Term) :
    Except String Wire.Raw := do
  let v <- elaborate lib rules (some goal) t
  let result := rules.foldr (fun r (rest : Prod Form (Tree [])) =>
    (.arrow r.2 rest.1, .introImp r.2.formula rest.1.formula rest.2)) (goal,v.build slot)
  return Wire.tree result.2

end Gnosis.Prover.Reasoning
