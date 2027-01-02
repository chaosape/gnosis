import Prover.ReasoningSyntax

/-! Untrusted R tactic. Abstract syntactic matches over a fresh formal
argument, then check both the reconstructed goal and the assembled tree.
No occurrence of a bound variable can match a free variable by accident. -/
namespace Prover.R.Rewrite
open Logic.Reasoning BinderTrial Higher Higher.Wire

variable {V U : List Ty} {s a : Ty}

structure Pattern (V U : List Ty) (s : Ty) where
  needle : Tm V s
  slot : Var U s
  keep : Ren V U

def Pattern.under (p : Pattern V U s) (b : Ty) : Pattern (b :: V) (b :: U) s :=
  .mk (p.needle.rename (Ren.weaken b)) (.tail b p.slot) (Ren.lift b p.keep)

def Pattern.matchSlot (p : Pattern V U s) (t : Tm V a) : Option (Tm U a) := do
  if h : s = a then
    if cast (congrArg (Tm V) h) p.needle = t then
      return cast (congrArg (Tm U) h) (Tm.var p.slot)
  none

def Pattern.abstractTerm {V U : List Ty} {a : Ty} (p : Pattern V U s) (t : Tm V a) : Tm U a :=
  match p.matchSlot t with
  | some slot => slot
  | none => match t with
    | .var x => .var (p.keep _ x)
    | .atom n => .atom n
    | .app f x => .app (p.abstractTerm f) (p.abstractTerm x)
    | .lam t => .lam ((p.under _).abstractTerm t)

def Pattern.abstractFormula {V U : List Ty} (p : Pattern V U s) : Formula V -> Formula U
  | .bot => .bot
  | .rel n x => .rel n (p.abstractTerm x)
  | .eq x y => .eq (p.abstractTerm x) (p.abstractTerm y)
  | .fresh x y => .fresh (p.abstractTerm x) (p.abstractTerm y)
  | .conj l r => .conj (p.abstractFormula l) (p.abstractFormula r)
  | .disj l r => .disj (p.abstractFormula l) (p.abstractFormula r)
  | .imp l r => .imp (p.abstractFormula l) (p.abstractFormula r)
  | .all b t => .all b ((p.under b).abstractFormula t)
  | .ex b t => .ex b ((p.under b).abstractFormula t)
  | .nabla t => .nabla ((p.under .name).abstractFormula t)
  | .fix k d i x => .fix k d i (p.abstractTerm x)

-- The equality premise for the ordinary replacement rule points
-- from the new subgoal to the old goal. Derive symmetry via replacement.
def flip (x y : Tm V s) : Tree V :=
  .replace s x y (.eq (.var (.head s)) (x.rename (Ren.weaken s))) (.hyp (.eq x y)) (.same s x)

def step (g : Formula V) (ask : Formula V -> Goal) (src dst : Tm V s)
    (eqProof : Tree V) (motive : Option Arg) : Result Step := do
  let body <- match motive with
    | none => pure (Pattern.mk src (.head s) (Ren.weaken s) |>.abstractFormula g)
    | some arg => do
      need (getFormula (s :: V) (<- form arg)) "ill-typed rewrite motive"
  require (decide (Formula.openAt src body = g)) "rewrite motive does not reconstruct the goal"
  let next := Formula.openAt dst body
  require (decide (next = g) == false) "rewrite did not change the goal"
  return unary (ask next) (node 17 [ty s,term dst,term src,formula body,tree eqProof])

def tactic (c : Claim) (h : Formula c.scope) (back : Bool) (motive : Option Arg) : Result Step := do
  let .eq x y := h | throw "rewrite requires an equality hypothesis"
  let ask := fun a => Goal.reasoning (.mk c.mode c.scope c.assumptions a)
  if back then step c.goal ask y x (.hyp (.eq x y)) motive
  else step c.goal ask x y (flip x y) motive

/-- The new universal is a stronger goal. Opening it with the selected
term must recover the original goal in the unchanged assumptions. -/
def generalizeGoal (c : Claim) (kind x : Arg) : Result Step := do
  let s <- need (getTy (<- sort kind)) "invalid generalization sort"
  let t <- need (getTerm c.scope s (<- expr x)) "ill-typed generalization term"
  let body := (Pattern.mk t (.head s) (Ren.weaken s)).abstractFormula c.goal
  require (decide (Formula.openAt t body = c.goal)) "generalization changed the original goal"
  require (!decide (body = Formula.up s c.goal)) "generalization term absent from the goal"
  let child := Goal.reasoning (.mk c.mode c.scope c.assumptions (.all s body))
  return unary child (node 11 [ty s,formula body,term t])

end Prover.R.Rewrite
