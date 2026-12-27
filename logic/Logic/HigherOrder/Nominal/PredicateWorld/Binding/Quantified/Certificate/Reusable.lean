import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Focus
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportResult

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

inductive ReusableHead {P G} : Formula S N P G -> Type where
  | box (b : Formula S N P G) : ReusableHead (.bang b)
  | fact (f : Equational.Fact S N G) : ReusableHead (.fact f)

/-- Inspect syntax, rather than extract a witness from logical derivability. -/
def reusableHead {P G} (a : Formula S N P G) (ok : reusableFormula a = true) : ReusableHead a := by
  cases a <;> try cases ok
  case bang a => exact .box a
  case fixed a =>
    cases a <;> try cases ok
    case equal t u => exact .fact (.equal t u)
    case fresh s allowed t u => exact .fact (.fresh allowed t u)

def Tree.weakenReusable {mode P G} {h : History S N P G} {d c}
    (g : Context S N P G) (ok : reusable g = true) (p : Tree mode h d c) :
    TransportResult mode h (g ++ d) c p.check p.hasCut := by
  match g with
  | [] => exact .mk p (fun accepted => accepted) rfl
  | a :: gs =>
    have legal : reusableFormula a = true /\ reusable gs = true := Bool.and_eq_true_iff.mp ok
    let r := Tree.weakenReusable gs legal.2 p
    match reusableHead a legal.1 with
    | .box _ => exact .weaken r
    | .fact f => exact .factL f r
termination_by structural g

def Tree.contractReusable {mode P G} {h : History S N P G} {d c}
    (g : Context S N P G) (ok : reusable g = true) (p : Tree mode h (g ++ (g ++ d)) c) :
    TransportResult mode h (g ++ d) c p.check p.hasCut := by
  match g with
  | [] => exact .mk p (fun accepted => accepted) rfl
  | a :: gs =>
    have legal : reusableFormula a = true /\ reusable gs = true := Bool.and_eq_true_iff.mp ok
    let adjacent := Tree.exchange (.cons a (Permutation.pullFront a gs (gs ++ d))) p
    have collapsed : TransportResult mode h (a :: (gs ++ (gs ++ d))) c p.check p.hasCut := by
      cases reusableHead a legal.1 with
      | box b => exact .mk (.contract adjacent) (fun accepted => accepted) rfl
      | fact f => exact .mk (.contractFact f adjacent) (fun accepted => accepted) rfl
    let behind := Tree.exchange ((Permutation.swapPrefix [a] gs d).appendLeft gs)
      (Tree.exchange (Permutation.swapPrefix [a] gs (gs ++ d)) collapsed.tree)
    let r := Tree.contractReusable gs legal.2 behind
    exact .mk (.exchange (Permutation.pullFront a gs d) r.tree)
      (fun accepted => r.acceptance (collapsed.acceptance accepted))
      (r.cutEq.trans collapsed.cutEq)
termination_by structural g

theorem Tree.weakenReusableAccepted {mode P G} {h : History S N P G} {d c}
    (g : Context S N P G) (ok : reusable g = true) (p : Tree mode h d c) (accepted : p.check = true) :
    (Tree.weakenReusable g ok p).tree.check = true := (Tree.weakenReusable g ok p).acceptance accepted

theorem Tree.contractReusableAccepted {mode P G} {h : History S N P G} {d c}
    (g : Context S N P G) (ok : reusable g = true) (p : Tree mode h (g ++ (g ++ d)) c)
    (accepted : p.check = true) :
    (Tree.contractReusable g ok p).tree.check = true := (Tree.contractReusable g ok p).acceptance accepted

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
