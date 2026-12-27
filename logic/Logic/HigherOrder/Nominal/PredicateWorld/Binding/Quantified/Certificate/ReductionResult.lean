import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Focus
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tree

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Executable transformation with the exact output indices and erased
    acceptance evidence. The Boolean records the input check. -/
structure ReductionResult {P G} (h : History S N P G) (g : Context S N P G)
    (c : Formula S N P G) (accepted : Bool) where
  tree : Tree .full h g c
  acceptance : accepted = true -> tree.check = true

def ReductionResult.castContext {P G} {h : History S N P G} {g d c ok}
    (r : ReductionResult h g c ok) (eq : g = d) : ReductionResult h d c ok :=
  Eq.ndrec (motive := fun ctx => ReductionResult h ctx c ok) r eq

theorem ReductionResult.castContextTree {P G} {h : History S N P G} {g d c ok}
    (r : ReductionResult h g c ok) (eq : g = d) :
    (r.castContext eq).tree =
      Eq.ndrec (motive := fun ctx => Tree .full h ctx c) r.tree eq := by
  cases eq
  rfl

def ReductionResult.exchange {P G h g d c ok}
    (perm : Permutation g d)
    (r : ReductionResult (S := S) (N := N) (P := P) (G := G) h g c ok) :
    ReductionResult h d c ok := .mk (.exchange perm r.tree) r.acceptance

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
