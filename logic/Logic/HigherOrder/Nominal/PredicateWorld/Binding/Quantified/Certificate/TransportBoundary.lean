import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Termination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportBoundary

/-- No signature equations, model assumptions or nominal declarations are
    needed for this operational regression. -/
def signature : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0

private def nilArgs : Substitution signature [] [] := fun v => nomatch v
private def atom : Formula signature [] [[]] [] := .pred .here nilArgs
private def source : History signature [] [[]] [] := .predicate [] .empty
private def target : History signature [] [] [] := .empty
private def value : Formula signature [] [] [] := .lolli (.fixed .one) (.fixed .one)
private def replacement : WorldMap source target := .assignPredicate value (.identity target)
private def evidence : InstanceTree source []
    ((atom.substitute nilArgs).replace (Replacement.identity [[]] []))
    ((atom.substitute nilArgs).replace (Replacement.identity [[]] [])) :=
  .substitute atom nilArgs nilArgs (Replacement.identity [[]] []) (fun v => nomatch v)
private def rewrittenIdentity := Tree.rewrite (m := .full) evidence .id

-- The right branch keeps the runner active. The cut-free left rewrite must
-- remain unchanged even after predicate replacement exposes implication.
def original := Tree.tensorR rewrittenIdentity (Tree.cut (h := source) .oneR (.oneL .oneR))
def image := (original.transport replacement).tree

theorem originalAccepted : original.check = true := rfl
theorem imageAccepted : image.check = true := rfl
theorem originalActive : original.hasCut = true := rfl
theorem imageActive : image.hasCut = true := rfl
theorem originalSweepCutFree : original.sweep.val.hasCut = false := rfl
theorem imageSweepCutFree : image.sweep.val.hasCut = false := rfl
theorem transportedSweepCutFree : (original.sweep.val.transport replacement).tree.hasCut = false := rfl

/-- Demand-driven rewriting repairs the previous eager-rewrite obstruction
    on this input. This is not a universal transport theorem. -/
theorem sweepCommutes : image.sweep.val = (original.sweep.val.transport replacement).tree := rfl

theorem nextTransports :
    Next original.sweep.val original /\
      Next (original.sweep.val.transport replacement).tree image :=
  .intro (.intro rfl rfl) (.intro rfl sweepCommutes.symm)

theorem originalTerminates : Terminates original := .intro 1 rfl
theorem imageTerminates : Terminates image := .intro 1 rfl

/-- A consumer identity hidden below exchange and a unit rule previously
    demanded different rewrite expansions before and after predicate
    replacement. Recursive identity routing avoids that expansion. -/
def commutingIdentity := Tree.cut rewrittenIdentity
  (.exchange (.swap _ _ []) (.oneL .id))
def commutingImage := (commutingIdentity.transport replacement).tree

theorem commutingIdentityAccepted : commutingIdentity.check = true := rfl
theorem commutingImageAccepted : commutingImage.check = true := rfl
theorem commutingIdentityCutFree : commutingIdentity.sweep.val.hasCut = false := rfl
theorem commutingImageCutFree : commutingImage.sweep.val.hasCut = false := rfl
theorem commutingIdentityTransport :
    commutingImage.sweep.val = (commutingIdentity.sweep.val.transport replacement).tree := rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportBoundary
