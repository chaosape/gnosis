import Lucifer.Nominal.Sets.Positive

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M)

/-- Explicit finite derivation of a resource sequence. Each cons node
    supplies its own split; no copy or discard of P is implicit. -/
inductive FiniteIteration (P : R.Assertion) : M.pcm.Resource -> Prop where
  | nil {r} : M.discard r -> FiniteIteration P r
  | cons {x y r} : M.pcm.Join x y r -> P.predicate.toFun x -> FiniteIteration P y -> FiniteIteration P r

theorem finiteIterationTransport (P : R.Assertion) (p : Permutation) {r}
    (proof : R.FiniteIteration P r) :
    R.FiniteIteration (R.assertions.action.act p P) (R.action.act p r) := by
  induction proof with
  | nil discard => exact .nil ((R.discard p _).mpr discard)
  | cons join own tail ih =>
    apply FiniteIteration.cons ((R.join p _ _ _).mpr join) _ ih
    change P.predicate.toFun (R.action.act p.inverse (R.action.act p _))
    simpa only [R.action.cancelLeft] using own

theorem finiteIterationRename (P : R.Assertion) (p : Permutation) (r : M.pcm.Resource) :
    R.FiniteIteration (R.assertions.action.act p P) (R.action.act p r) <-> R.FiniteIteration P r := by
  constructor
  . intro h
    have back := R.finiteIterationTransport _ p.inverse h
    have cancel : Assertion.rename R p.inverse (Assertion.rename R p P) = P := R.assertions.action.cancelLeft p P
    simpa only [cancel, R.action.cancelLeft] using back
  . exact R.finiteIterationTransport P p

def finiteSequence (P : R.Assertion) : R.Assertion where
  predicate := {
    toFun := R.FiniteIteration P
    finite := by
      let .intro E support := R.assertions.finite P
      refine .intro E (functionSupport.mpr ?_)
      intro p fixed r
      apply propext
      have same : Assertion.rename R p P = P := support p fixed
      simpa only [same] using R.finiteIterationRename P p r }
  stable := by
    intro d y r join discard proof
    cases proof with
    | nil h => exact .nil (M.combine join discard h)
    | @cons x z y split own tail =>
      let .intro dx (.intro left right) := M.pcm.reassocLeft split join
      exact .cons right (P.stable left discard own) tail

/-- The abstract least fixed point is exactly a finite sequence of splits,
    not a completion that silently permits infinite resources. -/
theorem iterationFinite (P : R.Assertion) (r : M.pcm.Resource) :
    ((R.iteration P).least).predicate.toFun r <-> R.FiniteIteration P r := by
  constructor
  . apply R.iterationInduction P (R.finiteSequence P)
    . exact fun _ h => .nil h
    . intro r h
      exact M.pcm.starCases h (fun x y join px tail => .cons join px tail)
  . intro proof
    induction proof with
    | nil h => exact R.iterationNil P _ h
    | cons join own tail ih => exact R.iterationCons P _ (M.pcm.starIntro join own ih)

/-- The resource complement reverses its argument's order. -/
def negativeOperator : Map R.assertions R.assertions :=
  R.lolli.compose ((Map.identity _).pair (Map.constant _ R.zero))

theorem negativeOperatorNotMonotone : Not (R.Monotone R.negativeOperator) := by
  intro mono
  have below : R.Below R.zero R.one := fun _ h => h.elim
  have emptyNegation : (R.negativeOperator.toFun R.zero).predicate.toFun M.pcm.unit :=
    fun _ _ _ h => h.elim
  have impossible := mono R.zero R.one below M.pcm.unit emptyNegation
  exact impossible M.pcm.unit M.pcm.unit ((M.pcm.leftId _ _).mpr rfl) M.empty

end Lucifer.Nominal.Sets.ResourceAction
