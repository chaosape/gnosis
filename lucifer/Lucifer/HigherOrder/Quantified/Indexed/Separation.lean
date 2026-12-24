import Lucifer.HigherOrder.Quantified.Indexed.Completeness
import Lucifer.HigherOrder.Quantified.Indexed.Resource
import Lucifer.HigherOrder.Quantified.Conservativity
import Lucifer.HigherOrder.Examples
import Lucifer.Semantics.Diamond

namespace Lucifer.HigherOrder.Quantified.Indexed

/-- At a fixed closed scope, term evaluation gives a conversion-respecting
    valuation into the nondistributive diamond algebra. This valuation is
    used with propositional conservativity, not asserted to be a doctrine. -/
def diamondVal : Linear.Atom Examples.signature Examples.nat [] -> Diamond.model.Carrier :=
  Quotient.lift (fun t => Diamond.model.val (eval Examples.model t Examples.emptyEnv))
    (fun _ _ h => congrArg Diamond.model.val (h.sound Examples.model Examples.emptyEnv))

def linearDistributionInput : Linear.Formula Examples.signature Examples.nat [] :=
  .conj (Linear.atom (Examples.numeral 0))
    (.plus (Linear.atom (Examples.numeral 1)) (Linear.atom (Examples.numeral 2)))

def linearDistributionOutput : Linear.Formula Examples.signature Examples.nat [] :=
  .plus (.conj (Linear.atom (Examples.numeral 0)) (Linear.atom (Examples.numeral 1)))
    (.conj (Linear.atom (Examples.numeral 0)) (Linear.atom (Examples.numeral 2)))

def distributionInput := embed linearDistributionInput
def distributionOutput := embed linearDistributionOutput

theorem diamondCountermodel :
    Not (Labelled.Valid Diamond.model diamondVal [linearDistributionInput] linearDistributionOutput) := by
  change Not (Diamond.below Diamond.Point.a Diamond.Point.bot = true)
  decide

theorem noDistribution : Not (Provable [distributionInput] distributionOutput) := by
  intro d
  exact diamondCountermodel (Labelled.algebraSoundness
    (conservative (V := [linearDistributionInput]) d) Diamond.model diamondVal)

theorem doctrineCountermodel :
    Not ((Canonical.doctrine (S := Examples.signature) (p := Examples.nat)).Valid
      [distributionInput] distributionOutput) := countermodel noDistribution

/-- Pointwise conjunction/disjunction validate distribution at every resource,
    even when their subformulas contain higher-order binders. -/
theorem resourceDistribution {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}
    (A B C : Formula S p G) :
    Quantified.Valid [.conj A (.plus B C)] (.plus (.conj A B) (.conj A C)) := by
  intro M env r h
  rw [interpContextSingleton] at h
  exact h.2.elim (fun b => .inl (.intro h.1 b)) (fun c => .inr (.intro h.1 c))

theorem resourceIncomplete :
    Not (forall {G} (D : Context Examples.signature Examples.nat G)
      (C : Formula Examples.signature Examples.nat G), Quantified.Valid D C -> Provable D C) := by
  intro complete
  exact noDistribution (complete [distributionInput] distributionOutput (resourceDistribution _ _ _))

/-- Restricting indexed validity to resource-induced doctrines loses sequents
    refuted by the canonical model. -/
theorem resourceDoctrineSeparation :
    (forall M : ResourceInterpretation Examples.signature Examples.nat,
      (Resource.doctrine M).Valid [distributionInput] distributionOutput) /\
    Not (Valid [distributionInput] distributionOutput) := by
  constructor
  . intro M
    exact (Resource.validAgrees M _ _).mpr (resourceDistribution _ _ _ M)
  . intro h
    exact noDistribution (completeness h)

end Lucifer.HigherOrder.Quantified.Indexed
