import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.BindingJudgment

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N G : List (Ty S.arity)}

theorem interpretTest (f : Fact S N G) :
    @Eq (Predicate S N G) (interpretFormula (testFormula f)) (test f) := by
  cases f <;> rfl

theorem admissibleFact {H} {w : World S N G} {v : World S N H} {sigma : Substitution S G H}
    (legal : Admissible w v sigma) {f : Fact S N G} (h : w.Proves f) : v.Proves (f.substitute sigma) := by
  let .intro map eq := legal
  rw [<- eq]
  exact map.transport h

theorem dischargeAdmissible {H} {w : World S N G} {v : World S N H} {sigma : Substitution S G H}
    (legal : Admissible w v sigma) (f : Fact S N G) (h : v.Proves (f.substitute sigma)) :
    Admissible (w.assume f) v sigma := by
  let .intro map eq := legal
  let discharged : World.Map (w.assume f) v := {
    scope := map.scope
    facts := fun a ha => by
      cases ha with
      | head =>
        change v.Proves (f.substitute map.terms)
        rw [eq]
        exact h
      | tail _ ha => exact map.facts a ha }
  exact .intro discharged eq

theorem Realizes.testRight {w : World S N G} {g} (f : Fact S N G) (fact : w.Proves f)
    (h : Realizes w g .one) : Realizes w g (testFormula f) := by
  intro H v sigma legal r hr
  rw [predicateEq (interpretTest f)]
  refine @localClose S N G H v sigma empty (test f) (closeClosed _) ?_ r (h v sigma legal r hr)
  intro J u tau permitted d hd
  subst d
  exact @enter S N G (factGenerator f) (factGeneratorNatural f) J u _ []
    (.intro rfl (admissibleFact (legal.compose permitted) fact))

theorem Realizes.testDiscard {w : World S N G} {g c} (f : Fact S N G)
    (h : Realizes w g c) : Realizes w (testFormula f :: g) c := by
  intro H v sigma legal r hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted d e hd he
  rw [predicateEq (interpretTest f)] at hd
  refine appendLeft (formulaCandidate c).closed ?_ hd
  intro L z rho admitted l hl
  have empty := hl.left
  subst l
  exact h z _ ((legal.compose permitted).compose admitted) _ (contextNatural g _ rho admitted e he)

theorem Realizes.testLeft {w : World S N G} {g c} (f : Fact S N G)
    (h : Realizes (w.assume f) g c) : Realizes w (testFormula f :: g) c := by
  intro H v sigma legal r hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted d e hd he
  rw [predicateEq (interpretTest f)] at hd
  refine appendLeft (formulaCandidate c).closed ?_ hd
  intro L z rho admitted l hl
  have empty := hl.left
  subst l
  exact h z _ (dischargeAdmissible ((legal.compose permitted).compose admitted) f hl.right) _
    (contextNatural g _ rho admitted e he)

theorem Realizes.absurd {w : World S N G} (no : w.Inconsistent) (g c) : Realizes w g c := by
  intro H v sigma legal r hr
  apply (formulaCandidate c).closed
  intro J u tau permitted d target test
  let .intro map _ := legal.compose permitted
  exact Derives.absurd (map.inconsistent no)

theorem Realizes.atomEquality {w : World S N G} {p args args'} (eq : AtomsEq w p args args') :
    Realizes w [.atom p args] (.atom p args') := by
  intro H v sigma legal r hr
  rw [predicateEq (contextSingleton _)] at hr
  intro J u tau permitted c related
  exact hr u tau permitted c
    (((FormulaEqual.atom eq).transportWith (composeSubstitution sigma tau) (legal.compose permitted)).trans related)

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
