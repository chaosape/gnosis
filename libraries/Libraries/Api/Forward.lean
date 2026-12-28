import Libraries.Api.Clauses
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Rules

/-! Construction uses the checked fold and the ordinary right rules.
No semantic validity assumption enters the proof. -/
namespace Gnosis.Libraries.Api

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries.Object

open Logic.HigherOrder.Quantified (composeSubstitution weakeningSubstitution identitySubstitution)
variable {G : Scope} {R : Slots}

def Ground (r : Inputs G) (s : Substitution signature G []) : Prop :=
  forall v : Var G U, s v = Object.quote (r v)

theorem Ground.single (d : Data) :
    Ground (Api.single d) (unarySubstitution (Object.quote d)) := by
  intro i
  cases i with
  | here => rfl
  | there k => nomatch k

theorem Expr.ground {r : Inputs G} {s : Substitution signature G []}
    (ok : Ground r s) (a : Expr G) : subst s a.term = Object.quote (a.get r) := by
  induction a with
  | var i => exact ok i
  | leaf => rfl
  | fork a b ha hb =>
    change Object.fork (subst s a.term) (subst s b.term) =
      Object.fork (Object.quote _) (Object.quote _)
    rw [ha, hb]

theorem Ground.lift {r : Inputs G} {s : Substitution signature G []}
    (ok : Ground r s) (d : Data) :
    Ground (bind r d)
      (composeSubstitution (s.lift U) (Substitution.single (Object.quote d))) := by
  intro i
  cases i with
  | here => rfl
  | there j => exact (instantiateWeaken (s j) (Object.quote d)).trans (ok j)

private theorem cancelLift (r : Replacement signature [] R [] [])
    (d : Data) :
    @Eq (Replacement signature [] R [] [])
      (Replacement.mapTerms (r.mapTerms (weakeningSubstitution U)) (Substitution.single (Object.quote d))) r := by
  rw [Replacement.mapTermsComposition]
  have eq : @Eq (Substitution signature [] [])
      (composeSubstitution (weakeningSubstitution U) (Substitution.single (Object.quote d)))
      (identitySubstitution []) := by
    funext A i
    nomatch i
  rw [eq, Replacement.mapTermsIdentity]

def Provable (p : Program R) (i : Slot R [U]) (d : Data) :=
  CutFree (PredicateWorld.History.empty (S := signature) (N := [])) []
    (Source.call p.equations i (unarySubstitution (Object.quote d)))

theorem Run.derive {p : Program R} {r : Inputs G} {a : Body R G}
    (run : Run p r a) (s : Substitution signature G []) (ok : Ground r s) :
    CutFree (PredicateWorld.History.empty (S := signature) (N := [])) []
      (((Source.template a.compile).substitute s).replace (Source.result p.equations)) := by
  induction run with
  | yes => exact Derives.oneR
  | @equal _ _ a b same =>
    change CutFree _ [] (Formula.fact (.equal (subst s a.term) (subst s b.term)))
    rw [a.ground ok, b.ground ok, same]
    exact Derives.factR (Equational.Entails.refl _) Derives.oneR
  | both _ _ ia ib => exact Derives.tensorR (ia s ok) (ib s ok)
  | left _ ih => exact Derives.plusR1 (ih s ok)
  | right _ ih => exact Derives.plusR2 (ih s ok)
  | witness d _ ih =>
    simp only [Body.compile, Source.template, Formula.substitute, Formula.replace]
    apply Derives.exR (Object.quote d)
    rw [Formula.instantiateTerm, Formula.replaceSubstitute, Formula.substituteComposition,
      cancelLift]
    exact ih _ (ok.lift d)
  | @call _ r i x _ ih =>
    simp only [Body.compile, Source.template, Formula.substitute, Formula.replace]
    unfold Source.result
    rw [Family.leastOpen]
    apply Source.introduce (mode := .free) p.equations p.accepted
    apply ih
    intro j
    cases j with
    | here => exact x.ground ok
    | there k => nomatch k

theorem forward {p : Program R} {i : Slot R [U]} {d : Data}
    (run : Holds p i d) : Provable p i d :=
  Source.introduce (mode := .free) p.equations p.accepted i _
    (Run.derive run _ (Ground.single d))

end Gnosis.Libraries.Api
