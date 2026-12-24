import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.FamilySemantics
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Rules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Inductive.Kernel.Predicate (Slot Template Valuation)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G : List (Ty S.arity)}

/-- Arbitrary quantified formulas may instantiate source predicate slots,
    including open formulas with captured terms and predicate parameters. -/
theorem instanceMeaning (M : Scoped.SupportedModel S N) (a : Template S N R G)
    (v : Replacement S N R P G) (rho : Valuation M P) (env : Environment M.toModel G) :
    ((template a).replace v).interp M rho env = a.interp M (Replacement.valuation M v rho env) env := by
  rw [Formula.interpReplace, templateMeaning]

/-- Direct source semantics uses only source templates and a predicate valuation. -/
def contextMeaning (M : Scoped.SupportedModel S N) (rho : Valuation M R) :
    List (Template S N R G) -> Environment M.toModel G -> M.resources.pcm.Pred
  | [], _ => M.resources.discard
  | a :: g, env => M.resources.pcm.star (a.interp M rho env) (contextMeaning M rho g env)

theorem specificationMeaning (M : Scoped.SupportedModel S N) (e : Equations S N R) (positive : check e = true)
    (a : Template S N R G) (rho : Valuation M P) (env : Environment M.toModel G) :
    (specification e a).interp M rho env = a.interp M ((system e positive).meaning M) env := by
  rw [specification, instanceMeaning]
  change a.interp M (Family.semanticLeast M rho env (bodies e)) env = _
  rw [resultMeaning M e positive rho env]

theorem specificationContextMeaning (M : Scoped.SupportedModel S N) (e : Equations S N R) (positive : check e = true)
    (g : List (Template S N R G)) (rho : Valuation M P) (env : Environment M.toModel G) :
    interpContext M rho (specificationContext e g) env = contextMeaning M ((system e positive).meaning M) g env := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [specificationContext, List.map_cons, interpContext, Quantified.interp, specificationMeaning M e positive, contextMeaning]
    exact congrArg (M.resources.pcm.star (a.interp M ((system e positive).meaning M) env)) ih

/-- Any core proof of an elaborated source sequent is valid in the original
    simultaneous resource semantics, including impredicative intermediate steps. -/
theorem specificationSoundness (e : Equations S N R) (positive : check e = true)
    {mode : Mode} {h : History S N P G} {g : List (Template S N R G)} {c : Template S N R G}
    (p : Derives mode h (specificationContext e g) (specification e c))
    (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (legal : Legal M h rho env) :
    forall r, contextMeaning M ((system e positive).meaning M) g env r -> c.interp M ((system e positive).meaning M) env r := by
  have valid := Quantified.soundness p M rho env legal
  rw [specificationContextMeaning M e positive, Quantified.interp, specificationMeaning M e positive] at valid
  exact valid

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
