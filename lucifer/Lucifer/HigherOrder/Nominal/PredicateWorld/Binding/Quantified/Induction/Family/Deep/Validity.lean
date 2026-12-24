import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Transport
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Semantics
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactWorldSoundness
import Lucifer.HigherOrder.Nominal.Equational.Environment

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot Valuation)
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)} {P G}

theorem historyLegal (M : Scoped.SupportedModel S N) (h : Scoped.History S N G)
    (rho : Valuation M []) (env : Environment M.toModel G)
    (legal : Scoped.History.Legal M.toScopedModel h env) : Legal M (history h) rho env := by
  induction h with
  | empty => trivial
  | ordinary s h ih => exact ih env.2 legal
  | fresh s allowed h ih =>
    let .intro previous (.intro a (.intro eq (.intro outside fresh))) := legal
    exact .intro (ih env.2 previous) (.intro a (.intro eq (.intro outside
      (freshProduct.mpr (.intro (emptyFresh M a rho) fresh)))))

theorem contextMeaning (M : Scoped.SupportedModel S N) (g : Inductive.Positive.Context S N G)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    interpContext M rho (context g) env = Inductive.Positive.interpContext M g env := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [context, List.map_cons, interpContext, Inductive.Positive.interpContext, Quantified.interp, embedMeaning]
    exact congrArg (M.resources.pcm.star (Inductive.Positive.interp M a env)) ih

/-- Any quantified proof of a translated sequent is sound in the original
    resource semantics, even if it uses impredicative intermediate formulas. -/
theorem translatedSoundness {mode : Mode} {w : Equational.World S N G} {g c}
    (p : AssumedFacts.Derives mode (world w) (context g) (embed c))
    (M : Scoped.SupportedModel S N) (env : Environment M.toModel G)
    (legal : Equational.World.Legal M.toScopedModel w env) :
    forall r, Inductive.Positive.interpContext M g env r -> Inductive.Positive.interp M c env r := by
  let rho : Valuation M [] := fun {K} (i : Slot [] K) => nomatch i
  have valid := AssumedFacts.soundness p M rho env (historyLegal M w.history rho env legal.1) legal.2
  simp only [Quantified.interp, embedMeaning, contextMeaning] at valid
  exact valid

/-- Re-establish source soundness through the checked bridge and core only. -/
theorem sourceSoundness {mode : Mode} {w : Equational.World S N G} {g c}
    (p : Inductive.Positive.Derives mode w g c)
    (M : Scoped.SupportedModel S N) (env : Environment M.toModel G)
    (legal : Equational.World.Legal M.toScopedModel w env) :
    forall r, Inductive.Positive.interpContext M g env r -> Inductive.Positive.interp M c env r :=
  translatedSoundness (derivation p) M env legal

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
