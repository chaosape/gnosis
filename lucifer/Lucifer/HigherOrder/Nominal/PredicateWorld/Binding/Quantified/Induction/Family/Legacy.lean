import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Agreement

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Legacy
open Inductive.Kernel.Predicate (Slot Valuation)
open Inductive.Mutual.Nested
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

/-- Translate every signed legacy equation constructor. Fixed formula leaves
    retain their old interpretation; this is not yet a translation of their
    internal derivations into the quantified judgment. -/
def pattern {R G sign} (a : Inductive.Positive.Pattern S N R sign G) : Formula S N R G :=
  match a with
  | .recur i args => .pred i args
  | .fixed a => .fixed a
  | .tensor a b => .tensor (pattern a) (pattern b)
  | .lolli a b => .lolli (pattern a) (pattern b)
  | .conj a b => .conj (pattern a) (pattern b)
  | .plus a b => .plus (pattern a) (pattern b)
  | .bang a => .bang (pattern a)
  | .all s a => .all s (pattern a)
  | .ex s a => .ex s (pattern a)
  | .nabla s allowed a => .nabla s allowed (pattern a)

def translate (b : Inductive.Positive.Family S N R) : Bodies S N R P G :=
  fun i => ((pattern (b i)).rename (Slots.left P)).substitute (formalArguments _ G)

theorem patternVariance {R G sign} (a : Inductive.Positive.Pattern S N R sign G) :
    Variance (fun _ => true) sign (pattern a) := by
  match a with
  | .recur i args => exact .active _ _ rfl
  | .fixed a => exact .fixed a
  | .tensor a b => exact .tensor (patternVariance a) (patternVariance b)
  | .lolli a b => exact .lolli (patternVariance a) (patternVariance b)
  | .conj a b => exact .conj (patternVariance a) (patternVariance b)
  | .plus a b => exact .plus (patternVariance a) (patternVariance b)
  | .bang a => exact .bang (patternVariance a)
  | .all s a => exact .all (patternVariance a)
  | .ex s a => exact .ex (patternVariance a)
  | .nabla s allowed a => exact .nabla allowed (patternVariance a)
termination_by structural a

theorem translatePositive (b : Inductive.Positive.Family S N R) : Positive (translate (P := P) (G := G) b) := by
  intro K i
  have renamed := (patternVariance (b i)).rename (Slots.left P) (familyMask R P)
    (fun j => Slots.joinLeft (fun _ => true) (fun _ => false) j)
  exact renamed.substitute (formalArguments K G)

theorem patternMeaning (M : Scoped.SupportedModel S N) {R G sign} (a : Inductive.Positive.Pattern S N R sign G)
    (values : Valuation M R) (env : Environment M.toModel G) :
    (pattern a).interp M values env =
      Inductive.Positive.Pattern.evaluate M (fun i args => ((values i).toFun args).predicate.toFun) a env := by
  match a with
  | .recur i args | .fixed a => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [pattern, Formula.interp, Inductive.Positive.Pattern.evaluate, patternMeaning M a, patternMeaning M b]
  | .bang a => simp only [pattern, Formula.interp, Inductive.Positive.Pattern.evaluate, patternMeaning M a]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [pattern, Formula.interp, Inductive.Positive.Pattern.evaluate, patternMeaning M a]
termination_by structural a

theorem translateMeaning (M : Scoped.SupportedModel S N) (b : Inductive.Positive.Family S N R)
    (rho : Valuation M P) (env : Environment M.toModel G) (values : Valuation M R)
    (i : Slot R K) (args : Environment M.toModel K) :
    (translate b i).interp M (Slots.join values rho) (joinEnvironment M K G args env) =
      Inductive.Positive.Pattern.evaluate M (fun i args => ((values i).toFun args).predicate.toFun) (b i) args := by
  rw [translate, Formula.interpSubstitution, formalEnvironment, Formula.interpRename]
  have same : @Eq (Valuation M R) (fun i => Slots.join values rho (Slots.left P i)) values := by
    funext J j
    exact Slots.joinLeft values rho j
  rw [same, patternMeaning]

theorem oldFixedMeaning (M : Scoped.SupportedModel S N) (b : Inductive.Positive.Family S N R)
    (i : Slot R K) (args : Environment M.toModel K) :
    Inductive.Positive.Pattern.evaluate M
        (fun i args => ((Inductive.Positive.familyLeast M b i).toFun args).predicate.toFun) (b i) args =
      ((Inductive.Positive.familyLeast M b i).toFun args).predicate.toFun := by
  rw [<- Inductive.Positive.familyOperatorAgreement]
  exact congrArg (fun values : Valuation M R => ((values i).toFun args).predicate.toFun)
    (Inductive.Positive.familyLeastFixed M b)

/-- Equality with the established supported simultaneous least fixed point.
    This uses its semantic fixed-point/leastness laws, never its cut theorem.
    New closure follows from quantified core soundness on derived family rules. -/
theorem leastAgreement (b : Inductive.Positive.Family S N R) (h : History S N P G)
    (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (legal : Legal M h rho env) :
    @Eq (Valuation M R) (semanticLeast M rho env (translate b)) (Inductive.Positive.familyLeast M b) := by
  have oldClosed : Prefixed M rho env (translate b) (Inductive.Positive.familyLeast M b) := by
    intro K i args r member
    rw [translateMeaning, oldFixedMeaning] at member
    exact member
  have newClosed : Prefixed M rho env (translate b) (semanticLeast M rho env (translate b)) := Positive.semanticLeastPrefixed (translatePositive b) h M rho env legal
  have oldBelow : Inductive.Kernel.Predicate.Family.Below M (Inductive.Positive.familyLeast M b)
      (semanticLeast M rho env (translate b)) := Inductive.Positive.familyLeastInduction M b (semanticLeast M rho env (translate b)) (by
    intro K i args r member
    apply newClosed i args r
    rw [translateMeaning]
    exact member)
  funext K i
  apply Map.ext
  funext args
  apply ResourceAction.Assertion.ext M.action
  funext r
  apply propext
  exact .intro (fun member => semanticLeastBelowPrefixed M rho env (translate b) _ oldClosed i args member)
    (oldBelow i args r)

theorem callMeaning (b : Inductive.Positive.Family S N R) (h : History S N P G)
    (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (legal : Legal M h rho env) (i : Slot R K) (args : Substitution S K G) :
    (leastAt (translate b) i args).interp M rho env = Inductive.Positive.interp M (.mu b i args) env := by
  rw [<- leastOpen (translate b) i args, Formula.openArgumentsMeaning]
  change ((semanticLeast M rho env (translate b) i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun = _
  exact congrArg (fun values : Valuation M R => ((values i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun)
    (leastAgreement b h M rho env legal)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Legacy
