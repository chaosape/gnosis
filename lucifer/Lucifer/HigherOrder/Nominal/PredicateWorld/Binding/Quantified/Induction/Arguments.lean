import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.EqualityRules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Close formal arguments from the tail inward, matching History.arguments.
    The body retains its original head-first de Bruijn argument order. -/
def allArguments {P G} : (K : List (Ty S.arity)) -> Formula S N P (K ++ G) -> Formula S N P G
  | [], a => a
  | s :: K, a => allArguments K (.all s a)

theorem allArgumentsSubstitute {P G H} (K : List (Ty S.arity)) (a : Formula S N P (K ++ G))
    (sigma : Substitution S G H) :
    (allArguments K a).substitute sigma = allArguments K (a.substitute (underArguments K sigma)) := by
  induction K with
  | nil => rfl
  | cons s K ih => exact ih (.all s a)

theorem allArgumentsRename {P Q G} (K : List (Ty S.arity)) (a : Formula S N P (K ++ G))
    (rho : Renaming P Q) : (allArguments K a).rename rho = allArguments K (a.rename rho) := by
  induction K with
  | nil => rfl
  | cons s K ih => exact ih (.all s a)

theorem allArgumentsReplace {P Q G} (K : List (Ty S.arity)) (a : Formula S N P (K ++ G))
    (r : Replacement S N P Q G) :
    (allArguments K a).replace r = allArguments K (a.replace (Replacement.mapTerms r (captureArguments K G))) := by
  induction K with
  | nil =>
    change a.replace r = a.replace (Replacement.mapTerms r (identitySubstitution G))
    rw [Replacement.mapTermsIdentity]
  | cons s K ih =>
    rw [allArguments, ih]
    change allArguments K (.all s (a.replace (Replacement.mapTerms
      (Replacement.mapTerms r (captureArguments K G)) (weakeningSubstitution s)))) = _
    rw [Replacement.mapTermsComposition]
    rfl

theorem allArgumentsRight {mode : Mode} {P G} {h : History S N P G} {g : Context S N P G}
    (K : List (Ty S.arity)) (a : Formula S N P (K ++ G))
    (p : Derives mode (Binding.History.arguments K h) (g.map (Formula.substitute (captureArguments K G))) a) :
    Derives mode h g (allArguments K a) := by
  induction K with
  | nil =>
    have ident : g.map (Formula.substitute (captureArguments [] G)) = g := by
      change g.map (Formula.substitute (identitySubstitution G)) = g
      have fn : Formula.substitute (identitySubstitution G) = (id : Formula S N P G -> Formula S N P G) :=
        funext Formula.substituteIdentity
      rw [fn, List.map_id]
    rw [ident] at p
    exact p
  | cons s K ih =>
    apply ih (.all s a)
    apply Derives.allR
    simp only [weakenTerm, List.map_map, Function.comp_def, Formula.substituteComposition]
    exact p

theorem openHead {P G K s} (a : Formula S N P (s :: K ++ G)) (args : Substitution S (s :: K) G) :
    (a.substitute (liftSubstitution s (appendSubstitution (fun v => args (.there v)) (identitySubstitution G)))).instantiateTerm (args .here) =
      a.openArguments args := by
  rw [Formula.instantiateTerm, Formula.substituteComposition]
  apply congrArg (fun sigma : Substitution S (s :: K ++ G) G => a.substitute sigma)
  funext t v
  cases v with
  | here => rfl
  | there v => exact HigherOrder.instantiateWeaken _ _

theorem allArgumentsLeft {P G} {h : History S N P G} (K : List (Ty S.arity))
    (a : Formula S N P (K ++ G)) (args : Substitution S K G) :
    CutFree h [allArguments K a] (a.openArguments args) := by
  induction K with
  | nil =>
    change CutFree h [a] (a.substitute (identitySubstitution G))
    rw [Formula.substituteIdentity]
    exact .id
  | cons s K ih =>
    have first := ih (.all s a) (fun v => args (.there v))
    have second : CutFree h [(Formula.all s a).openArguments (fun v => args (.there v))] (a.openArguments args) := by
      apply Derives.allL (args .here)
      rw [openHead]
      exact .id
    exact cutAdmissible first second

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
