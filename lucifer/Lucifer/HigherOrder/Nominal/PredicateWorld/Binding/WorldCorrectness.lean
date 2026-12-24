import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.WorldAction
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.WorldSemantics
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.ReplacementLaws

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.Nominal.Sets
open Inductive.Kernel.Predicate (Valuation)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)}

theorem WorldMap.termsMeaning (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (rho : Valuation M Q) (env : Environment M.toModel H) :
    substituteEnvironment M.toModel m.terms env = ((m.meaning M).toFun (rho,env)).2 := by
  induction m with
  | identity h => exact substitutionIdentity _ _
  | assignTerm t m ih =>
    change (eval M.toModel t env,substituteEnvironment M.toModel m.terms env) = _
    exact Prod.ext rfl (ih rho env)
  | assignPredicate a m ih => exact ih rho env
  | dropOrdinary h s | dropFresh h s allowed => exact substitutionDrop _ _
  | dropPredicate h K => exact substitutionIdentity _ _
  | liftOrdinary s m ih | liftFresh s allowed m ih =>
    change substituteEnvironment M.toModel (Substitution.lift s m.terms) (env.1,env.2) = _
    rw [substitutionLift]
    exact Prod.ext rfl (ih rho env.2)
  | liftPredicate K m ih => exact ih (fun i => rho (.there i)) env
  | compose m n ih jh =>
    change substituteEnvironment M.toModel (fun v => subst n.terms (m.terms v)) env = _
    rw [substitutionCompose, jh rho env]
    exact ih _ _

theorem WorldMap.predicatesMeaning (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (rho : Valuation M Q) (env : Environment M.toModel H) :
    @Eq (Valuation M P) (Replacement.valuation M m.predicates rho env) ((m.meaning M).toFun (rho,env)).1 := by
  induction m with
  | identity h => exact Replacement.valuationIdentity M rho env
  | assignTerm t m ih => exact ih rho env
  | assignPredicate a m ih =>
    change @Eq (Valuation M _) (Replacement.valuation M (Replacement.cons a m.predicates) rho env) _
    rw [Replacement.valuationCons, ih rho env]
    rfl
  | dropOrdinary h s | dropFresh h s allowed => exact Replacement.valuationIdentity M rho env
  | dropPredicate h K =>
    funext J i
    exact congrArg (fun v : Valuation M _ => v (.there i)) (Replacement.valuationIdentity M rho env)
  | liftOrdinary s m ih | liftFresh s allowed m ih =>
    change @Eq (Valuation M _) (Replacement.valuation M (Replacement.mapTerms m.predicates (Lucifer.HigherOrder.Quantified.weakeningSubstitution s)) rho env) _
    rw [Replacement.valuationMapTerms, substitutionDrop]
    exact ih rho env.2
  | liftPredicate K m ih =>
    rw [<- consTail rho]
    change @Eq (Valuation M _) (Replacement.valuation M (Replacement.lift K m.predicates) (cons (rho .here) (fun i => rho (.there i))) env) _
    rw [Replacement.valuationLift, ih]
    rfl
  | compose m n ih jh =>
    change @Eq (Valuation M _) (Replacement.valuation M (Replacement.compose m.predicates n.terms n.predicates) rho env) _
    rw [Replacement.valuationCompose, jh, n.termsMeaning M rho env, ih]
    rfl

/-- The syntactic action, including captured predicate replacement under
    both sorts of binders, agrees exactly with the independent world map. -/
theorem WorldMap.applyMeaning (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N P G) (rho : Valuation M Q) (env : Environment M.toModel H) :
    (m.apply a).interp M rho env = a.interp M ((m.meaning M).toFun (rho,env)).1 ((m.meaning M).toFun (rho,env)).2 := by
  rw [WorldMap.apply, Formula.interpReplace, Formula.interpSubstitution, m.predicatesMeaning, m.termsMeaning]

theorem WorldMap.applyMap (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N P G) :
    (m.apply a).meaning M = (a.meaning M).compose (m.meaning M) := by
  apply Map.ext
  funext x
  apply ResourceAction.Assertion.ext M.action
  change (((m.apply a).meaning M).toFun (x.1,x.2)).predicate.toFun = _
  rw [Formula.agreement, m.applyMeaning]
  exact (a.agreement M _ _).symm

theorem WorldMap.applyEntails (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M)
    {h : History S N P G} {k : History S N Q H} (m : WorldMap h k)
    {a b : Formula S N P G} (entails : Entails M h (a.meaning M) (b.meaning M)) :
    Entails M k ((m.apply a).meaning M) ((m.apply b).meaning M) := by
  rw [m.applyMap, m.applyMap]
  exact m.entails M symbols entails

theorem WorldMap.applyIdentity {h : History S N P G} (a : Formula S N P G) : (WorldMap.identity h).apply a = a := by
  change (a.substitute (Lucifer.HigherOrder.Quantified.identitySubstitution G)).replace (Replacement.identity P G) = a
  rw [Formula.substituteIdentity, Formula.replaceIdentity]

/-- Exact equality of interpretations for sequential and composed actions.
    A literal syntactic composition theorem is a separate obligation. -/
theorem WorldMap.applyComposeMeaning (M : Scoped.SupportedModel S N) {R J}
    {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : WorldMap h k) (n : WorldMap k l) (a : Formula S N P G) :
    ((m.compose n).apply a).meaning M = (n.apply (m.apply a)).meaning M := by
  rw [WorldMap.applyMap, WorldMap.applyMap, WorldMap.applyMap]
  apply Map.ext
  rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
