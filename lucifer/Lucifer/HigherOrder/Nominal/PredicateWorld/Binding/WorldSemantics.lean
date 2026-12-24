import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.WorldMap
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Closure

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Slot valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)}

def assignTerm (M : Scoped.SupportedModel S N) {s} (t : Term S H s)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) :
    Map (environmentSpace M Q H) (environmentSpace M P (s :: G)) :=
  ((Map.first _ _).compose f).pair (((denote M.toModel t).compose (Map.second _ _)).pair ((Map.second _ _).compose f))

def WorldMap.meaning (M : Scoped.SupportedModel S N)
    {P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)} {h : History S N P G} {k : History S N Q H} :
    WorldMap h k -> Map (environmentSpace M Q H) (environmentSpace M P G)
  | .identity _ => Map.identity _
  | .assignTerm t m => Binding.assignTerm M t (WorldMap.meaning M m)
  | .assignPredicate a m => PredicateWorld.assignPredicate M _ (WorldMap.meaning M m) (a.abstract M)
  | .dropOrdinary _ s | .dropFresh _ s _ => dropTerm M s
  | .dropPredicate _ K => PredicateWorld.dropPredicate M K
  | .liftOrdinary s m | .liftFresh s _ m => liftTerm M s (WorldMap.meaning M m)
  | .liftPredicate K m => PredicateWorld.liftPredicate M K (WorldMap.meaning M m)
  | .compose m n => (WorldMap.meaning M m).compose (WorldMap.meaning M n)

theorem dropTermSupported (M : Scoped.SupportedModel S N) {E} (s : Ty S.arity) :
    SupportedBy E (dropTerm (P := P) (G := G) M s) := SupportedBy.ofEquiv (fun _ _ _ => rfl)

theorem dropPredicateSupported (M : Scoped.SupportedModel S N) {E} (K : List (Ty S.arity)) :
    SupportedBy E (dropPredicate (P := P) (G := G) M K) := SupportedBy.ofEquiv (by
  intro p _ x
  apply Prod.ext
  . funext J i
    rfl
  . rfl)

theorem assignTermSupported (M : Scoped.SupportedModel S N) {s} (t : Term S H s)
    {f : Map (environmentSpace M Q H) (environmentSpace M P G)} (hf : SupportedBy M.parameters f) :
    SupportedBy M.parameters (assignTerm M t f) :=
  (SupportedBy.first.compose hf).pair (((SupportedBy.term M t).compose SupportedBy.second).pair (SupportedBy.second.compose hf))

theorem assignPredicateSupported (M : Scoped.SupportedModel S N) {K E}
    {f : Map (environmentSpace M Q H) (environmentSpace M P G)}
    {v : Map (environmentSpace M Q H) (predicateSpace M K)} (hf : SupportedBy E f) (hv : SupportedBy E v) :
    SupportedBy E (PredicateWorld.assignPredicate M K f v) := by
  have hc : SupportedBy E (predicateCons (P := P) (K := K) M) := SupportedBy.ofEquiv (by
    intro p _ x
    funext J i
    cases i <;> rfl)
  exact (hc.compose (hv.pair (SupportedBy.first.compose hf))).pair (SupportedBy.second.compose hf)

theorem liftTermSupported (M : Scoped.SupportedModel S N) {E} (s : Ty S.arity)
    {f : Map (environmentSpace M Q H) (environmentSpace M P G)} (hf : SupportedBy E f) :
    SupportedBy E (liftTerm M s f) := by
  have base := hf.compose (dropTermSupported M s)
  exact (SupportedBy.first.compose base).pair
    ((SupportedBy.ofEquiv (fun _ _ _ => rfl)).pair (SupportedBy.second.compose base))

theorem liftPredicateSupported (M : Scoped.SupportedModel S N) {E} (K : List (Ty S.arity))
    {f : Map (environmentSpace M Q H) (environmentSpace M P G)} (hf : SupportedBy E f) :
    SupportedBy E (liftPredicate M K f) :=
  assignPredicateSupported M (hf.compose (dropPredicateSupported M K))
    ((SupportedBy.project _ .here).compose SupportedBy.first)

theorem WorldMap.supported (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M)
    {h : History S N P G} {k : History S N Q H} (m : WorldMap h k) :
    SupportedBy M.parameters (WorldMap.meaning M m) := by
  induction m with
  | identity h => exact SupportedBy.identity
  | assignTerm t m ih => exact assignTermSupported M t ih
  | assignPredicate a m ih => exact assignPredicateSupported M ih (a.abstractSupported M symbols)
  | dropOrdinary h s | dropFresh h s allowed => exact dropTermSupported M s
  | dropPredicate h K => exact dropPredicateSupported M K
  | liftOrdinary s m ih | liftFresh s allowed m ih => exact liftTermSupported M s ih
  | liftPredicate K m ih => exact liftPredicateSupported M K ih
  | compose m n ih jh => exact ih.compose jh

/-- Every syntactically generated world substitution preserves legal mixed
    histories in models satisfying the explicit predicate-signature law.
    In particular, fresh lifting is justified by a proved support bound. -/
theorem WorldMap.preserves (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M)
    {h : History S N P G} {k : History S N Q H} (m : WorldMap h k) : Preserves M h k (WorldMap.meaning M m) := by
  induction m with
  | identity h => exact identityPreserves M h
  | assignTerm t m ih => exact fun rho env legal => ih rho env legal
  | assignPredicate a m ih => exact predicateAssignPreserves M _ ih _
  | dropOrdinary h s => exact ordinaryDropPreserves M h s
  | dropFresh h s allowed => exact freshDropPreserves M h s allowed
  | dropPredicate h K => exact predicateDropPreserves M h K
  | liftOrdinary s m ih => exact ordinaryLiftPreserves M s ih
  | liftFresh s allowed m ih => exact freshLiftPreserves M s allowed ih (m.supported M symbols)
  | liftPredicate K m ih => exact predicateLiftPreserves M K ih
  | compose m n ih jh => exact composePreserves M ih jh

theorem WorldMap.entails (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M)
    {h : History S N P G} {k : History S N Q H} (m : WorldMap h k)
    {a b : Map (environmentSpace M P G) M.action.assertions} (hEntails : Entails M h a b) :
    Entails M k (a.compose (WorldMap.meaning M m)) (b.compose (WorldMap.meaning M m)) :=
  entailsSubstitution M (m.preserves M symbols) hEntails

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
