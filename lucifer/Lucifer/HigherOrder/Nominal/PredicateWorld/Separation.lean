import Lucifer.HigherOrder.Nominal.PredicateWorld.Quantification
import Lucifer.HigherOrder.Nominal.Scoped.BagModel

namespace Lucifer.HigherOrder.Nominal.PredicateWorld
open Lucifer.Nominal (Name Bag Outside Cofinite)
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Valuation valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}

theorem ownershipEquivariant (p : Permutation) (a : Name) :
    BagModel.owns (p.apply a) = BagModel.resources.assertions.action.act p (BagModel.owns a) := by
  apply ResourceAction.Assertion.ext BagModel.resources
  funext r
  apply propext
  change r = Bag.single (p.apply a) <-> BagModel.permute p.inverse r = Bag.single a
  rw [<- BagModel.permuteSingle p a]
  constructor
  . intro eq
    rw [eq]
    exact BagModel.action.cancelLeft p (Bag.single a)
  . intro eq
    exact (BagModel.action.cancelRight p r).symm.trans (congrArg (BagModel.permute p) eq)

theorem ownershipInjective {a b : Name} (eq : BagModel.owns a = BagModel.owns b) : a = b := by
  have same := congrArg (fun v : BagModel.resources.Assertion => v.predicate.toFun (Bag.single a)) eq
  have bags : Bag.single a = Bag.single b := Eq.mp same rfl
  have counts := congrArg (fun r : Bag => r.count a) bags
  by_cases ab : a = b
  . exact ab
  . simp [Bag.single, ab] at counts

/-- Owning an allocation retains its nominal identity in the support of
    the assertion; the name cannot be fresh for its own ownership. -/
theorem ownershipNotFresh (a : Name) : Not (Fresh BagModel.resources.assertions a (BagModel.owns a)) := by
  intro fresh
  let .intro E (.intro support outside) := fresh
  have nameFresh : Fresh Space.names a a := .intro E (.intro (fun p hp =>
    ownershipInjective ((ownershipEquivariant p a).trans (support p hp))) outside)
  exact (freshName a a).mp nameFresh rfl

def ownedPredicate (S : Signature) (N : List (Ty S.arity)) (a : Name) :
    (predicateSpace (scopedBagModel S N) []).Carrier :=
  Map.constant _ (BagModel.owns a)

theorem ownedPredicateNotFresh (a : Name) :
    Not (Fresh (predicateSpace (scopedBagModel S N) []) a (ownedPredicate S N a)) := by
  intro fresh
  apply ownershipNotFresh a
  exact freshApplication (x := PUnit.unit) fresh (.intro [] (.intro (fun _ _ => rfl) (fun h => nomatch h)))

/-- Each individual supported predicate admits cofinitely many fresh names. -/
theorem eachPredicateCofinite (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) :
    forall v : (predicateSpace M K).Carrier, Cofinite (fun a => Fresh (predicateSpace M K) a v) :=
  freshCofinite (predicateSpace M K)

/-- There is no cofinite set fresh for every predicate value at once.
    In particular, predicate universal quantification and nabla cannot be
    freely interchanged under these full supported-predicate semantics. -/
theorem notUniformlyFresh :
    Not (Cofinite (fun a => forall v : (predicateSpace (scopedBagModel S N) []).Carrier,
      Fresh (predicateSpace (scopedBagModel S N) []) a v)) := by
  intro h
  let .intro E he := h
  let .intro a ha := Lucifer.Nominal.existsFresh E
  exact ownedPredicateNotFresh a (he a ha (ownedPredicate S N a))

def emptyValuation (M : Scoped.SupportedModel S N) : Valuation M [] := fun i => nomatch i

theorem emptyLegal (M : Scoped.SupportedModel S N) : Legal M .empty (emptyValuation M) PUnit.unit := True.intro

theorem emptyEnvironmentFresh (M : Scoped.SupportedModel S N) (a : Name) :
    Fresh (environmentSpace M [] []) a (emptyValuation M,PUnit.unit) :=
  freshProduct.mpr (.intro (emptyFresh M a _) (.intro [] (.intro (fun _ _ => rfl) (fun h => nomatch h))))

theorem emptyFreshLegal (M : Scoped.SupportedModel S N) (s : Ty S.arity) (allowed : List.Mem s N)
    (a : Name) (outside : Outside a M.parameters) :
    Legal M (.fresh s allowed .empty) (emptyValuation M) ((M.domain s allowed).atom a,PUnit.unit) :=
  .intro True.intro (.intro a (.intro rfl (.intro outside (emptyEnvironmentFresh M a))))

theorem earlierOwnedPredicateIllegal (s : Ty S.arity) (allowed : List.Mem s N) (a : Name) :
    Not (Legal (scopedBagModel S N) (.fresh s allowed (.predicate [] .empty))
      (cons (ownedPredicate S N a) (emptyValuation _))
      (((scopedBagModel S N).domain s allowed).atom a,PUnit.unit)) := by
  intro legal
  exact ownedPredicateNotFresh a (earlierPredicate _ allowed .empty _ _ _ a legal)

theorem laterOwnedPredicateLegal (s : Ty S.arity) (allowed : List.Mem s N) (a : Name)
    (outside : Outside a (scopedBagModel S N).parameters) :
    Legal (scopedBagModel S N) (.predicate [] (.fresh s allowed .empty))
      (cons (ownedPredicate S N a) (emptyValuation _))
      (((scopedBagModel S N).domain s allowed).atom a,PUnit.unit) :=
  laterPredicate _ (emptyFreshLegal _ s allowed a outside) _

/-- Erasing predicate declarations forgets a real legality condition. The
    two histories have identical term histories, but different legal values. -/
theorem termErasureInsufficient (s : Ty S.arity) (allowed : List.Mem s N) (a : Name)
    (outside : Outside a (scopedBagModel S N).parameters) :
    Scoped.History.Legal (scopedBagModel S N).toScopedModel
      (History.fresh s allowed (.predicate [] .empty)).terms
      (((scopedBagModel S N).domain s allowed).atom a,PUnit.unit) /\
    Not (Legal (scopedBagModel S N) (.fresh s allowed (.predicate [] .empty))
      (cons (ownedPredicate S N a) (emptyValuation _))
      (((scopedBagModel S N).domain s allowed).atom a,PUnit.unit)) :=
  .intro (legalTerms _ (.predicate [] (.fresh s allowed .empty)) _ _
    (laterOwnedPredicateLegal s allowed a outside)) (earlierOwnedPredicateIllegal s allowed a)

/-- A constant supported predicate assignment preserves the empty history
    but cannot in general be lifted past an already chosen fresh name. -/
def ownershipAssignment (S : Signature) (N : List (Ty S.arity)) (a : Name) :
    Map (environmentSpace (scopedBagModel S N) [] []) (environmentSpace (scopedBagModel S N) [[]] []) :=
  assignPredicate _ [] (Map.identity _) (Map.constant _ (ownedPredicate S N a))

theorem ownershipAssignmentPreserves (a : Name) :
    Preserves (scopedBagModel S N) (.predicate [] .empty) .empty (ownershipAssignment S N a) :=
  predicateAssignPreserves _ [] (identityPreserves _ .empty) _

theorem unrestrictedFreshLiftFails (s : Ty S.arity) (allowed : List.Mem s N) (a : Name)
    (outside : Outside a (scopedBagModel S N).parameters) :
    Not (Preserves (scopedBagModel S N) (.fresh s allowed (.predicate [] .empty))
      (.fresh s allowed .empty) (liftTerm _ s (ownershipAssignment S N a))) := by
  intro h
  exact earlierOwnedPredicateIllegal s allowed a
    (h _ _ (emptyFreshLegal _ s allowed a outside))

/-- All mixed histories have concrete legal interpretations. The freshness
    side condition is therefore not making the preceding results vacuous. -/
theorem historyInhabited {P G} (h : History S N P G) :
    exists rho env, Legal (scopedBagModel S N) h rho env := by
  induction h with
  | empty => exact .intro (emptyValuation _) (.intro PUnit.unit True.intro)
  | ordinary s h ih =>
    let .intro rho (.intro env legal) := ih
    exact .intro rho (.intro (nameValue 0 s,env) legal)
  | predicate K h ih =>
    let .intro rho (.intro env legal) := ih
    exact .intro (cons (Map.constant _ BagModel.resources.one) rho) (.intro env legal)
  | fresh s allowed h ih =>
    let .intro rho (.intro env legal) := ih
    let .intro E he := cofiniteLegal (scopedBagModel S N) allowed legal
    let .intro a ha := Lucifer.Nominal.existsFresh E
    exact .intro rho (.intro (((scopedBagModel S N).domain s allowed).atom a,env) (he a ha))

def freshnessTest (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) :
    Map (Space.names.product (predicateSpace M K)) M.action.assertions :=
  M.test.compose (freshness (predicateSpace M K))

/-- Interpret "forall p. nabla a. fresh a p" directly in the supported
    resource model. These are semantic expressions, not new object syntax. -/
def allThenGeneric (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) : M.action.Assertion :=
  M.action.all (M.action.generic.compose (Map.curry ((freshnessTest M K).compose
    ((Map.second _ _).pair (Map.first _ _)))))

def genericThenAll (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) : M.action.Assertion :=
  M.action.nabla ((M.action.universal (predicateSpace M K)).compose (Map.curry (freshnessTest M K)))

theorem allThenGenericHolds (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (r : M.resources.pcm.Resource) (discard : M.resources.discard r) :
    (allThenGeneric M K).predicate.toFun r := by
  intro v
  let .intro E he := eachPredicateCofinite M K v
  exact .intro E (fun a ha => .intro discard (he a ha))

theorem genericThenAllFails (r : Bag) :
    Not ((genericThenAll (scopedBagModel S N) []).predicate.toFun r) := by
  intro h
  apply notUniformlyFresh (S := S) (N := N)
  let .intro E he := h
  exact .intro E (fun a ha v => (he a ha v).2)

theorem predicateGenericDoNotCommute :
    Not (allThenGeneric (scopedBagModel S N) [] = genericThenAll (scopedBagModel S N) []) := by
  intro same
  have valid := allThenGenericHolds (scopedBagModel S N) [] Bag.empty rfl
  rw [same] at valid
  exact genericThenAllFails Bag.empty valid

end Lucifer.HigherOrder.Nominal.PredicateWorld
