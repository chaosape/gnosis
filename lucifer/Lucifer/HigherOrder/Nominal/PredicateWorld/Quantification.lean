import Lucifer.HigherOrder.Nominal.PredicateWorld.Substitution

namespace Lucifer.HigherOrder.Nominal.PredicateWorld
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)}

def extendPredicate (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) :
    Map ((environmentSpace M P G).product (predicateSpace M K)) (environmentSpace M (K :: P) G) where
  toFun := fun x => (cons x.2 x.1.1,x.1.2)
  finite := .intro [] (functionSupport.mpr (by
    intro p _ x
    apply Prod.ext
    . funext J i
      cases i <;> rfl
    . rfl))

/-- The semantic binder ranges over all supported predicate values of the
    declared argument signature. These maps are not object inference rules. -/
def predicateBody (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions) :
    Map (environmentSpace M P G) ((predicateSpace M K).arrow M.action.assertions) :=
  Map.curry (body.compose (extendPredicate M K))

def allPredicate (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions) :
    Map (environmentSpace M P G) M.action.assertions :=
  (M.action.universal (predicateSpace M K)).compose (predicateBody M K body)

def existsPredicate (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions) :
    Map (environmentSpace M P G) M.action.assertions :=
  (M.action.existential (predicateSpace M K)).compose (predicateBody M K body)

theorem allPredicateMeaning (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (x : (environmentSpace M P G).Carrier) (r : M.resources.pcm.Resource) :
    ((allPredicate M K body).toFun x).predicate.toFun r <->
      forall v, (body.toFun (cons v x.1,x.2)).predicate.toFun r := Iff.rfl

theorem existsPredicateMeaning (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (x : (environmentSpace M P G).Carrier) (r : M.resources.pcm.Resource) :
    ((existsPredicate M K body).toFun x).predicate.toFun r <->
      exists v, (body.toFun (cons v x.1,x.2)).predicate.toFun r := Iff.rfl

/-- Binding commutes with replacement of the preceding environment when
    replacement is lifted through the predicate slot. -/
theorem allPredicateSubstitution (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) :
    allPredicate M K (body.compose (liftPredicate M K f)) = (allPredicate M K body).compose f := by
  apply Map.ext
  funext x
  apply ResourceAction.Assertion.ext M.action
  rfl

theorem existsPredicateSubstitution (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) :
    existsPredicate M K (body.compose (liftPredicate M K f)) = (existsPredicate M K body).compose f := by
  apply Map.ext
  funext x
  apply ResourceAction.Assertion.ext M.action
  rfl

theorem allPredicateEliminate (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G))
    (v : Map (environmentSpace M Q H) (predicateSpace M K))
    (x : (environmentSpace M Q H).Carrier) (r : M.resources.pcm.Resource)
    (h : (((allPredicate M K body).compose f).toFun x).predicate.toFun r) :
    ((body.compose (assignPredicate M K f v)).toFun x).predicate.toFun r := h (v.toFun x)

theorem existsPredicateIntroduce (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G))
    (v : Map (environmentSpace M Q H) (predicateSpace M K))
    (x : (environmentSpace M Q H).Carrier) (r : M.resources.pcm.Resource)
    (h : ((body.compose (assignPredicate M K f v)).toFun x).predicate.toFun r) :
    (((existsPredicate M K body).compose f).toFun x).predicate.toFun r := .intro (v.toFun x) h

/-- Semantic entailment at a shared declaration history. The same resource
    is used on both sides; this relation does not grant weakening or copying. -/
def Entails (M : Scoped.SupportedModel S N) (h : History S N P G)
    (a b : Map (environmentSpace M P G) M.action.assertions) : Prop :=
  forall rho env, Legal M h rho env -> forall r,
    (a.toFun (rho,env)).predicate.toFun r -> (b.toFun (rho,env)).predicate.toFun r

theorem entailsSubstitution (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    {a b : Map (environmentSpace M P G) M.action.assertions}
    {f : Map (environmentSpace M Q H) (environmentSpace M P G)}
    (preserves : Preserves M h k f) (entails : Entails M h a b) :
    Entails M k (a.compose f) (b.compose f) :=
  fun rho env legal r premise => entails _ _ (preserves rho env legal) r premise

/-- Universal binding is right adjoint to forgetting the newest predicate
    declaration. Its eigenpredicate ranges over all supported values, with
    precisely the legality inherited from the preceding shared history. -/
theorem entailsAllIff (M : Scoped.SupportedModel S N) (h : History S N P G) (K : List (Ty S.arity))
    (a : Map (environmentSpace M P G) M.action.assertions)
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions) :
    Entails M h a (allPredicate M K body) <->
      Entails M (.predicate K h) (a.compose (dropPredicate M K)) body := by
  constructor
  . intro entails rho env legal r premise
    have result := entails (fun i => rho (.there i)) env legal r premise (rho .here)
    change (body.toFun (cons (rho .here) (fun i => rho (.there i)),env)).predicate.toFun r at result
    rw [consTail] at result
    exact result
  . intro entails rho env legal r premise v
    exact entails (cons v rho) env legal r premise

/-- Existential binding is the corresponding left adjoint. Its body and
    client share the same linear resource and declaration history. -/
theorem existsEntailsIff (M : Scoped.SupportedModel S N) (h : History S N P G) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (a : Map (environmentSpace M P G) M.action.assertions) :
    Entails M h (existsPredicate M K body) a <->
      Entails M (.predicate K h) body (a.compose (dropPredicate M K)) := by
  constructor
  . intro entails rho env legal r premise
    apply entails (fun i => rho (.there i)) env legal r
    refine .intro (rho .here) ?_
    change (body.toFun (cons (rho .here) (fun i => rho (.there i)),env)).predicate.toFun r
    rw [consTail]
    exact premise
  . intro entails rho env legal r premise
    change exists v : (predicateSpace M K).Carrier, (body.toFun (cons v rho,env)).predicate.toFun r at premise
    let .intro v hv := premise
    exact entails (cons v rho) env legal r hv

end Lucifer.HigherOrder.Nominal.PredicateWorld
