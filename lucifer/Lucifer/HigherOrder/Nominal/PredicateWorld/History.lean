import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Space

namespace Lucifer.HigherOrder.Nominal.PredicateWorld
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Slot Valuation valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Term variables, predicate variables and fresh names share one declaration
    order. No formula-local nominal scope is introduced. -/
inductive History (S : Signature) (N : List (Ty S.arity)) :
    List (List (Ty S.arity)) -> List (Ty S.arity) -> Type where
  | empty : History S N [] []
  | ordinary {P G} (s : Ty S.arity) : History S N P G -> History S N P (s :: G)
  | fresh {P G} (s : Ty S.arity) (allowed : List.Mem s N) : History S N P G -> History S N P (s :: G)
  | predicate {P G} (K : List (Ty S.arity)) : History S N P G -> History S N (K :: P) G

namespace History

def terms {P G} : History S N P G -> Scoped.History S N G
  | .empty => .empty
  | .ordinary s h => .ordinary s h.terms
  | .fresh s allowed h => .fresh s allowed h.terms
  | .predicate _ h => h.terms

end History

abbrev environmentSpace (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) : Space :=
  (valuationSpace M P).product (M.toModel.envSpace G)

def cons {A : Type} {K : A} {P : List A} {X : A -> Type} (head : X K)
    (tail : {J : A} -> Slot P J -> X J) : {J : A} -> Slot (K :: P) J -> X J :=
  fun i => match i with | .here => head | .there j => tail j

def predicateTail (M : Scoped.SupportedModel S N) {K P} : Map (valuationSpace M (K :: P)) (valuationSpace M P) :=
  Slot.tuple (predicateSpace M) (fun i => Slot.project (predicateSpace M) (.there i))

def predicateCons (M : Scoped.SupportedModel S N) {K P} :
    Map ((predicateSpace M K).product (valuationSpace M P)) (valuationSpace M (K :: P)) where
  toFun := fun x => cons x.1 x.2
  finite := .intro [] (functionSupport.mpr (by
    intro p _ x
    funext J i
    cases i <;> rfl))

theorem consTail {M : Scoped.SupportedModel S N} {K P} (rho : Valuation M (K :: P)) :
    @Eq (Valuation M (K :: P)) (cons (rho .here) (fun i => rho (.there i))) rho := by
  funext J i
  cases i <;> rfl

theorem emptyFresh (M : Scoped.SupportedModel S N) (a : Lucifer.Nominal.Name) (rho : Valuation M []) :
    Fresh (valuationSpace M []) a rho :=
  .intro [] (.intro (fun _ _ => by funext K i; nomatch i) (fun h => nomatch h))

/-- Freshness of a whole predicate valuation entails freshness of each
    predicate value, including its latent nominal support. -/
theorem predicateFresh (M : Scoped.SupportedModel S N) {P K} {a : Lucifer.Nominal.Name}
    {rho : Valuation M P} (h : Fresh (valuationSpace M P) a rho) (i : Slot P K) :
    Fresh (predicateSpace M K) a (rho i) := by
  let .intro E (.intro support outside) := h
  exact .intro E (.intro (fun p hp => congrArg (fun v : Valuation M P => v i) (support p hp)) outside)

theorem tailFresh (M : Scoped.SupportedModel S N) {P K} {a : Lucifer.Nominal.Name}
    {rho : Valuation M (K :: P)} (h : Fresh (valuationSpace M (K :: P)) a rho) :
    Fresh (valuationSpace M P) a (fun i => rho (.there i)) := by
  let .intro E (.intro support outside) := h
  exact .intro E (.intro (fun p hp => congrArg (fun v : Valuation M (K :: P) => fun {J} (i : Slot P J) => v (.there i)) (support p hp)) outside)

theorem consFresh (M : Scoped.SupportedModel S N) {P K} {a : Lucifer.Nominal.Name}
    {v : (predicateSpace M K).Carrier} {rho : Valuation M P} :
    Fresh (valuationSpace M (K :: P)) a (cons v rho) <->
      Fresh (predicateSpace M K) a v /\ Fresh (valuationSpace M P) a rho := by
  constructor
  . intro h
    exact .intro (predicateFresh M h .here) (tailFresh M h)
  . intro h
    let .intro E (.intro he ea) := h.1
    let .intro F (.intro hf fa) := h.2
    refine .intro (E ++ F) (.intro ?_ (Lucifer.Nominal.outsideAppend.mpr (.intro ea fa)))
    intro p hp
    have both := Permutation.fixesAppend.mp hp
    funext J i
    cases i with
    | here => exact he p both.1
    | there i => exact congrArg (fun v : Valuation M P => v i) (hf p both.2)

/-- Fresh names avoid all values preceding them, including predicate values.
    A later predicate declaration places no new restriction on older names. -/
def Legal (M : Scoped.SupportedModel S N) : {P : List (List (Ty S.arity))} -> {G : List (Ty S.arity)} -> History S N P G ->
    Valuation M P -> Environment M.toModel G -> Prop
  | _, _, .empty, _, _ => True
  | _, _, .ordinary _ h, rho, env => Legal M h rho env.2
  | _, _, .predicate _ h, rho, env => Legal M h (fun i => rho (.there i)) env
  | _, _, .fresh s allowed h, rho, env => Legal M h rho env.2 /\ exists a,
      env.1 = (M.domain s allowed).atom a /\ Lucifer.Nominal.Outside a M.parameters /\
      Fresh (environmentSpace M _ _) a (rho,env.2)

theorem legalTerms (M : Scoped.SupportedModel S N) {P G} (h : History S N P G)
    (rho : Valuation M P) (env : Environment M.toModel G) (legal : Legal M h rho env) :
    Scoped.History.Legal M.toScopedModel h.terms env := by
  induction h with
  | empty => trivial
  | ordinary s h ih => exact ih rho env.2 legal
  | predicate K h ih => exact ih (fun i => rho (.there i)) env legal
  | fresh s allowed h ih =>
    let .intro prev (.intro a (.intro eq (.intro outside fresh))) := legal
    exact .intro (ih rho env.2 prev) (.intro a (.intro eq (.intro outside (freshProduct.mp fresh).2)))

theorem cofiniteLegal (M : Scoped.SupportedModel S N) {P G s} {h : History S N P G}
    (allowed : List.Mem s N) {rho : Valuation M P} {env : Environment M.toModel G} (legal : Legal M h rho env) :
    Lucifer.Nominal.Cofinite (fun a => Legal M (.fresh s allowed h) rho ((M.domain s allowed).atom a,env)) := by
  let .intro E support := freshCofinite (environmentSpace M P G) (rho,env)
  refine .intro (M.parameters ++ E) (fun a outside => ?_)
  have both := Lucifer.Nominal.outsideAppend.mp outside
  exact .intro legal (.intro a (.intro rfl (.intro both.1 (support a both.2))))

/-- Predicate introduction after a fresh declaration permits any supported
    predicate value, including one that mentions the earlier name. -/
theorem laterPredicate (M : Scoped.SupportedModel S N) {P G K} {h : History S N P G}
    {rho : Valuation M P} {env : Environment M.toModel G} (legal : Legal M h rho env)
    (v : (predicateSpace M K).Carrier) : Legal M (.predicate K h) (cons v rho) env := legal

theorem earlierPredicate (M : Scoped.SupportedModel S N) {P G K s}
    (allowed : List.Mem s N) (h : History S N P G) (v : (predicateSpace M K).Carrier)
    (rho : Valuation M P) (env : Environment M.toModel G) (a : Lucifer.Nominal.Name)
    (legal : Legal M (.fresh s allowed (.predicate K h)) (cons v rho) ((M.domain s allowed).atom a,env)) :
    Fresh (predicateSpace M K) a v := by
  let .intro _ (.intro b (.intro same (.intro _ fresh))) := legal
  have eq : a = b := (M.domain s allowed).injective same
  rw [eq]
  exact predicateFresh M (freshProduct.mp fresh).1 .here

end Lucifer.HigherOrder.Nominal.PredicateWorld
