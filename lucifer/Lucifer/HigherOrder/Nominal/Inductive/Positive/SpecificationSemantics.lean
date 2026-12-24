import Lucifer.HigherOrder.Nominal.Inductive.Positive.Specification
import Lucifer.HigherOrder.Nominal.Inductive.Positive.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Expression
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

private def extendArguments (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) (s : Ty S.arity) :
    Map (((M.toModel.envSpace G).product (valuationSpace M P)).product (M.types.interp s))
      ((M.toModel.envSpace (s :: G)).product (valuationSpace M P)) :=
  ((Map.second _ _).pair ((Map.first _ _).compose (Map.first _ _))).pair ((Map.second _ _).compose (Map.first _ _))

private def extendNames (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) (s : Ty S.arity) (allowed : List.Mem s N) :
    Map (((M.toModel.envSpace G).product (valuationSpace M P)).product Space.names)
      ((M.toModel.envSpace (s :: G)).product (valuationSpace M P)) :=
  (((M.domain s allowed).asMap.compose (Map.second _ _)).pair ((Map.first _ _).compose (Map.first _ _))).pair
    ((Map.second _ _).compose (Map.first _ _))

def meaning (M : Scoped.SupportedModel S N) {P G} (a : Expression S N P G) :
      Map ((M.toModel.envSpace G).product (valuationSpace M P)) M.action.assertions :=
  match a with
    | .recur i args => (Map.application _ _).compose
        (((Slot.project (predicateSpace M) i).compose (Map.second _ _)).pair ((argumentEnvironment M args).compose (Map.first _ _)))
    | .fixed A => (Formula.meaning M A).compose (Map.first _ _)
    | .tensor A B => M.action.tensor.compose ((meaning M A).pair (meaning M B))
    | .conj A B => M.action.conj.compose ((meaning M A).pair (meaning M B))
    | .plus A B => M.action.plus.compose ((meaning M A).pair (meaning M B))
    | .lolli A B => M.action.lolli.compose ((meaning M A).pair (meaning M B))
    | .bang A => M.action.bang.compose (meaning M A)
    | .all s A => (M.action.universal (M.types.interp s)).compose
        (Map.curry ((meaning M A).compose (extendArguments M _ _ s)))
    | .ex s A => (M.action.existential (M.types.interp s)).compose
        (Map.curry ((meaning M A).compose (extendArguments M _ _ s)))
    | .nabla s allowed A => M.action.generic.compose
        (Map.curry ((meaning M A).compose (extendNames M _ _ s allowed)))
termination_by structural a

theorem eraseMeaning (M : Scoped.SupportedModel S N) {G polarity} (a : Pattern S N P polarity G) :
    meaning M (erase a) = Pattern.meaning M a := by
  match a with
  | .recur _ _ | .fixed _ => simp only [erase, meaning, Pattern.meaning]
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [erase, meaning, Pattern.meaning, eraseMeaning M a, eraseMeaning M b]
  | .bang a => simp only [erase, meaning, Pattern.meaning, eraseMeaning M a]
  | .all _ a | .ex _ a | .nabla _ _ a =>
    simp only [erase, meaning, Pattern.meaning, eraseMeaning M a]
    rfl
termination_by structural a

theorem prepareMeaning (M : Scoped.SupportedModel S N) {G} (a : Expression S N P G) (polarity : Bool)
    (h : check a polarity = true) : Pattern.meaning M (prepare a polarity h) = meaning M a := by
  rw [<- eraseMeaning, erasePrepare]

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Expression

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Specification
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- The source operator is defined directly from unrestricted source syntax,
    independently of the compiler and object proof calculus. -/
def operator (M : Scoped.SupportedModel S N) (f : Equations S N P) :
    Map (valuationSpace M P) (valuationSpace M P) :=
  Slot.tuple (predicateSpace M) (fun j => Map.curry
    ((Expression.meaning M (f j)).compose ((Map.second _ _).pair (Map.first _ _))))

def meaning (M : Scoped.SupportedModel S N) (f : Equations S N P) : ResourceValuation M P :=
  Kernel.Predicate.Family.least M (operator M f)

theorem prepareOperator (M : Scoped.SupportedModel S N) (f : Equations S N P) (h : check f = true) :
    familyOperator M (prepare f h) = operator M f := by
  unfold familyOperator operator prepare
  simp only [Expression.prepareMeaning]

theorem operatorMonotone (M : Scoped.SupportedModel S N) (f : Equations S N P) (h : check f = true) :
    Kernel.Predicate.Family.Monotone M (operator M f) := by
  rw [<- prepareOperator M f h]
  exact familyOperatorMonotone M _

theorem prepareMeaning (M : Scoped.SupportedModel S N) (f : Equations S N P) (h : check f = true) :
    @Eq (ResourceValuation M P) (familyLeast M (prepare f h)) (meaning M f) := by
  unfold familyLeast meaning
  rw [prepareOperator]

theorem compileMeaning (M : Scoped.SupportedModel S N) (f : Equations S N P) (b : Family S N P)
    (ok : compile f = some (@b)) : @Eq (ResourceValuation M P) (familyLeast M b) (meaning M f) := by
  let .intro h eq := (compileSome f b).mp ok
  rw [<- eq]
  exact prepareMeaning M f h

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Specification
