import Lucifer.HigherOrder.Nominal.Inductive.Positive.Body
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.FixedPoint

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}

private def extendArguments (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) (s : Ty S.arity) :
    Map (((M.toModel.envSpace G).product (valuationSpace M P)).product (M.types.interp s))
      ((M.toModel.envSpace (s :: G)).product (valuationSpace M P)) :=
  ((Map.second _ _).pair ((Map.first _ _).compose (Map.first _ _))).pair ((Map.second _ _).compose (Map.first _ _))

private def extendNames (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) (s : Ty S.arity) (allowed : List.Mem s N) :
    Map (((M.toModel.envSpace G).product (valuationSpace M P)).product Space.names)
      ((M.toModel.envSpace (s :: G)).product (valuationSpace M P)) :=
  (((M.domain s allowed).asMap.compose (Map.second _ _)).pair ((Map.first _ _).compose (Map.first _ _))).pair
    ((Map.second _ _).compose (Map.first _ _))

mutual
  def Formula.meaning (M : Scoped.SupportedModel S N) {G} :
      Formula S N G -> Map (M.toModel.envSpace G) M.action.assertions
    | .atom p args => (M.predicate p).compose
        (Map.tuple (fun i => M.types.interp (p.domain i)) (fun i => denote M.toModel (args i)))
    | .equal (s := s) t u => M.test.compose
        ((equality (M.types.interp s)).compose ((denote M.toModel t).pair (denote M.toModel u)))
    | .fresh s allowed n t => M.test.compose
        ((M.domain s allowed).freshness.compose ((denote M.toModel n).pair (denote M.toModel t)))
    | .one => Map.constant _ M.action.one
    | .top => Map.constant _ M.action.top
    | .zero => Map.constant _ M.action.zero
    | .tensor A B => M.action.tensor.compose ((Formula.meaning M A).pair (Formula.meaning M B))
    | .lolli A B => M.action.lolli.compose ((Formula.meaning M A).pair (Formula.meaning M B))
    | .conj A B => M.action.conj.compose ((Formula.meaning M A).pair (Formula.meaning M B))
    | .plus A B => M.action.plus.compose ((Formula.meaning M A).pair (Formula.meaning M B))
    | .bang A => M.action.bang.compose (Formula.meaning M A)
    | .all s A => (M.action.universal (M.types.interp s)).compose
        (Map.curry ((Formula.meaning M A).compose ((Map.second _ _).pair (Map.first _ _))))
    | .ex s A => (M.action.existential (M.types.interp s)).compose
        (Map.curry ((Formula.meaning M A).compose ((Map.second _ _).pair (Map.first _ _))))
    | .nabla s allowed A => M.action.generic.compose
        (Map.curry ((Formula.meaning M A).compose
          (((M.domain s allowed).asMap.compose (Map.second _ _)).pair (Map.first _ _))))

    | .mu b i args => ((Kernel.Predicate.Family.least M
        (Slot.tuple (predicateSpace M) (fun j => Map.curry
          ((Pattern.meaning M (b j)).compose ((Map.second _ _).pair (Map.first _ _)))))) i).compose (argumentEnvironment M args)
  def Pattern.meaning (M : Scoped.SupportedModel S N) {polarity} : {P : List (List (Ty S.arity))} -> {G : List (Ty S.arity)} -> Pattern S N P polarity G ->
      Map ((M.toModel.envSpace G).product (valuationSpace M P)) M.action.assertions
    | _, _, .recur i args => (Map.application _ _).compose
        (((Slot.project (predicateSpace M) i).compose (Map.second _ _)).pair ((argumentEnvironment M args).compose (Map.first _ _)))
    | _, _, .fixed A => (Formula.meaning M A).compose (Map.first _ _)
    | _, _, .tensor A B => M.action.tensor.compose ((Pattern.meaning M A).pair (Pattern.meaning M B))
    | _, _, .conj A B => M.action.conj.compose ((Pattern.meaning M A).pair (Pattern.meaning M B))
    | _, _, .plus A B => M.action.plus.compose ((Pattern.meaning M A).pair (Pattern.meaning M B))
    | _, _, .lolli A B => M.action.lolli.compose ((Pattern.meaning M A).pair (Pattern.meaning M B))
    | _, _, .bang A => M.action.bang.compose (Pattern.meaning M A)
    | _, _, .all s A => (M.action.universal (M.types.interp s)).compose
        (Map.curry ((Pattern.meaning M A).compose (extendArguments M _ _ s)))
    | _, _, .ex s A => (M.action.existential (M.types.interp s)).compose
        (Map.curry ((Pattern.meaning M A).compose (extendArguments M _ _ s)))
    | _, _, .nabla s allowed A => M.action.generic.compose
        (Map.curry ((Pattern.meaning M A).compose (extendNames M _ _ s allowed)))


end

abbrev ResourceValuation (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) :=
  Kernel.Predicate.Valuation M P

def familyOperator (M : Scoped.SupportedModel S N) {P} (b : Family S N P) :
    Map (valuationSpace M P) (valuationSpace M P) :=
  Slot.tuple (predicateSpace M) (fun j => Map.curry
    ((Pattern.meaning M (b j)).compose ((Map.second _ _).pair (Map.first _ _))))

def familyLeast (M : Scoped.SupportedModel S N) {P} (b : Family S N P) : ResourceValuation M P :=
  Kernel.Predicate.Family.least M (familyOperator M b)

def Pattern.interp (M : Scoped.SupportedModel S N) {polarity P G} (a : Pattern S N P polarity G)
    (p : ResourceValuation M P) (env : Environment M.toModel G) : M.resources.pcm.Pred :=
  ((Pattern.meaning M a).toFun (env,p)).predicate.toFun

def interp (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} :
    Formula S N context -> Environment M.toModel context -> M.resources.pcm.Pred
  | .atom p args, env => ((M.predicate p).toFun (fun i => (eval M.toModel) (args i) env)).predicate.toFun
  | .equal t u, env => fun r => M.resources.discard r /\ (eval M.toModel) t env = (eval M.toModel) u env
  | .fresh s allowed n t, env => fun r => M.resources.discard r /\ Exists fun a =>
      (eval M.toModel) n env = (M.domain s allowed).atom a /\
        Lucifer.Nominal.Sets.Fresh (M.types.interp _) a ((eval M.toModel) t env)
  | .tensor a b, env => M.resources.pcm.star (interp M a env) (interp M b env)
  | .lolli a b, env => M.resources.pcm.wand (interp M a env) (interp M b env)
  | .conj a b, env => fun r => And (interp M a env r) (interp M b env r)
  | .plus a b, env => fun r => Or (interp M a env r) (interp M b env r)
  | .one, _ => M.resources.discard
  | .top, _ => fun _ => True
  | .zero, _ => fun _ => False
  | .bang a, env => M.resources.bang (interp M a env)
  | .all _ body, env => fun r => forall v, interp M body ((fun value env => (value,env)) v env) r
  | .ex _ body, env => fun r => exists v, interp M body ((fun value env => (value,env)) v env) r

  | .nabla s allowed body, env => fun r =>
      Lucifer.Nominal.Cofinite (fun a => interp M body ((fun value env => (value,env)) ((M.domain s allowed).atom a) env) r)

  | .mu b i args, env => ((familyLeast M b i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun

theorem agreement (M : Scoped.SupportedModel S N) {G} (a : Formula S N G) (env : Environment M.toModel G) :
    ((Formula.meaning M a).toFun env).predicate.toFun = interp M a env := by
  match a with
  | .atom p args | .equal t u | .fresh s allowed n t | .one | .top | .zero => rw [Formula.meaning]; rfl
  | .tensor a b =>
    rw [Formula.meaning]
    change M.resources.pcm.star ((Formula.meaning M a).toFun env).predicate.toFun
      ((Formula.meaning M b).toFun env).predicate.toFun = _
    rw [agreement M a env, agreement M b env]
    rfl
  | .lolli a b =>
    rw [Formula.meaning]
    change M.resources.pcm.wand ((Formula.meaning M a).toFun env).predicate.toFun
      ((Formula.meaning M b).toFun env).predicate.toFun = _
    rw [agreement M a env, agreement M b env]
    rfl
  | .conj a b =>
    rw [Formula.meaning]
    change (fun r => ((Formula.meaning M a).toFun env).predicate.toFun r /\
      ((Formula.meaning M b).toFun env).predicate.toFun r) = _
    rw [agreement M a env, agreement M b env]
    rfl
  | .plus a b =>
    rw [Formula.meaning]
    change (fun r => ((Formula.meaning M a).toFun env).predicate.toFun r \/
      ((Formula.meaning M b).toFun env).predicate.toFun r) = _
    rw [agreement M a env, agreement M b env]
    rfl
  | .bang a => rw [Formula.meaning]; exact congrArg M.resources.bang (agreement M a env)
  | .all s a =>
    rw [Formula.meaning]
    funext r
    change (forall x, ((Formula.meaning M a).toFun (x,env)).predicate.toFun r) = _
    simp only [agreement M a, interp]
  | .ex s a =>
    rw [Formula.meaning]
    funext r
    change (exists x, ((Formula.meaning M a).toFun (x,env)).predicate.toFun r) = _
    simp only [agreement M a, interp]
  | .nabla s allowed a =>
    rw [Formula.meaning]
    funext r
    change Lucifer.Nominal.Cofinite (fun n => ((Formula.meaning M a).toFun ((M.domain s allowed).atom n,env)).predicate.toFun r) = _
    simp only [agreement M a, interp]
  | .mu b i args =>
    rw [Formula.meaning]
    change ((familyLeast M b i).toFun ((argumentEnvironment M args).toFun env)).predicate.toFun = _
    rw [argumentEnvironmentAgreement]
    rfl
termination_by structural a

theorem interpStable (M : Scoped.SupportedModel S N) {G} (a : Formula S N G) (env : Environment M.toModel G) :
    M.resources.Stable (interp M a env) := by
  rw [<- agreement]
  exact ((Formula.meaning M a).toFun env).stable

end Lucifer.HigherOrder.Nominal.Inductive.Positive
