import Libraries.Object
import Logic.HigherOrder.Nominal.Scoped.SupportedModel
import Logic.HigherOrder.Nominal.Equational.Soundness

/-! A small semantic model for checking adequacy of the logical API theory.

Object values denote the two-constructor binary trees exported by
`Libraries.Object`.  The resource algebra has one element, so tensor is
conjunction.  This model is useful for validating the equality and positive
truth content of the API equations.  It deliberately collapses ownership
multiplicity and cannot refute duplication or discarding.

The model is independent of the executable interpreter and of every object
proof.  It is used to extract an operational transition from an SL proof. -/

namespace Gnosis.Libraries.ObjectModel

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.Nominal.Sets
open Gnosis.Libraries.Object

abbrev signature := Gnosis.Libraries.Object.signature
abbrev U := Gnosis.Libraries.Object.U

def dataSpace : Space := Space.trivial Data

def forkMap : Map (dataSpace.product dataSpace) dataSpace where
  toFun := fun pair => .fork pair.1 pair.2
  finite := .intro [] (fun _ _ => rfl)

def objectTypes : TypeModel signature.arity where
  base := fun _ => dataSpace
  constructor := fun _ _ => dataSpace

/-- The binary tree constructors are interpreted in the intended free data
    algebra.  The one-argument constant is a supported curried map. -/
def objectParameterModel : ParameterModel signature where
  toModel := {
    types := objectTypes
    constant := fun c _ =>
      match c with
      | 0 => (Data.leaf : dataSpace.Carrier)
      | 1 => (Map.curry forkMap :
          (dataSpace.arrow (dataSpace.arrow dataSpace)).Carrier)
      | n + 2 => (Data.leaf : dataSpace.Carrier) }
  parameters := []
  supported := by
    intro c inst p fixed
    cases c with
    | zero => rfl
    | succ c =>
        cases c with
        | zero => rfl
        | succ c => rfl

def objectScopedModel : ScopedModel signature [] where
  toParameterModel := objectParameterModel
  domain := fun _ allowed => nomatch allowed

/-- One-element total commutative monoid. -/
abbrev truthPCM : Logic.PartialModel where
  Resource := PUnit
  unit := PUnit.unit
  Join := fun _ _ _ => True
  unique := by
    intro x y r s left right
    rfl
  leftId := by
    intro x r
    exact Iff.intro (fun _ => rfl) (fun _ => True.intro)
  comm := by
    intro x y r join
    trivial
  reassoc := by
    intro x y z xy r left right
    exact Exists.intro PUnit.unit (And.intro trivial trivial)
  val := fun _ _ => False

def truthResource : Logic.ResourceModel := truthPCM.asResource

def truthResourceAction : ResourceAction truthResource :=
  ResourceAction.trivial truthResource

def truthAssertion : truthResourceAction.Assertion where
  predicate := {
    toFun := fun _ => True
    finite := .intro [] (fun _ _ => rfl) }
  stable := by
    intro x y r join discard value
    trivial

/-- The supported semantic model used below.  Atomic resources are irrelevant
    to the API definition; relation slots range over predicate valuations. -/
def objectBooleanModel : Scoped.SupportedModel signature [] where
  toScopedModel := objectScopedModel
  resources := truthResource
  action := truthResourceAction
  predicate := fun _ => Map.constant _ truthAssertion

abbrev objectModel : Model signature := objectBooleanModel.toModel

abbrev objectEnvironment : Environment objectModel [] := PUnit.unit

abbrev unaryEnvironment (value : Data) : Environment objectModel [U] :=
  (value, PUnit.unit)

@[simp] theorem object_resources_pcm :
    objectBooleanModel.resources.pcm = truthPCM := rfl

@[simp] theorem object_resources_discard :
    objectBooleanModel.resources.discard = truthPCM.emp := rfl

@[simp] theorem object_unit : objectBooleanModel.resources.pcm.unit = PUnit.unit := rfl

@[simp] theorem truthPCM_unit : truthPCM.unit = PUnit.unit := rfl

@[simp] theorem truthPCM_star (left right : PUnit -> Prop) (result : PUnit) :
    truthPCM.star left right result <->
      left PUnit.unit /\ right PUnit.unit := by
  constructor
  . intro h
    cases h with
    | intro x rest =>
      cases rest with
      | intro y rest =>
        cases rest with
        | intro _join rest =>
          cases rest with
          | intro hx hy =>
            cases x
            cases y
            exact And.intro hx hy
  . intro h
    exact Exists.intro PUnit.unit (Exists.intro PUnit.unit
      (And.intro True.intro (And.intro h.1 h.2)))

@[simp] theorem truthPCM_emp (result : PUnit) :
    truthPCM.emp result <-> True := by
  change result = PUnit.unit <-> True
  cases result
  simp

@[simp] theorem eval_var_eq {G : List (Ty signature.arity)}
    {A : Ty signature.arity} (index : Var G A)
    (env : Environment objectModel G) :
    eval objectModel (.var index) env = lookup objectModel index env := rfl

@[simp] theorem eval_fork_eq {G : List (Ty signature.arity)}
    (left right : Term signature G U) (env : Environment objectModel G) :
    eval objectModel (fork left right) env =
      Data.fork (eval objectModel left env) (eval objectModel right env) := rfl

@[simp] theorem eval_leaf_eq {G : List (Ty signature.arity)}
    (env : Environment objectModel G) :
    eval objectModel (leaf (G := G)) env = Data.leaf := rfl

@[simp] theorem eval_app_eq {G : List (Ty signature.arity)}
    {A B : Ty signature.arity} (function : Term signature G (.arrow A B))
    (argument : Term signature G A) (env : Environment objectModel G) :
    eval objectModel (.app function argument) env =
      (eval objectModel function env).toFun (eval objectModel argument env) := rfl

@[simp] theorem eval_const_eq {G : List (Ty signature.arity)} (symbol : Nat)
    (instanceTypes : Fin (signature.parameters symbol) -> Ty signature.arity)
    (env : Environment objectModel G) :
    eval objectModel (.const symbol instanceTypes) env =
      objectParameterModel.constant symbol instanceTypes := rfl

@[simp] theorem lookup_here_eq {G : List (Ty signature.arity)}
    {A : Ty signature.arity} (env : Environment objectModel (A :: G)) :
    lookup objectModel (.here : Var (A :: G) A) env = env.1 := rfl

@[simp] theorem lookup_there_eq {G : List (Ty signature.arity)}
    {A B : Ty signature.arity} (index : Var G B)
    (env : Environment objectModel (A :: G)) :
    lookup objectModel (.there index : Var (A :: G) B) env =
      lookup objectModel index env.2 := rfl

@[simp] theorem lookup_unary_here (value : Data) :
    lookup objectModel (.here : Var [U] U) (unaryEnvironment value) = value := rfl

@[simp] theorem curry_apply_eq {X Y Z : Space} (function : Map (X.product Y) Z)
    (value : X.Carrier) :
    (Map.curry function).toFun value = Map.fixArgument function value := rfl

@[simp] theorem fixed_argument_apply_eq {X Y Z : Space}
    (function : Map (X.product Y) Z) (fixed : X.Carrier) (value : Y.Carrier) :
    (Map.fixArgument function fixed).toFun value = function.toFun (fixed, value) := rfl

@[simp] theorem forkMap_apply_eq (left right : Data) :
    forkMap.toFun (left, right) = Data.fork left right := rfl

@[simp] theorem quote_eval {G : List (Ty signature.arity)} (value : Data)
    (env : Environment objectModel G) :
    eval objectModel (quote (G := G) value) env = value := by
  induction value with
  | leaf => rfl
  | fork left right left_ih right_ih =>
      change forkMap.toFun (eval objectModel (quote (G := G) left) env,
        eval objectModel (quote (G := G) right) env) = Data.fork left right
      rw [left_ih, right_ih, forkMap_apply_eq]

theorem equality_sound {left right : Term signature [] U}
    (proof : Logic.HigherOrder.Nominal.Equational.Entails
      (hist := (Logic.HigherOrder.Nominal.Scoped.History.empty
        (S := signature) (N := [])))
      (E := []) (.equal left right)) :
    eval objectModel left objectEnvironment = eval objectModel right objectEnvironment := by
  have sound := Logic.HigherOrder.Nominal.Equational.Entails.sound
    (M := objectScopedModel) (hist := .empty) (E := []) (f := .equal left right)
    proof objectEnvironment trivial (by
      intro fact member
      cases member)
  exact sound

theorem quote_equal_iff (left right : Data) :
    eval objectModel (quote (G := []) left) objectEnvironment =
      eval objectModel (quote (G := []) right) objectEnvironment <-> left = right := by
  rw [quote_eval, quote_eval]
  exact Iff.rfl

end Gnosis.Libraries.ObjectModel
