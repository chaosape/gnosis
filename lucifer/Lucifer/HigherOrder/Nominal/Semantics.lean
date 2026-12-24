import Lucifer.HigherOrder.Substitution
import Lucifer.Nominal.Sets.Arrow

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets
universe u

structure TypeModel (arity : Nat -> Nat) where
  base : Nat -> Space.{u}
  constructor : (c : Nat) -> (Fin (arity c) -> Space.{u}) -> Space.{u}

abbrev TypeModel.interp {a} (M : TypeModel.{u} a) : Ty a -> Space.{u} :=
  TypeExpr.fold Fin.elim0 M.base M.constructor Space.arrow

/-- Constants may have nonempty finite support. Invariance of every constant
    is not imposed in order to prove abstraction well-defined. -/
structure Model (S : Signature) where
  types : TypeModel.{u} S.arity
  constant : (c : Nat) -> (inst : Fin (S.parameters c) -> Ty S.arity) ->
    (types.interp (TypeExpr.subst inst (S.constantType c))).Carrier

abbrev Model.envSpace {S} (M : Model.{u} S) : List (Ty S.arity) -> Space.{u}
  | [] => Space.trivial PUnit
  | A :: G => (M.types.interp A).product (M.envSpace G)

abbrev Environment {S} (M : Model.{u} S) (G : List (Ty S.arity)) := (M.envSpace G).Carrier

def variableMap {S} (M : Model.{u} S) : {G : List (Ty S.arity)} -> {A : Ty S.arity} ->
    Var G A -> Map (M.envSpace G) (M.types.interp A)
  | _, _, .here => Map.first _ _
  | _, _, .there v => (variableMap M v).compose (Map.second _ _)

def lookup {S G A} (M : Model.{u} S) (v : Var G A) (env : Environment M G) :
    (M.types.interp A).Carrier := (variableMap M v).toFun env

def pack {S} (M : Model.{u} S) : {G : List (Ty S.arity)} ->
    ({A : Ty S.arity} -> Var G A -> (M.types.interp A).Carrier) -> Environment M G
  | [], _ => PUnit.unit
  | _ :: _, values => (values .here, pack M (fun v => values (.there v)))

theorem lookupPack {S G A} (M : Model.{u} S) (v : Var G A)
    (values : {B : Ty S.arity} -> Var G B -> (M.types.interp B).Carrier) :
    lookup M v (pack M values) = values v := by
  induction v with
  | here => rfl
  | there v ih => exact ih (fun v => values (.there v))

theorem environmentExt {S G} (M : Model.{u} S) {env other : Environment M G}
    (same : forall {A} (v : Var G A), lookup M v env = lookup M v other) : env = other := by
  induction G with
  | nil => cases env; cases other; rfl
  | cons A G ih =>
    apply Prod.ext
    . exact same .here
    . exact ih (fun v => same (.there v))

def pullEnvironment {S G D} (M : Model.{u} S) (rho : Renaming G D) (env : Environment M D) :
    Environment M G := pack M (fun v => lookup M (rho v) env)

theorem lookupPull {S G D A} (M : Model.{u} S) (rho : Renaming G D)
    (env : Environment M D) (v : Var G A) :
    lookup M v (pullEnvironment M rho env) = lookup M (rho v) env := lookupPack M v _

theorem pullLift {S G D A} (M : Model.{u} S) (rho : Renaming G D) (env : Environment M D)
    (x : (M.types.interp A).Carrier) :
    pullEnvironment M (rho.lift A) (x,env) = (x,pullEnvironment M rho env) := by
  apply environmentExt M
  intro B v
  rw [lookupPull]
  cases v with
  | here => rfl
  | there v => exact (lookupPull M rho env v).symm

/-- Denotation is itself finitely supported. Lambda builds a supported
    function by currying the body, including the support of its constants. -/
def denote {S} (M : Model.{u} S) : {G : List (Ty S.arity)} -> {A : Ty S.arity} ->
    Term S G A -> Map (M.envSpace G) (M.types.interp A)
  | _, _, .var v => variableMap M v
  | _, _, .const c inst => Map.constant _ (M.constant c inst)
  | _, _, .app f x => (Map.application _ _).compose ((denote M f).pair (denote M x))
  | _, _, .lam body => Map.curry ((denote M body).compose ((Map.second _ _).pair (Map.first _ _)))

def eval {S G A} (M : Model.{u} S) (t : Term S G A) (env : Environment M G) :
    (M.types.interp A).Carrier := (denote M t).toFun env

theorem evalRename {S G D A} (M : Model.{u} S) (t : Term S G A) (rho : Renaming G D)
    (env : Environment M D) : eval M (rename rho t) env = eval M t (pullEnvironment M rho env) := by
  induction t generalizing D with
  | var v => exact (lookupPull M rho env v).symm
  | const c inst => rfl
  | app f x ih jh =>
    change (eval M (rename rho f) env).toFun (eval M (rename rho x) env) =
      (eval M f (pullEnvironment M rho env)).toFun (eval M x (pullEnvironment M rho env))
    rw [ih, jh]
  | @lam G A B body ih =>
    apply Map.ext
    funext x
    change eval M (rename (rho.lift A) body) (x,env) = eval M body (x,pullEnvironment M rho env)
    rw [ih, pullLift]

theorem evalWeaken {S G A B} (M : Model.{u} S) (t : Term S G B)
    (env : Environment M G) (x : (M.types.interp A).Carrier) :
    eval M (weaken A t) (x,env) = eval M t env := by
  rw [weaken, evalRename]
  have same : pullEnvironment M (Var.there (B := A)) (x,env) = env := by
    apply environmentExt M
    intro C v
    rw [lookupPull]
    rfl
  rw [same]

def substituteEnvironment {S G D} (M : Model.{u} S) (sigma : Substitution S G D) (env : Environment M D) :
    Environment M G := pack M (fun v => eval M (sigma v) env)

theorem evalSubst {S G D A} (M : Model.{u} S) (t : Term S G A) (sigma : Substitution S G D)
    (env : Environment M D) :
    eval M (subst sigma t) env = eval M t (substituteEnvironment M sigma env) := by
  induction t generalizing D with
  | var v => exact (lookupPack M v (fun v => eval M (sigma v) env)).symm
  | const c inst => rfl
  | app f x ih jh =>
    change (eval M (subst sigma f) env).toFun (eval M (subst sigma x) env) =
      (eval M f (substituteEnvironment M sigma env)).toFun (eval M x (substituteEnvironment M sigma env))
    rw [ih, jh]
  | @lam G A B body ih =>
    apply Map.ext
    funext x
    change eval M (subst (sigma.lift A) body) (x,env) = eval M body (x,substituteEnvironment M sigma env)
    rw [ih]
    apply congrArg (eval M body)
    apply environmentExt M
    intro C v
    change lookup M v (pack M _) = _
    rw [lookupPack]
    cases v with
    | here => rfl
    | there v => exact (evalWeaken M (sigma v) env x).trans (lookupPack M v (fun v => eval M (sigma v) env)).symm

theorem evalInstantiate {S G A B} (M : Model.{u} S) (body : Term S (A :: G) B)
    (x : Term S G A) (env : Environment M G) :
    eval M (instantiate body x) env = eval M body (eval M x env,env) := by
  rw [instantiate, evalSubst]
  apply congrArg (eval M body)
  apply environmentExt M
  intro C v
  change lookup M v (pack M _) = _
  rw [lookupPack]
  cases v <;> rfl

theorem betaSound {S G A B} (M : Model.{u} S) (body : Term S (A :: G) B)
    (x : Term S G A) (env : Environment M G) :
    eval M (.app (.lam body) x) env = eval M (instantiate body x) env :=
  (evalInstantiate M body x env).symm

theorem etaSound {S G A B} (M : Model.{u} S) (f : Term S G (.arrow A B))
    (env : Environment M G) : eval M (.lam (.app (weaken A f) (.var .here))) env = eval M f env := by
  apply Map.ext
  funext x
  change (eval M (weaken A f) (x,env)).toFun x = (eval M f env).toFun x
  rw [evalWeaken]

theorem valueFiniteSupport {S G A} (M : Model.{u} S) (t : Term S G A) (env : Environment M G) :
    Exists fun E : List Lucifer.Nominal.Name => (M.types.interp A).action.Supports E (eval M t env) :=
  (M.types.interp A).finite (eval M t env)

theorem evaluationSupported {S G A} (M : Model.{u} S) (t : Term S G A) :
    Exists fun E : List Lucifer.Nominal.Name => forall p, p.Fixes E -> forall env,
      eval M t ((M.envSpace G).action.act p env) = (M.types.interp A).action.act p (eval M t env) := by
  let .intro E supported := (denote M t).finite
  exact .intro E (functionSupport.mp supported)

end Lucifer.HigherOrder.Nominal
