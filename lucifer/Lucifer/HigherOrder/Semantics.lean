import Lucifer.HigherOrder.Substitution

namespace Lucifer.HigherOrder

universe u

/-- A constructor can denote any type operation of its declared arity.
    This is a full function-space interpretation of simple arrow types. -/
structure TypeModel (arity : Nat -> Nat) where
  base : Nat -> Type u
  constructor : (c : Nat) -> (Fin (arity c) -> Type u) -> Type u

def TypeModel.interp {a} (M : TypeModel.{u} a) : Ty a -> Type u :=
  TypeExpr.fold Fin.elim0 M.base M.constructor (fun A B => A -> B)

/-- Polymorphic constants are interpreted at each explicit type instance.
    No relational parametricity principle is assumed. -/
structure Model (S : Signature) where
  types : TypeModel.{u} S.arity
  constant : (c : Nat) -> (inst : Fin (S.parameters c) -> Ty S.arity) ->
    types.interp (TypeExpr.subst inst (S.constantType c))

abbrev Environment {S} (M : Model.{u} S) (G : List (Ty S.arity)) :=
  {A : Ty S.arity} -> Var G A -> M.types.interp A

def Environment.extend {S G A} {M : Model.{u} S} (env : Environment M G)
    (x : M.types.interp A) : Environment M (A :: G)
  | _, .here => x
  | _, .there v => env v

def eval {S G A} (M : Model.{u} S) (t : Term S G A) (env : Environment M G) : M.types.interp A :=
  match t with
  | .var v => env v
  | .const c inst => M.constant c inst
  | .app f x => eval M f env (eval M x env)
  | .lam body => fun x => eval M body (env.extend x)

theorem evalRename {S G D A} (M : Model.{u} S) (t : Term S G A) (rho : Renaming G D)
    (env : Environment M D) : eval M (rename rho t) env = eval M t (fun v => env (rho v)) := by
  induction t generalizing D with
  | var v => rfl
  | const c inst => rfl
  | app f x ih jh => simp only [rename, eval, ih, jh]; rfl
  | @lam G A B body ih =>
    funext x
    simp only [rename, eval, ih]
    apply congrArg (eval M body)
    funext C v
    cases v <;> rfl

theorem evalWeaken {S G A B} (M : Model.{u} S) (t : Term S G B)
    (env : Environment M G) (x : M.types.interp A) :
    eval M (weaken A t) (env.extend x) = eval M t env := by
  simp only [weaken, evalRename, Environment.extend]

theorem evalSubst {S G D A} (M : Model.{u} S) (t : Term S G A) (sigma : Substitution S G D)
    (env : Environment M D) :
    eval M (subst sigma t) env = eval M t (fun v => eval M (sigma v) env) := by
  induction t generalizing D with
  | var v => rfl
  | const c inst => rfl
  | app f x ih jh => simp only [subst, eval, ih, jh]; rfl
  | @lam G A B body ih =>
    funext x
    simp only [subst, eval, ih]
    apply congrArg (eval M body)
    funext C v
    cases v with
    | here => rfl
    | there v => exact evalWeaken M (sigma v) env x

theorem evalInstantiate {S G A B} (M : Model.{u} S) (body : Term S (A :: G) B)
    (x : Term S G A) (env : Environment M G) :
    eval M (instantiate body x) env = eval M body (env.extend (eval M x env)) := by
  rw [instantiate, evalSubst]
  apply congrArg (eval M body)
  funext C v
  cases v <;> rfl

theorem betaSound {S G A B} (M : Model.{u} S) (body : Term S (A :: G) B)
    (x : Term S G A) (env : Environment M G) :
    eval M (.app (.lam body) x) env = eval M (instantiate body x) env :=
  (evalInstantiate M body x env).symm

/-- Weakening excludes the new variable from the function in eta conversion. -/
theorem etaSound {S G A B} (M : Model.{u} S) (f : Term S G (.arrow A B))
    (env : Environment M G) :
    eval M (.lam (.app (weaken A f) (.var .here))) env = eval M f env := by
  funext x
  change eval M (weaken A f) (env.extend x) x = eval M f env x
  exact congrFun (evalWeaken M f env x) x

end Lucifer.HigherOrder
