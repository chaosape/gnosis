import Lucifer.HigherOrder.Nominal.NameModel
import Lucifer.Nominal.Sets.Freshness

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets
universe u

/-- A common finite parameter set makes fresh-history substitution sound
    for every signature term, not just for one selected expression. Constants
    can depend on these parameters; nominal declarations remain separate. -/
structure ParameterModel (S : Signature) extends Model.{u} S where
  parameters : List Lucifer.Nominal.Name
  supported : forall c inst,
    (types.interp (TypeExpr.subst inst (S.constantType c))).action.Supports parameters (constant c inst)

theorem lookupEquivariant {S G A} (M : Model.{u} S) (v : Var G A)
    (p : Permutation) (env : Environment M G) :
    lookup M v ((M.envSpace G).action.act p env) = (M.types.interp A).action.act p (lookup M v env) := by
  induction v with
  | here => rfl
  | there v ih => exact ih env.2

theorem evalEquivariant {S G A} (M : ParameterModel.{u} S) (t : Term S G A)
    (p : Permutation) (fixed : p.Fixes M.parameters) (env : Environment M.toModel G) :
    eval M.toModel t ((M.toModel.envSpace G).action.act p env) =
      (M.types.interp A).action.act p (eval M.toModel t env) := by
  induction t with
  | var v => exact lookupEquivariant M.toModel v p env
  | const c inst => exact (M.supported c inst p fixed).symm
  | @app G A B f x ih jh =>
    change (eval M.toModel f ((M.toModel.envSpace G).action.act p env)).toFun
      (eval M.toModel x ((M.toModel.envSpace G).action.act p env)) = _
    rw [ih, jh]
    change (M.types.interp B).action.act p
      ((eval M.toModel f env).toFun ((M.types.interp A).action.act p.inverse
        ((M.types.interp A).action.act p (eval M.toModel x env)))) = _
    rw [(M.types.interp A).action.cancelLeft]
    rfl
  | @lam G A B body ih =>
    apply Map.ext
    funext x
    change eval M.toModel body (x,(M.toModel.envSpace G).action.act p env) =
      (M.types.interp B).action.act p
        (eval M.toModel body ((M.types.interp A).action.act p.inverse x,env))
    have h := ih ((M.types.interp A).action.act p.inverse x,env)
    simpa only [Model.envSpace, Space.product, (M.types.interp A).action.cancelRight] using h

theorem denotationSupported {S G A} (M : ParameterModel.{u} S) (t : Term S G A) :
    ((M.toModel.envSpace G).arrow (M.types.interp A)).action.Supports M.parameters (denote M.toModel t) := by
  intro p hp
  apply Map.ext
  exact functionSupport.mpr (evalEquivariant M t) p hp

/-- Names fresh for the environment and the fixed signature parameters
    stay fresh after evaluation, including abstraction and application. -/
theorem evalFresh {S G A} (M : ParameterModel.{u} S) (t : Term S G A)
    (env : Environment M.toModel G) (a : Lucifer.Nominal.Name)
    (outside : Lucifer.Nominal.Outside a M.parameters)
    (fresh : Fresh (M.toModel.envSpace G) a env) : Fresh (M.types.interp A) a (eval M.toModel t env) :=
  freshApplication (.intro M.parameters (.intro (denotationSupported M t) outside)) fresh

theorem nameValueSupported {S} (n : Lucifer.Nominal.Name) (A : Ty S.arity) :
    ((nameTypes S).interp A).action.Supports [n] (nameValue n A) := by
  induction A with
  | param i => nomatch i
  | base s | con s args ih => exact fun _ fixed => fixed n (.head _)
  | arrow A B ih jh =>
    intro p hp
    apply Map.ext
    funext x
    exact jh p hp

def nameParameters (S : Signature) (n : Lucifer.Nominal.Name) : ParameterModel S where
  toModel := nameTerms S n
  parameters := [n]
  supported := fun c inst => nameValueSupported n (TypeExpr.subst inst (S.constantType c))

end Lucifer.HigherOrder.Nominal
