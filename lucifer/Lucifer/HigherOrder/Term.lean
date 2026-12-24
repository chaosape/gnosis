import Lucifer.HigherOrder.Types

namespace Lucifer.HigherOrder

inductive Var {a : Nat -> Nat} : List (Ty a) -> Ty a -> Type where
  | here {G A} : Var (A :: G) A
  | there {G A B} : Var G A -> Var (B :: G) A

/-- Intrinsic typing makes ill-scoped and ill-typed applications unrepresentable.
    Term variables are ordinary variables, not linear proof assumptions. -/
inductive Term (S : Signature) : List (Ty S.arity) -> Ty S.arity -> Type where
  | var {G A} (v : Var G A) : Term S G A
  | const {G} (c : Nat) (types : Fin (S.parameters c) -> Ty S.arity) :
      Term S G (TypeExpr.subst types (S.constantType c))
  | app {G A B} (f : Term S G (.arrow A B)) (x : Term S G A) : Term S G B
  | lam {G A B} (body : Term S (A :: G) B) : Term S G (.arrow A B)

abbrev Renaming {a} (G D : List (Ty a)) := {A : Ty a} -> Var G A -> Var D A

namespace Renaming

def lift {a G D} (A : Ty a) (rho : Renaming G D) : Renaming (A :: G) (A :: D)
  | _, .here => .here
  | _, .there v => .there (rho v)

theorem liftIdentity {a G} (A : Ty a) :
    (fun {B} (v : Var (A :: G) B) => lift A (fun v => v) v) = (fun {B} (v : Var (A :: G) B) => v) := by
  funext B v
  cases v <;> rfl

theorem liftComposition {a G D E} (A : Ty a) (rho : Renaming G D) (tau : Renaming D E) :
    (fun {B} (v : Var (A :: G) B) => lift A tau (lift A rho v)) =
      (fun {B} (v : Var (A :: G) B) => lift A (fun v => tau (rho v)) v) := by
  funext B v
  cases v <;> rfl

end Renaming

def rename {S G D} (rho : Renaming G D) : {A : Ty S.arity} -> Term S G A -> Term S D A
  | _, .var v => .var (rho v)
  | _, .const c types => .const c types
  | _, .app f x => .app (rename rho f) (rename rho x)
  | _, .lam body => .lam (rename (rho.lift _) body)

theorem renameIdentity {S G A} (t : Term S G A) : rename (fun v => v) t = t := by
  induction t with
  | var v => rfl
  | const c types => rfl
  | app f x ih jh => simp only [rename, ih, jh]
  | lam body ih => simpa only [rename, Renaming.liftIdentity] using congrArg Term.lam ih

theorem renameComposition {S G D E A} (t : Term S G A) (rho : Renaming G D) (tau : Renaming D E) :
    rename tau (rename rho t) = rename (fun v => tau (rho v)) t := by
  induction t generalizing D E with
  | var v => rfl
  | const c types => rfl
  | app f x ih jh => simp only [rename, ih, jh]
  | lam body ih =>
    simp only [rename, ih, Renaming.liftComposition]

def weaken {S G B} (A : Ty S.arity) (t : Term S G B) : Term S (A :: G) B := rename Var.there t

end Lucifer.HigherOrder
