import Lucifer.HigherOrder.Term

namespace Lucifer.HigherOrder

abbrev Substitution (S : Signature) (G D : List (Ty S.arity)) :=
  {A : Ty S.arity} -> Var G A -> Term S D A

namespace Substitution

def lift {S G D} (A : Ty S.arity) (sigma : Substitution S G D) :
    Substitution S (A :: G) (A :: D)
  | _, .here => .var .here
  | _, .there v => weaken A (sigma v)

def single {S G A} (t : Term S G A) : Substitution S (A :: G) G
  | _, .here => t
  | _, .there v => .var v

end Substitution

def subst {S G D} (sigma : Substitution S G D) : {A : Ty S.arity} -> Term S G A -> Term S D A
  | _, .var v => sigma v
  | _, .const c types => .const c types
  | _, .app f x => .app (subst sigma f) (subst sigma x)
  | _, .lam body => .lam (subst (sigma.lift _) body)

theorem renameWeaken {S G D A B} (t : Term S G B) (rho : Renaming G D) :
    rename (rho.lift A) (weaken A t) = weaken A (rename rho t) := by
  simp only [weaken, renameComposition, Renaming.lift]

theorem renameSubst {S G D E A} (t : Term S G A)
    (sigma : Substitution S G D) (rho : Renaming D E) :
    rename rho (subst sigma t) = subst (fun v => rename rho (sigma v)) t := by
  induction t generalizing D E with
  | var v => rfl
  | const c types => rfl
  | app f x ih jh => simp only [subst, rename, ih, jh]
  | @lam G A B body ih =>
    simp only [subst, rename, ih]
    congr 1
    apply congrArg (fun s : Substitution S (A :: G) (A :: E) => subst s body)
    funext C v
    cases v with
    | here => rfl
    | there v => exact renameWeaken (sigma v) rho

theorem substRename {S G D E A} (t : Term S G A)
    (rho : Renaming G D) (sigma : Substitution S D E) :
    subst sigma (rename rho t) = subst (fun v => sigma (rho v)) t := by
  induction t generalizing D E with
  | var v => rfl
  | const c types => rfl
  | app f x ih jh => simp only [subst, rename, ih, jh]
  | @lam G A B body ih =>
    simp only [subst, rename, ih]
    congr 1
    apply congrArg (fun s : Substitution S (A :: G) (A :: E) => subst s body)
    funext C v
    cases v <;> rfl

theorem substWeaken {S G D A B} (t : Term S G B) (sigma : Substitution S G D) :
    subst (sigma.lift A) (weaken A t) = weaken A (subst sigma t) := by
  simp only [weaken, substRename, renameSubst, Substitution.lift]

theorem substIdentity {S G A} (t : Term S G A) : subst Term.var t = t := by
  induction t with
  | var v => rfl
  | const c types => rfl
  | app f x ih jh => simp only [subst, ih, jh]
  | @lam G A B body ih =>
    have lifted : (fun {C} (v : Var (A :: G) C) => Substitution.lift A (S := S) Term.var v) =
        (fun {C} (v : Var (A :: G) C) => Term.var (S := S) v) := by
      funext C v
      cases v <;> rfl
    simp only [subst, lifted, ih]

theorem substComposition {S G D E A} (t : Term S G A)
    (sigma : Substitution S G D) (tau : Substitution S D E) :
    subst tau (subst sigma t) = subst (fun v => subst tau (sigma v)) t := by
  induction t generalizing D E with
  | var v => rfl
  | const c types => rfl
  | app f x ih jh => simp only [subst, ih, jh]
  | @lam G A B body ih =>
    simp only [subst, ih]
    congr 1
    apply congrArg (fun s : Substitution S (A :: G) (A :: E) => subst s body)
    funext C v
    cases v with
    | here => rfl
    | there v => exact substWeaken (sigma v) tau

def instantiate {S G A B} (body : Term S (A :: G) B) (argument : Term S G A) : Term S G B :=
  subst (Substitution.single argument) body

theorem instantiateWeaken {S G A B} (t : Term S G B) (x : Term S G A) :
    instantiate (weaken A t) x = t := by
  simp only [instantiate, weaken, substRename, Substitution.single, substIdentity]

/-- Substitution crosses a beta redex by lifting under its binder. -/
theorem substInstantiate {S G D A B} (body : Term S (A :: G) B) (x : Term S G A)
    (sigma : Substitution S G D) :
    subst sigma (instantiate body x) = instantiate (subst (sigma.lift A) body) (subst sigma x) := by
  simp only [instantiate, substComposition]
  apply congrArg (fun s : Substitution S (A :: G) D => subst s body)
  funext C v
  cases v with
  | here => rfl
  | there v => exact (instantiateWeaken (sigma v) (subst sigma x)).symm

end Lucifer.HigherOrder
