import Lucifer.HigherOrder.Substitution

namespace Lucifer.HigherOrder

/-- Object-language beta/eta conversion, separate from Lean equality and
    from resource-sensitive formula equality in the nominal calculus. -/
inductive Convert {S : Signature} : {G : List (Ty S.arity)} -> {A : Ty S.arity} ->
    Term S G A -> Term S G A -> Prop where
  | refl {G A} (t : Term S G A) : Convert t t
  | symm {G A} {t u : Term S G A} : Convert t u -> Convert u t
  | trans {G A} {t u v : Term S G A} : Convert t u -> Convert u v -> Convert t v
  | app {G A B} {f g : Term S G (.arrow A B)} {x y : Term S G A} :
      Convert f g -> Convert x y -> Convert (.app f x) (.app g y)
  | lam {G A B} {t u : Term S (A :: G) B} : Convert t u -> Convert (.lam t) (.lam u)
  | beta {G A B} (body : Term S (A :: G) B) (x : Term S G A) :
      Convert (.app (.lam body) x) (instantiate body x)
  | eta {G A B} (f : Term S G (.arrow A B)) :
      Convert (.lam (.app (weaken A f) (.var .here))) f

theorem Convert.substitution {S G D A} {t u : Term S G A} (p : Convert t u)
    (sigma : Substitution S G D) : Convert (subst sigma t) (subst sigma u) := by
  induction p generalizing D with
  | refl t => exact .refl _
  | symm _ ih => exact .symm (ih sigma)
  | trans _ _ ih jh => exact .trans (ih sigma) (jh sigma)
  | app _ _ ih jh => exact .app (ih sigma) (jh sigma)
  | lam _ ih => exact .lam (ih (sigma.lift _))
  | beta body x =>
    simp only [subst, substInstantiate]
    exact .beta _ _
  | eta f =>
    simp only [subst, substWeaken, Substitution.lift]
    exact .eta _

theorem renameAsSubst {S G D A} (t : Term S G A) (rho : Renaming G D) :
    rename rho t = subst (fun v => Term.var (rho v)) t := by
  have h := substRename t rho (S := S) Term.var
  simpa only [substIdentity] using h

theorem Convert.renaming {S G D A} {t u : Term S G A} (p : Convert t u)
    (rho : Renaming G D) : Convert (rename rho t) (rename rho u) := by
  simp only [renameAsSubst]
  exact p.substitution (fun v => .var (rho v))

theorem renameInstantiate {S G D A B} (body : Term S (A :: G) B) (x : Term S G A)
    (rho : Renaming G D) :
    rename rho (instantiate body x) = instantiate (rename (rho.lift A) body) (rename rho x) := by
  simp only [renameAsSubst, substInstantiate]
  congr 1
  apply congrArg (fun s : Substitution S (A :: G) (A :: D) => subst s body)
  funext C v
  cases v <;> rfl

/-- Pointwise convertible substitution images remain convertible under any
    term, including a binder. This is useful for later formula conversion. -/
theorem substCongruence {S G D A} (t : Term S G A) (sigma tau : Substitution S G D)
    (h : forall {B} (v : Var G B), Convert (sigma v) (tau v)) :
    Convert (subst sigma t) (subst tau t) := by
  induction t generalizing D with
  | var v => exact h v
  | const c inst => exact .refl _
  | app f x ih jh => exact .app (ih sigma tau h) (jh sigma tau h)
  | lam body ih =>
    apply Convert.lam
    apply ih
    intro B v
    cases v with
    | here => exact .refl _
    | there v => exact (h v).renaming Var.there

end Lucifer.HigherOrder
