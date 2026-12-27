import Logic.HigherOrder.Conversion

namespace Logic.HigherOrder.BetaEta

/-- A partial variable map rejects variables that cannot leave their scope. -/
abbrev PartialRenaming {a} (G D : List (Ty a)) :=
  {A : Ty a} -> Var G A -> Option (Var D A)

def PartialRenaming.lift {a G D} (rho : PartialRenaming (a := a) G D)
    (A : Ty a) : PartialRenaming (A :: G) (A :: D)
  | _, .here => some .here
  | _, .there v => (rho v).map Var.there

def PartialRenaming.drop {a G A} : PartialRenaming (a := a) (A :: G) G
  | _, .here => none
  | _, .there v => some v

/-- Partial renaming traverses beneath binders and never replaces a missing
    variable by a term. In particular, dropping a used binder must fail. -/
def prune {S G D} (rho : PartialRenaming G D) :
    {A : Ty S.arity} -> Term S G A -> Option (Term S D A)
  | _, .var v => (rho v).map Term.var
  | _, .const c ts => some (.const c ts)
  | _, .app f x => do
      let g <- prune rho f
      let y <- prune rho x
      pure (.app g y)
  | _, .lam b => (prune (rho.lift _) b).map Term.lam

theorem pruneRename {S G D E A} (t : Term S G A) (rho : Renaming G D)
    (sigma : PartialRenaming D E) :
    prune sigma (rename rho t) = prune (fun v => sigma (rho v)) t := by
  induction t generalizing D E with
  | var v => rfl
  | const c ts => rfl
  | app f x ih jh => simp only [rename, prune, ih, jh]
  | @lam G A B b ih =>
    simp only [rename, prune, ih]
    congr 2
    funext C v
    cases v <;> rfl

theorem renamePrune {S G D E A} (t : Term S G A) (rho : PartialRenaming G D)
    (sigma : Renaming D E) :
    (prune rho t).map (rename sigma) = prune (fun v => (rho v).map sigma) t := by
  induction t generalizing D E with
  | var v => simp only [prune, Option.map_map]; rfl
  | const c ts => rfl
  | app f x ih jh =>
    simp only [prune]
    rw [<- ih, <- jh]
    cases prune rho f <;> cases prune rho x <;> rfl
  | @lam G A B b ih =>
    simp only [prune, Option.map_map]
    change (prune (rho.lift A) b).map
      (Term.lam.comp (rename (sigma.lift A))) = _
    rw [<- Option.map_map, ih]
    congr 2
    funext C v
    cases v with
    | here => rfl
    | there v => simp only [PartialRenaming.lift, Option.map_map]; rfl

theorem pruneIdentity {S G A} (t : Term S G A) :
    prune (fun v => some v) t = some t := by
  induction t with
  | var v => rfl
  | const c ts => rfl
  | app f x ih jh => simp only [prune, ih, jh]; rfl
  | @lam G A B b ih =>
    have eq : (fun {C} (v : Var (A :: G) C) =>
        PartialRenaming.lift (fun v => some v) A v) =
        (fun {C} (v : Var (A :: G) C) => some v) := by
      funext C v
      cases v <;> rfl
    simp only [prune, eq, ih, Option.map_some]

theorem pruneInverse {S G D A} (t : Term S G A) (rho : PartialRenaming G D)
    (sigma : Renaming D G)
    (inverse : forall {B} (v : Var G B) (w : Var D B), rho v = some w -> sigma w = v)
    {u : Term S D A} (h : prune rho t = some u) : rename sigma u = t := by
  induction t generalizing D with
  | var v =>
    cases e : rho v with
    | none => simp only [prune, e, Option.map_none] at h; cases h
    | some w =>
      simp only [prune, e, Option.map_some, Option.some.injEq] at h
      cases h
      exact congrArg Term.var (inverse v w e)
  | const c ts => cases h; rfl
  | app f x ih jh =>
    cases ef : prune rho f with
    | none => simp [prune, ef] at h
    | some g =>
      cases ex : prune rho x with
      | none => simp [prune, ef, ex] at h
      | some y =>
        simp only [prune, ef, ex, Option.bind_eq_bind, Option.bind_some,
          pure, Option.some.injEq] at h
        cases h
        simp only [rename, ih rho sigma inverse ef, jh rho sigma inverse ex]
  | @lam G A B b ih =>
    cases eb : prune (rho.lift A) b with
    | none => simp only [prune, eb, Option.map_none] at h; cases h
    | some c =>
      simp only [prune, eb, Option.map_some, Option.some.injEq] at h
      cases h
      apply congrArg Term.lam
      apply ih (rho.lift A) (sigma.lift A) _ eb
      intro C v w e
      cases v with
      | here => cases e; rfl
      | there v =>
        cases ev : rho v with
        | none => simp only [PartialRenaming.lift, ev, Option.map_none] at e; cases e
        | some z =>
          simp only [PartialRenaming.lift, ev, Option.map_some, Option.some.injEq] at e
          cases e
          exact congrArg Var.there (inverse v z ev)

theorem dropWeaken {S G A B} (t : Term S G B) :
    prune (PartialRenaming.drop (A := A)) (weaken A t) = some t := by
  rw [weaken, pruneRename]
  exact pruneIdentity t

theorem weakenDrop {S G A B} {t : Term S (A :: G) B} {u : Term S G B}
    (h : prune PartialRenaming.drop t = some u) : weaken A u = t := by
  apply pruneInverse t PartialRenaming.drop Var.there _ h
  intro C v w e
  cases v with
  | here => cases e
  | there v => cases e; rfl

theorem dropRenameLift {S G D A B} (t : Term S (A :: G) B) (rho : Renaming G D) :
    prune PartialRenaming.drop (rename (rho.lift A) t) =
      (prune PartialRenaming.drop t).map (rename rho) := by
  rw [pruneRename, renamePrune]
  congr 1
  funext C v
  cases v <;> rfl

end Logic.HigherOrder.BetaEta
