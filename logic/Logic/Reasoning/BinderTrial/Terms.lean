import Logic.Reasoning.Renaming

/-! Isolated R18 experiment. Simply typed syntax with a single sort of
nominal constants. The sort code is for represented SL formulas. The
grammar has no type of reasoning propositions. All equalities in this
file concern raw terms modulo the choice of bound variable names. -/

namespace Logic.Reasoning.BinderTrial

/-- Free binary trees for testing the code sort. These live in the
separating interpretation only. They add no constants to the syntax. -/
inductive Bits where
  | tip
  | pair (l r : Bits)
  deriving DecidableEq, Repr

inductive Ty where
  | name
  | obj
  | code
  | arr (domain codomain : Ty)

inductive Tm : List Ty -> Ty -> Type where
  | var {V a} (x : Var V a) : Tm V a
  | atom {V} (n : Nat) : Tm V .name
  | app {V a b} (f : Tm V (.arr a b)) (x : Tm V a) : Tm V b
  | lam {V a b} (t : Tm (a :: V) b) : Tm V (.arr a b)

variable {V W U : List Ty} {a b : Ty}

namespace Tm

def rename {V W : List Ty} (rho : Ren V W) : {a : Ty} -> Tm V a -> Tm W a
  | _, .var x => .var (rho _ x)
  | _, .atom n => .atom n
  | _, .app f x => .app (rename rho f) (rename rho x)
  | _, .lam t => .lam (rename (Ren.lift _ rho) t)

theorem rename_comp (k : Ren W U) (r : Ren V W) (t : Tm V a) :
    rename k (rename r t) = rename (Ren.comp k r) t := by
  induction t generalizing W U with
  | var | atom => rfl
  | app _ _ ih jh => simp only [rename, ih, jh]
  | @lam _ s _ _ ih =>
      have lift : Ren.comp (Ren.lift s k) (Ren.lift s r) =
          Ren.lift s (Ren.comp k r) := by
        funext _ i
        cases i <;> rfl
      simp only [rename, ih, lift]

def support {V : List Ty} : {a : Ty} -> Tm V a -> List Nat
  | _, .var _ => []
  | _, .atom n => [n]
  | _, .app f x => support f ++ support x
  | _, .lam t => support t

end Tm

abbrev Assignment (V W : List Ty) := (s : Ty) -> Var V s -> Tm W s

/-- A technical action for proving both substitution and closing laws.
An ordinary substitution must fix atoms. Closing will use the more
general action to abstract one particular atom. -/
structure Action (V W : List Ty) where
  vars : Assignment V W
  names : Nat -> Tm W .name

namespace Action

def ordinary (f : Assignment V W) : Action V W := .mk f .atom

def lift (s : Ty) (f : Action V W) : Action (s :: V) (s :: W) where
  vars := fun a x => match x with
    | .head _ => .var (.head s)
    | .tail _ y => (f.vars a y).rename (Ren.weaken s)
  names := fun n => (f.names n).rename (Ren.weaken s)

def act {V W : List Ty} (f : Action V W) : {a : Ty} -> Tm V a -> Tm W a
  | _, .var x => f.vars _ x
  | _, .atom n => f.names n
  | _, .app g x => .app (act f g) (act f x)
  | _, .lam t => .lam (act (lift _ f) t)

def comp (g : Action W U) (f : Action V W) : Action V U where
  vars := fun s x => g.act (f.vars s x)
  names := fun n => g.act (f.names n)

theorem ext {f g : Action V W}
    (h : forall s i, f.vars s i = g.vars s i) (k : forall n, f.names n = g.names n) :
    f = g := by
  cases f
  cases g
  congr
  exact funext (fun s => funext (h s))
  exact funext k

private theorem act_rename (r : Ren V W) (f : Action W U) (t : Tm V a) :
    f.act (t.rename r) = act (.mk (fun s x => f.vars s (r s x)) f.names) t := by
  induction t generalizing W U with
  | var | atom => rfl
  | app _ _ ih jh => simp only [Tm.rename, act, ih, jh]
  | lam t ih =>
      simp only [Tm.rename, act, ih]
      congr 2
      apply ext
      next => intro _ i; cases i <;> rfl
      next => intro n; rfl

private theorem rename_act (r : Ren W U) (f : Action V W) (t : Tm V a) :
    (f.act t).rename r = act (.mk (fun s x => (f.vars s x).rename r)
      (fun n => (f.names n).rename r)) t := by
  induction t generalizing W U with
  | var | atom => rfl
  | app _ _ ih jh => simp only [act, Tm.rename, ih, jh]
  | lam t ih =>
      simp only [act, Tm.rename, ih]
      congr 2
      apply ext
      next =>
        intro _ i
        cases i with
        | head => rfl
        | tail => simp only [lift, Tm.rename_comp]; rfl
      next => intro n; simp only [lift, Tm.rename_comp]; rfl

theorem act_weaken (s : Ty) (f : Action V W) (t : Tm V a) :
    (lift s f).act (t.rename (Ren.weaken s)) =
      (f.act t).rename (Ren.weaken s) := by
  rw [act_rename, rename_act]
  rfl

theorem lift_comp (s : Ty) (g : Action W U) (f : Action V W) :
    comp (lift s g) (lift s f) = lift s (comp g f) := by
  apply ext
  next =>
    intro a i
    cases i with
    | head => rfl
    | tail => exact act_weaken _ _ _
  next => intro n; exact act_weaken _ _ _

theorem act_comp (g : Action W U) (f : Action V W) (t : Tm V a) :
    g.act (f.act t) = (comp g f).act t := by
  induction t generalizing W U with
  | var | atom => rfl
  | app _ _ ih jh => simp only [act, ih, jh]
  | lam _ ih => simp only [act, ih, lift_comp]

theorem fixed (t : Tm V a) (f : Action V V)
    (vars : forall s i, f.vars s i = .var i)
    (atoms : forall n, List.Mem n t.support -> f.names n = .atom n) : f.act t = t := by
  induction t with
  | var i => exact vars _ i
  | atom n => exact atoms n (List.Mem.head _)
  | app g x ih jh =>
      rw [act, ih f vars (fun n h => atoms n (List.mem_append_left _ h)),
        jh f vars (fun n h => atoms n (List.mem_append_right _ h))]
  | lam t ih =>
      rw [act]
      apply congrArg Tm.lam
      apply ih
      next =>
        intro _ i
        cases i with
        | head => rfl
        | tail => simp only [lift, vars]; rfl
      next => intro n h; simp only [lift, atoms n h]; rfl

def plug (x : Tm V a) : Action (a :: V) V :=
  ordinary (fun _ i => match i with
    | .head _ => x
    | .tail _ j => .var j)

def close (n : Nat) : Action V (.name :: V) where
  vars := fun _ i => .var (.tail .name i)
  names := fun m => if m = n then .var (.head Ty.name) else .atom m

theorem open_close (n : Nat) (t : Tm V a) :
    (plug (.atom n)).act ((close n).act t) = t := by
  rw [act_comp]
  apply fixed
  next => intro s i; rfl
  next =>
    intro m _
    by_cases h : m = n
    next => subst m; simp only [comp, close]; rfl
    next => simp only [comp, close, ite_eq_right h]; rfl

theorem close_open {n : Nat} (t : Tm (.name :: V) a)
    (fresh : Not (List.Mem n t.support)) :
    (close n).act ((plug (.atom n)).act t) = t := by
  rw [act_comp]
  apply fixed
  next =>
    intro _ i
    cases i with
    | head => simp only [comp, plug, ordinary, act, close]; rfl
    | tail => rfl
  next =>
    intro m h
    have ne : m = n -> False := fun eq => fresh (by rw [<- eq]; exact h)
    simp only [comp, plug, ordinary, act, close, ite_eq_right ne]

theorem plug_weaken (x : Tm V a) (y : Tm V b) :
    (plug x).act (y.rename (Ren.weaken a)) = y := by
  rw [act_rename]
  exact fixed _ _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem act_plug (f : Action V W) (x : Tm V a) (t : Tm (a :: V) b) :
    f.act ((plug x).act t) = (plug (f.act x)).act ((lift a f).act t) := by
  rw [act_comp, act_comp]
  apply congrArg (fun h : Action (a :: V) W => h.act t)
  apply ext
  next =>
    intro s i
    cases i with
    | head => rfl
    | tail => exact (plug_weaken _ _).symm
  next => intro n; exact (plug_weaken _ _).symm

end Action

/-- Conversion evidence. No reduction strategy or decision procedure is
assumed. The eta expansion weakens its function before introducing x. -/
inductive Conv : {V : List Ty} -> {a : Ty} -> Tm V a -> Tm V a -> Prop where
  | refl {V : List Ty} {a : Ty} (t : Tm V a) : Conv t t
  | symm {V : List Ty} {a : Ty} {t u : Tm V a} : Conv t u -> Conv u t
  | trans {V : List Ty} {a : Ty} {t u v : Tm V a} : Conv t u -> Conv u v -> Conv t v
  | app {V : List Ty} {a b : Ty} {f g : Tm V (.arr a b)} {x y : Tm V a} :
      Conv f g -> Conv x y -> Conv (.app f x) (.app g y)
  | lam {V : List Ty} {a b : Ty} {t u : Tm (a :: V) b} : Conv t u -> Conv (.lam t) (.lam u)
  | beta {V : List Ty} {a b : Ty} (t : Tm (a :: V) b) (x : Tm V a) :
      Conv (.app (.lam t) x) ((Action.plug x).act t)
  | eta {V : List Ty} {a b : Ty} (f : Tm V (.arr a b)) :
      Conv (.lam (.app (f.rename (Ren.weaken a)) (.var (.head a)))) f

theorem Conv.act (f : Action V W) {t u : Tm V a} (h : Conv t u) :
    Conv (f.act t) (f.act u) := by
  induction h generalizing W with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih f)
  | trans _ _ ih jh => exact .trans (ih f) (jh f)
  | app _ _ ih jh => exact .app (ih f) (jh f)
  | lam _ ih => exact .lam (ih (f.lift _))
  | beta t x => rw [Action.act_plug]; exact .beta _ _
  | eta t =>
      simp only [Action.act, Action.act_weaken]
      exact .eta _

theorem Conv.freshTest {n : Nat} {t u : Tm (.name :: V) a}
    (ht : Not (List.Mem n t.support)) (hu : Not (List.Mem n u.support)) :
    Conv ((Action.plug (.atom n)).act t) ((Action.plug (.atom n)).act u) <-> Conv t u := by
  constructor
  next =>
    intro h
    have back := h.act (Action.close n)
    rw [Action.close_open t ht, Action.close_open u hu] at back
    exact back
  next => exact fun h => h.act _

end Logic.Reasoning.BinderTrial
