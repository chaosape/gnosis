import Logic.Reasoning.BinderTrial.Generic

/-! The precise support condition for commuting abstraction of a name
with ordinary substitution on every raw term. The counterexample shows
why a map across an older declaration cannot simply be lifted. -/

namespace Logic.Reasoning.BinderTrial

variable {V W : List Ty} {a : Ty} {n : Nat}

theorem Tm.support_rename (rho : Ren V W) (t : Tm V a) :
    (t.rename rho).support = t.support := by
  induction t generalizing W with
  | var | atom => rfl
  | app _ _ ih jh => simp only [rename, support, ih, jh]
  | lam _ ih => exact ih _

private theorem avoids (f : Action V W) (t : Tm V a)
    (vars : forall s i, Not (List.Mem n (f.vars s i).support))
    (names : forall m, Not (List.Mem n (f.names m).support)) :
    Not (List.Mem n (f.act t).support) := by
  induction t generalizing W with
  | var => exact vars _ _
  | atom => exact names _
  | app _ _ ih jh =>
      intro h
      exact (List.mem_append.mp h).elim (ih f vars names) (jh f vars names)
  | lam _ ih =>
      apply ih (f.lift _)
      next =>
        intro s i
        cases i with
        | head => intro h; cases h
        | tail => simp only [Action.lift, Tm.support_rename]; apply vars
      next => intro m; simp only [Action.lift, Tm.support_rename]; apply names

theorem Action.close_fresh (n : Nat) (t : Tm V a) :
    Not (List.Mem n ((Action.close n).act t).support) := by
  apply avoids
  next => intro _ _ h; cases h
  next =>
    intro m
    by_cases eq : m = n
    next => subst m; simp [Action.close, Tm.support]; intro h; cases h
    next =>
      simp only [Action.close, ite_eq_right eq, Tm.support]
      intro h
      cases h with
      | head => exact eq rfl
      | tail _ impossible => cases impossible

theorem Action.close_iff (n : Nat) (t : Tm V a) :
    (Action.close n).act t = t.rename (Ren.weaken Ty.name) <->
      Not (List.Mem n t.support) := by
  constructor
  next =>
    intro eq
    have h := close_fresh n t
    rw [eq, Tm.support_rename] at h
    exact h
  next =>
    intro h
    have ok := close_open (n := n) (t.rename (Ren.weaken Ty.name))
      (by rw [Tm.support_rename]; exact h)
    rw [plug_weaken] at ok
    exact ok

namespace Assignment

def support {V : List Ty} (f : Assignment V W) : List Nat :=
  match V with
  | [] => []
  | s :: rest =>
      (f s (.head s)).support ++
        support (V := rest) (fun a i => f a (.tail s i))

theorem avoids_iff (f : Assignment V W) (n : Nat) :
    Not (List.Mem n (support f)) <->
      forall s i, Not (List.Mem n (f s i).support) := by
  induction V with
  | nil =>
      constructor
      next => intro _ _ i; cases i
      next => intro _ h; cases h
  | cons a rest ih =>
      rw [support]
      constructor
      next =>
        intro h s i
        cases i with
        | head => exact fun k => h (List.mem_append_left _ k)
        | tail _ j =>
            exact (ih (fun s i => f s (.tail a i))).mp
              (fun k => h (List.mem_append_right _ k)) _ j
      next =>
        intro h k
        have tail := (ih (fun s i => f s (.tail a i))).mpr
          (fun s i => h s (.tail a i))
        exact (List.mem_append.mp k).elim (h a (.head a)) tail

def Commutes (f : Assignment V W) (n : Nat) :=
  forall a (t : Tm V a), (Action.close n).act ((Action.ordinary f).act t) =
    (Action.lift Ty.name (Action.ordinary f)).act ((Action.close n).act t)

theorem commutes_iff (f : Assignment V W) (n : Nat) :
    Commutes f n <-> Not (List.Mem n (support f)) := by
  rw [avoids_iff]
  constructor
  next => exact fun h s i => (Action.close_iff n _).mp (h s (.var i))
  next =>
    intro h a t
    rw [Action.act_comp, Action.act_comp]
    apply congrArg (fun g : Action V (.name :: W) => g.act t)
    apply Action.ext
    next => exact fun s i => (Action.close_iff n _).mpr (h s i)
    next =>
      intro m
      by_cases eq : m = n
      next => subst m; simp only [Action.comp, Action.ordinary, Action.close, Action.act]; rfl
      next =>
        simp only [Action.comp, Action.ordinary, Action.close, Action.act, ite_eq_right eq]
        rfl

theorem generic_commutes (f : Assignment V W) : Generic (Commutes f) :=
  Exists.intro (support f) (fun n => (commutes_iff f n).mpr)

theorem captures (n : Nat) :
    Not (Commutes (Action.plug (V := []) (.atom n)).vars n) := by
  intro h
  exact (commutes_iff _ _).mp h (.head _)

end Assignment
end Logic.Reasoning.BinderTrial
