import Logic.Metatheory.TransitionFrame

/-! Small transition systems to distinguish projection from step lifting.
    The counter models a finite work count, not a Language implementation. -/

namespace Logic.TransitionFrame.Countdown

def counter : System Nat Unit where
  step n _ k := n = k + 1
  safe _ := True

def zero (n : Nat) : Prop := n = 0

theorem total (n : Nat) : counter.Total zero n := by
  constructor
  . intro _ k _
    refine .intro trivial (fun terminal => ?_)
    cases k with
    | zero => rfl
    | succ k => exact False.elim (terminal () k rfl)
  . induction n with
    | zero =>
      constructor
      intro k step
      let .intro _ eq := step
      exact False.elim (Nat.noConfusion (show 0 = k + 1 from eq))
    | succ n ih =>
      constructor
      intro k step
      let .intro _ eq := step
      have same : n = k := Nat.succ.inj eq
      subst k
      exact ih

variable {F : Type}

def join (n : Nat) (f : F) (x : Prod Nat F) : Prop := x = (n,f)

/-- Extra choices leave the original behavior available. -/
def extended (extra : Prod Nat F -> Prod Nat F -> Prop) : System (Prod Nat F) Unit where
  step x _ y := (x.1 = y.1 + 1 /\ y.2 = x.2) \/ extra x y
  safe _ := True

theorem lift (extra : Prod Nat F -> Prod Nat F -> Prop) :
    Lift counter (extended extra) join := by
  intro n f x j e k step
  cases j
  exact .intro (k,f) (.intro (.inl (.intro step rfl)) rfl)

def passive (F : Type) : System (Prod Nat F) Unit := extended fun _ _ => False

theorem passiveLocal (F : Type) : Local counter (passive F) join where
  safe _ _ := trivial
  progress j := Lift.progress (join := join) (lift (F := F) (fun _ _ => False)) j
  project := by
    intro n f x j e y step
    cases j
    cases step with
    | inl h =>
      cases y with
      | mk k r =>
        have same : r = f := h.2
        subst r
        exact .intro k (.intro h.1 rfl)
    | inr bad => exact False.elim bad

theorem framed (n : Nat) (f : F) :
    (passive F).Total (Star join zero (fun g => g = f)) (n,f) := by
  apply (passiveLocal F).frameTotal (p := fun _ => True) (fun k _ => total k)
  exact .intro n (.intro f (.intro rfl (.intro trivial rfl)))

/-- All local steps still lift, but the larger system has an extra step
    which overwrites the passive resource and then terminates. -/
def overwrite (x y : Prod Nat Bool) : Prop := x = (1,true) /\ y = (0,false)

theorem liftInsufficientForPartial :
    Lift counter (extended overwrite) join /\ counter.Total zero 1 /\
    Not ((extended overwrite).Partial (Star join zero (fun b => b = true)) (1,true)) := by
  refine .intro (lift _) (.intro (total _) (fun ok => ?_))
  have move : (extended overwrite).step (1,true) () (0,false) := .inr (.intro rfl rfl)
  have done : (extended overwrite).Terminal (0,false) := by
    intro _ y h
    cases h with
    | inl st => exact Nat.noConfusion (show 0 = y.1 + 1 from st.1)
    | inr st => cases st.1
  let .intro k (.intro b h) := (ok [()] (0,false) (.cons move (.nil _))).2 done
  have same : false = b := congrArg Prod.snd (show (0,false) = (k,b) from h.1)
  cases same.trans h.2.2

/-- A second agent can take steps forever without changing the resource. -/
def spin (x y : Prod Nat Bool) : Prop := x = (1,true) /\ y = x

theorem liftInsufficientForTotal :
    Lift counter (extended spin) join /\ counter.Total zero 1 /\
    (extended spin).Partial (Star join zero (fun b => b = true)) (1,true) /\
    Not ((extended spin).Total (Star join zero (fun b => b = true)) (1,true)) := by
  refine .intro (lift _) (.intro (total _) (.intro ?_ ?_))
  . intro es y run
    have keep {x z : Prod Nat Bool} {events}
        (p : (extended spin).Run x events z) : z.2 = x.2 := by
      induction p with
      | nil => rfl
      | cons step _ ih =>
        cases step with
        | inl h => exact ih.trans h.2
        | inr h => exact ih.trans (congrArg Prod.snd h.2)
    refine .intro trivial (fun terminal => ?_)
    have done : counter.Terminal y.1 :=
      Lift.progress (join := join) (lift spin) (f := y.2) (x := y) rfl terminal
    have z := ((total y.1).1 [] y.1 (.nil _)).2 done
    exact .intro y.1 (.intro y.2 (.intro rfl (.intro z (keep run))))
  . intro ok
    exact System.noInfinite ok (fun _ => (1,true)) rfl
      (fun _ => .intro () (.inr (.intro rfl rfl)))

end Logic.TransitionFrame.Countdown
