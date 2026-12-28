import Logic.Reasoning.Higher.Semantics

/-! Independent forcing for higher-order formulas and the interpretation
of closed positive bodies with a supplied invariant. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst FixedPoints

def Forces (M : Model K) {V : List Ty} (w : World M) (e : Subst V K) : Formula V -> Prop
  | .bot => False
  | .rel p t => M.test p w (value e t)
  | .eq x y => value e x = value e y
  | .fresh x t => Apart (value e x) (value e t)
  | .conj l r => Forces M w e l /\ Forces M w e r
  | .disj l r => Forces M w e l \/ Forces M w e r
  | .imp l r => forall v, M.frame.le w v -> Forces M v e l -> Forces M v e r
  | .all a d => forall v, M.frame.le w v -> forall x : Tm K a,
      Forces M v (push x e) d
  | .ex a d => exists x : Tm K a, Forces M w (push x e) d
  | .nabla d => BinderTrial.Generic fun n => Forces M w (push (.atom n) e) d
  | .fix k d i x => (Body.solution M k d).holds w (.atSlot i (value e x))

variable {M : Model K} {w v : World M}

theorem Forces.future {A : Formula V} {e : Subst V K}
    (le : M.frame.le w v) (h : Forces M w e A) : Forces M v e A := by
  induction A with
  | bot | eq | fresh => exact h
  | rel => exact M.future le h
  | conj _ _ ih jh => exact And.intro (ih h.1) (jh h.2)
  | disj _ _ ih jh => exact h.elim (fun l => Or.inl (ih l)) (fun r => Or.inr (jh r))
  | imp | all => exact fun u above => h u (M.frame.trans le above)
  | ex _ _ ih =>
    cases h; rename_i x hx
    exact Exists.intro x (ih hx)
  | nabla _ ih => exact Generic.map h (fun _ hn => ih hn)
  | fix k d i t => exact (Body.solution M k d).future le h

theorem Forces.congruent (w : World M) (A : Formula V) {e f : Subst V K} (h : Same e f) :
    Forces M w e A = Forces M w f A := by
  induction A generalizing w with
  | bot => rfl
  | rel | eq | fresh | fix => simp only [Forces, value_congr h]
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh => simp only [Forces, ih _ h, jh _ h]
  | all _ _ ih | ex _ _ ih | nabla _ ih =>
      simp only [Forces, ih _ (h.push (.refl _))]

theorem Forces.sub (w : World M) (e : Subst W K) (f : Subst V W) (A : Formula V) :
    Forces M w e (A.sub f) = Forces M w (Assignment.comp e f) A := by
  induction A generalizing W w with
  | bot => rfl
  | rel | eq | fresh | fix => simp only [Formula.sub, Forces, value, image_comp]
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh =>
      simp only [Formula.sub, Forces, ih, jh]
  | all _ _ ih | ex _ _ ih | nabla _ ih =>
      simp only [Formula.sub, Forces, ih, push_lift]

theorem Forces.up (w : World M) (e : Subst V K) (x : Tm K a) (A : Formula V) :
    Forces M w (push x e) (A.up a) = Forces M w e A :=
  Forces.sub _ _ _ _

theorem Forces.openAt (w : World M) (e : Subst V K) (x : Tm V a) (A : Formula (a :: V)) :
    Forces M w e (A.openAt x) = Forces M w (push (image e x) e) A := by
  unfold Formula.openAt
  rw [Forces.sub, comp_inst]

theorem Forces.closed (w : World M) (e : Subst V K) (A : Formula []) :
    Forces M w e (Formula.closed A) = Forces M w empty A := by
  unfold Formula.closed
  rw [Forces.sub]
  apply Forces.congruent
  intro _ i
  cases i

variable {S : List Ty}

def meaning (M : Model K) (I : Family S) (w : World M) : Input K S -> Prop
  | .atSlot i x =>
    Quotient.lift (fun t => Forces M w (push t empty) (I _ i))
      (fun _ _ h => Forces.congruent w (I _ i) (Same.push (fun _ j => nomatch j) h)) x

def invariant (M : Model K) (I : Family S) : Relation M.frame (Input K S) where
  holds := meaning M I
  future := by
    intro w v z
    cases z with
    | atSlot i x =>
      induction x using Quotient.inductionOn with
      | _ t => exact fun le h => Forces.future (A := I _ i) (e := push t empty) le h

theorem fill_meaning (w : World M) (d : Body S V) (I : Family S) (e : Subst V K) :
    Forces M w e (d.fill I) = d.holds M (invariant M I) w e := by
  induction d generalizing w with
  | call j x =>
    rw [Body.fill, Forces.sub]
    change Forces M w _ (I _ j) = Forces M w (push (image e x) empty) (I _ j)
    apply Forces.congruent
    intro _ i
    cases i with
    | head => exact .refl _
    | tail _ j => cases j
  | test | eq => rfl
  | guard _ _ _ ih | all _ _ ih | ex _ _ ih | nabla _ ih =>
      simp only [Body.fill, Forces, Body.holds, ih]
  | both _ _ ih jh | either _ _ ih jh => simp only [Body.fill, Forces, Body.holds, ih, jh]

theorem point_meaning (M : Model K) (k : Kind) (d : Block S) :
    invariant M (point k d) = Body.solution M k d := by
  have h : (invariant M (point k d)).holds = (Body.solution M k d).holds := by
    funext _ z
    cases z with
    | atSlot i x =>
      induction x using Quotient.inductionOn with
      | _ t => rfl
  cases e : invariant M (point k d)
  cases f : Body.solution M k d
  rw [e, f] at h
  congr

theorem step_meaning (M : Model K) (d : Block S) (I : Family S) :
    invariant M (equations d I) = (Body.operator M d).step (invariant M I) := by
  have h : (invariant M (equations d I)).holds = ((Body.operator M d).step (invariant M I)).holds := by
    funext w z
    cases z with
    | atSlot i x =>
      induction x using Quotient.inductionOn with
      | _ t => exact fill_meaning w (d.get i) I (push t empty)
  cases e : invariant M (equations d I)
  cases f : (Body.operator M d).step (invariant M I)
  rw [e, f] at h
  congr

end Logic.Reasoning.Higher
