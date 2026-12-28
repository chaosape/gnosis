import Logic.Reasoning.Specification.Propositional.Internal.Merge

/-! The two closed shared tensor theorems. In the first, cost D (next
(peak i j)) charges one tensor, two steps per shared occurrence and a
final exchange. In the second, both input heights are hidden in R. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Higher Higher.Subst
variable {V : List Ty} {H : Higher.Context V}

theorem combine {m i j g l r d a b : Code V}
    (reuse : Higher.Derives .free H (query boxedLists d))
    (split : OpenHolds H (equiv g (cat l r))) (p : OpenHolds H (budget m i (cat l d) a))
    (q : OpenHolds H (budget m j (cat r d) b)) :
    OpenHolds H (budget m (cost d (next (peak i j))) (cat g d) (times a b)) :=
  (operations H).share (mergeIn d reuse) split p q

def tensorBody (m i j g l r d a b : Code V) : Higher.Formula V :=
  .imp (query boxedLists d)
    (.imp (query extended (equiv g (cat l r)))
      (.imp (query extended (budget m i (cat l d) a))
        (.imp (query extended (budget m j (cat r d) b))
          (query extended (budget m (cost d (next (peak i j))) (cat g d) (times a b))))))

theorem tensorOpen (m i j g l r d a b : Code V) :
    Higher.Derives .free H (tensorBody m i j g l r d a b) := by
  refine .introImp _ _ (.introImp _ _ (.introImp _ _ (.introImp _ _ ?_)))
  exact combine (m := m) (i := i) (j := j) (g := g) (l := l) (r := r) (d := d) (a := a) (b := b)
    (.hyp _ (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp _ (.tail _ (.tail _ (.head _))))
    (Higher.Derives.hyp _ (.tail _ (.head _))) (Higher.Derives.hyp _ (.head _))

def sharedTensorClaim : Higher.Formula [] :=
  .all dataTy (.all dataTy (.all dataTy (.all dataTy (.all dataTy (.all dataTy
    (.all dataTy (.all dataTy (.all dataTy (tensorBody
      (up (up (up (up (up (up (up (up v0)))))))) (up (up (up (up (up (up (up v0))))))) (up (up (up (up (up (up v0))))))
      (up (up (up (up (up v0))))) (up (up (up (up v0)))) (up (up (up v0))) (up (up v0)) (up v0) v0)))))))))

theorem sharedTensor : Higher.Derives .free [] sharedTensorClaim :=
  .allI _ _ (.allI _ _ (.allI _ _ (.allI _ _ (.allI _ _ (.allI _ _
    (.allI _ _ (.allI _ _ (.allI _ _ (tensorOpen _ _ _ _ _ _ _ _ _)))))))))

def loose (m g a : Code V) : Higher.Formula V :=
  .ex dataTy (query extended (budget (up m) v0 (up g) (up a)))

theorem openUp (t i : Code V) : image (inst i) (up t) = t := by
  unfold up
  rw [image_comp]
  have k : Assignment.comp (inst i) (wk dataTy) = Assignment.identity V := by funext a j; rfl
  rw [k, image_id]

theorem hide {m n g a : Code V} (h : OpenHolds H (budget m n g a)) :
    Higher.Derives .free H (loose m g a) := by
  refine .exI _ _ n ?_
  change OpenHolds H (budget (image (inst n) (up m)) n
    (image (inst n) (up g)) (image (inst n) (up a)))
  rwa [openUp, openUp, openUp]

theorem shiftLoose (m g a : Code V) :
    (loose m g a).up dataTy = loose (up m) (up g) (up a) := by
  have h (x : Code V) : image (lift dataTy (wk dataTy)) (up x) = up (up x) := by
    unfold up
    simp only [image_wk, image_lift]
  change Higher.Formula.ex dataTy (query extended (budget (image (lift dataTy (wk dataTy)) (up m))
    v0 (image (lift dataTy (wk dataTy)) (up g)) (image (lift dataTy (wk dataTy)) (up a)))) = _
  rw [h, h, h]; rfl

theorem combineLoose (m g l r d a b : Code V)
    (reuse : Higher.Derives .free H (query boxedLists d))
    (split : OpenHolds H (equiv g (cat l r)))
    (p : Higher.Derives .free H (loose m (cat l d) a))
    (q : Higher.Derives .free H (loose m (cat r d) b)) :
    Higher.Derives .free H (loose m (cat g d) (times a b)) := by
  refine .exE _ _ _ p ?_
  have q' := q.sub (wk dataTy)
  change Higher.Derives .free (raise dataTy H) ((loose m (cat r d) b).up dataTy) at q'
  rw [shiftLoose] at q'
  refine .exE _ _ _ (Inclusion.transport q' (by intro _ h; exact .tail _ h)) ?_
  rw [shiftLoose, shiftLoose]
  refine hide (n := cost (up (up d)) (next (peak (up v0) v0))) ?_
  apply combine (l := up (up l)) (r := up (up r)) (d := up (up d))
    (g := up (up g)) (a := up (up a)) (b := up (up b))
  next =>
    exact Inclusion.transport ((reuse.sub (wk dataTy)).sub (wk dataTy))
      (by intro _ h; exact .tail _ (.tail _ h))
  next =>
    unfold OpenHolds at split
    exact Inclusion.transport ((split.sub (wk dataTy)).sub (wk dataTy))
      (by intro _ h; exact .tail _ (.tail _ h))
  next => exact Higher.Derives.hyp _ (.tail _ (.head _))
  exact Higher.Derives.hyp _ (.head _)

def looseBody (m g l r d a b : Code V) : Higher.Formula V :=
  .imp (query boxedLists d)
    (.imp (query extended (equiv g (cat l r)))
      (.imp (loose m (cat l d) a) (.imp (loose m (cat r d) b)
        (loose m (cat g d) (times a b)))))

theorem looseOpen (m g l r d a b : Code V) :
    Higher.Derives .free H (looseBody m g l r d a b) := by
  refine .introImp _ _ (.introImp _ _ (.introImp _ _ (.introImp _ _ ?_)))
  exact combineLoose m g l r d a b
    (.hyp _ (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp _ (.tail _ (.tail _ (.head _))))
    (.hyp _ (.tail _ (.head _))) (.hyp _ (.head _))

def looseTensorClaim : Higher.Formula [] :=
  .all dataTy (.all dataTy (.all dataTy (.all dataTy
    (.all dataTy (.all dataTy (.all dataTy (looseBody
      (up (up (up (up (up (up v0)))))) (up (up (up (up (up v0))))) (up (up (up (up v0)))) (up (up (up v0))) (up (up v0)) (up v0) v0)))))))

theorem looseTensor : Higher.Derives .free [] looseTensorClaim :=
  .allI _ _ (.allI _ _ (.allI _ _ (.allI _ _
    (.allI _ _ (.allI _ _ (.allI _ _ (looseOpen _ _ _ _ _ _ _)))))))

end Logic.Reasoning.Specification.Propositional.Internal
