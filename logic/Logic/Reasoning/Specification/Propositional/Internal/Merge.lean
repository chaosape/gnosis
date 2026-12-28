import Logic.Reasoning.Specification.Propositional.Internal.Statement

/-! The invariant is an R formula with one free variable, the reusable
zone. All other arguments are universally bound inside the invariant. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Higher Higher.Subst Statement
variable {V : List Ty} {H : Higher.Context V}

def mergeBody : Statement 7 :=
  let d : Pattern 7 := .var 6
  let m : Pattern 7 := .var 5
  let n : Pattern 7 := .var 4
  let h : Pattern 7 := .var 3
  let c : Pattern 7 := .var 2
  let x : Pattern 7 := .var 1
  let k : Pattern 7 := .var 0
  .imp (.atom extended (budget m n h c))
    (.imp (.atom extended (equiv h (cat d (cat d x))))
      (.imp (.atom extended (equiv (cat d x) k))
        (.atom extended (budget m (cost d n) k c))))

def mergeStatement : Statement 1 :=
  .all (.all (.all (.all (.all (.all mergeBody)))))

def env1 (d : Code V) := extend d (Fin.elim0 : Fin 0 -> Code V)
def invariant := mergeStatement.run (env1 (v0 (V := [])))

theorem invariant_at (d : Code V) :
    instanceAt invariant d = mergeStatement.run (env1 d) := by
  unfold instanceAt invariant
  rw [Statement.sub_run]
  apply congrArg mergeStatement.run
  funext i
  refine Fin.cases ?_ ?_ i
  next => rfl
  intro j; exact Fin.elim0 j

def OpenHolds (H : Higher.Context V) (x : Code V) :=
  Higher.Derives .free H (query extended x)

theorem specializeMerge (d : Code V) (p : Higher.Derives .free H (instanceAt invariant d)) :
    Merge (OpenHolds H) d := by
  rw [invariant_at] at p
  unfold mergeStatement at p
  intro m n h c x k head input output
  have r := useAll k (useAll x (useAll c (useAll h (useAll n (useAll m p)))))
  exact Higher.Derives.applyImp _ _ (.applyImp _ _ (.applyImp _ _ r head) input) output

theorem nilInvariant : Higher.Derives .free H (instanceAt invariant tip) := by
  rw [invariant_at]
  refine .allI _ _ (.allI _ _ (.allI _ _ (.allI _ _ (.allI _ _ (.allI _ _ ?_)))))
  refine .introImp _ _ (.introImp _ _ (.introImp _ _ ?_))
  exact (operations _).empty _ _ _ _ _ _ (.hyp _ (.tail _ (.tail _ (.head _))))
    (.hyp _ (.tail _ (.head _))) (.hyp _ (.head _))

theorem shiftInvariant {d : Code V} (p : Higher.Derives .free H (instanceAt invariant d)) :
    Higher.Derives .free (raise dataTy H) (instanceAt invariant (up d)) := by
  have k := p.sub (wk dataTy)
  rw [instSub] at k
  exact k

theorem consAt (a d m n h c x k : Code V)
    (ih : Higher.Derives .free H (instanceAt invariant d)) :
    Higher.Derives .free H (mergeBody.run
      (extend k (extend x (extend c (extend h (extend n (extend m
        (env1 (pushF (box a) d))))))))) := by
  refine .introImp _ _ (.introImp _ _ (.introImp _ _ ?_))
  exact (operations _).more a d
    (specializeMerge _ (Inclusion.transport ih (by
      intro _ h; exact .tail _ (.tail _ (.tail _ h)))))
    m n h c x k
    (.hyp _ (.tail _ (.tail _ (.head _)))) (.hyp _ (.tail _ (.head _))) (.hyp _ (.head _))

theorem upCons (a d : Code V) : up (pushF (box a) d) = pushF (box (up a)) (up d) := rfl

theorem raiseSix (a d : Code V) :
    raiseArgs (raiseArgs (raiseArgs (raiseArgs (raiseArgs (raiseArgs
      (env1 (pushF (box a) d))))))) =
    extend v0 (extend (up v0) (extend (up (up v0)) (extend (up (up (up v0)))
      (extend (up (up (up (up v0)))) (extend (up (up (up (up (up v0)))))
        (env1 (pushF (box (up (up (up (up (up (up a))))))) (up (up (up (up (up (up d))))))))))))) := by
  have eq : (up (up (up (up (up (up (pushF (box a) d))))))) = pushF (box (up (up (up (up (up (up a))))))) (up (up (up (up (up (up d)))))) := by
    simp only [upCons]
  rw [<- eq]
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

theorem consInvariant (a d : Code V) (p : Higher.Derives .free H (instanceAt invariant d)) :
    Higher.Derives .free H (instanceAt invariant (pushF (box a) d)) := by
  rw [invariant_at]
  refine .allI _ _ (.allI _ _ (.allI _ _ (.allI _ _ (.allI _ _ (.allI _ _ ?_)))))
  change Higher.Derives .free _ (mergeBody.run (raiseArgs (raiseArgs (raiseArgs
    (raiseArgs (raiseArgs (raiseArgs (env1 (pushF (box a) d)))))))))
  rw [raiseSix]
  exact consAt _ _ _ _ _ _ _ _ (shiftInvariant (shiftInvariant (shiftInvariant
    (shiftInvariant (shiftInvariant (shiftInvariant p))))))

theorem mergeIn (d : Code V) (p : Higher.Derives .free H (query boxedLists d)) :
    Merge (OpenHolds H) d :=
  specializeMerge d (listInduction invariant nilInvariant consInvariant d p)

def mergeClaim : Higher.Formula [] :=
  .all dataTy (.imp (query boxedLists v0) invariant)

theorem mergeProof : Higher.Derives .free [] mergeClaim := by
  refine .allI _ _ (.introImp _ _ ?_)
  have h : instanceAt invariant (v0 (V := [])) = invariant := invariant_at _
  rw [<- h]
  exact listInduction invariant nilInvariant consInvariant v0 (.hyp _ (.head _))

end Logic.Reasoning.Specification.Propositional.Internal
