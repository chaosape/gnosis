import Logic.Reasoning.Higher.Cut
import Logic.Reasoning.Specification.Propositional.Internal.Structural

/-! Induction on the displayed reusable zone. The only cases of this
unary R definition are nil and a boxed head followed by a recursive tail.
The invariant below is any R formula in one variable. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Higher Higher.Subst
variable {V W : List Ty} {H : Higher.Context V}

def boxedLists : Program :=
  .alt (.head tip) (.bind (.bind (.need (.var 0)
    (.head (pushF (box (.var 1)) (.var 0))))))

def v0 : Code (dataTy :: V) := .var (.head dataTy)
def up (x : Code V) : Code (dataTy :: V) := image (wk dataTy) x

theorem instSub (I : Higher.Formula [dataTy]) (t : Code V) (f : Subst V W) :
    (instanceAt I t).sub f = instanceAt I (image f t) := by
  unfold instanceAt
  rw [Higher.Formula.sub_comp]
  apply congrArg (fun g => I.sub g)
  funext a i
  cases i with
  | head => rfl
  | tail _ k => cases k

theorem atOpen (I : Higher.Formula [dataTy]) (t : Code V) :
    Higher.Formula.openAt t (instanceAt I (v0 (V := V))) = instanceAt I t := by
  exact instSub I _ (inst t)

theorem eqBack (x y : Code V) (p : Higher.Derives .free H (.eq x y)) : Higher.Derives .free H (.eq y x) := by
  have h (u : Code V) : image (inst u) (up x) = x := by
    unfold up
    rw [image_comp]
    have k : Assignment.comp (inst u) (wk dataTy) = Assignment.identity V := by funext a i; rfl
    rw [k, image_id]
  have q : Higher.Derives .free H (.eq x (image (inst x) (up x))) := by
    rw [h]; exact .same _ _
  have t : Higher.Derives .free H (.eq y (image (inst y) (up x))) :=
    .replace _ x y (.eq v0 (up x)) p q
  rwa [h] at t

theorem rewriteAt (I : Higher.Formula [dataTy]) (x y : Code V)
    (eq : Higher.Derives .free H (.eq x y)) (p : Higher.Derives .free H (instanceAt I y)) :
    Higher.Derives .free H (instanceAt I x) := by
  rw [<- atOpen I x]
  rw [<- atOpen I y] at p
  exact .replace _ y x (instanceAt I v0) (eqBack x y eq) p

theorem listInduction (I : Higher.Formula [dataTy])
    (nil : forall {W} {J : Higher.Context W}, Higher.Derives .free J (instanceAt I tip))
    (cons : forall {W} {J : Higher.Context W} (a d : Code W),
      Higher.Derives .free J (instanceAt I d) ->
      Higher.Derives .free J (instanceAt I (pushF (box a) d)))
    (t : Code V) (p : Higher.Derives .free H (query boxedLists t)) :
    Higher.Derives .free H (instanceAt I t) := by
  let fam : Invariants [dataTy] := .cons I .nil
  have closed : Higher.Derives .free (V := []) [] (entails
      (equations (block boxedLists) (family fam)) (family fam)) := by
    refine .pair _ _ (.allI _ _ (.introImp _ _ ?_)) (.introImp _ _ (.hyp _ (.head _)))
    refine .casesOnSum _ _ _ (.hyp _ (.head _)) ?_ ?_
    next =>
      change Higher.Derives .free _ I
      rw [show I = instanceAt I v0 from by
        unfold instanceAt
        have e : push (v0 (V := [])) empty = Assignment.identity [dataTy] := by
          funext s i; cases i with
          | head => rfl
          | tail _ j => cases j
        rw [e, Higher.Formula.sub_id]]
      exact rewriteAt I v0 tip (.hyp _ (.head _)) nil
    next =>
      refine .exE _ _ _ (.hyp _ (.head _)) (.exE _ _ _ (.hyp _ (.head _)) ?_)
      let a : Code [dataTy,dataTy,dataTy] := up v0
      let d : Code [dataTy,dataTy,dataTy] := v0
      let x : Code [dataTy,dataTy,dataTy] := up (up v0)
      have q := Higher.Formula.sub_comp (wk dataTy) (wk dataTy) I
      change Higher.Derives .free _ ((I.up dataTy).up dataTy)
      unfold Higher.Formula.up
      rw [q]
      have eq : Assignment.comp (wk dataTy) (wk dataTy) = push x empty := by
        funext s i; cases i with
        | head => rfl
        | tail _ j => cases j
      rw [eq]
      apply rewriteAt I x (pushF (box a) d)
      next => exact .second _ _ (.hyp _ (.head _))
      exact cons a d (.first _ _ (.hyp _ (.head _)))
  apply Higher.Derives.inductAt (block boxedLists) fam selfSlot t _ p
  exact Inclusion.transport (closed.sub empty) (by intro _ h; cases h)

end Logic.Reasoning.Specification.Propositional.Internal
