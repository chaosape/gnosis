import Verifier.InstructionBlock
import Verifier.SessionLogic

/-! Control for a drain. R iterates a fixed loop-free instruction
block, starting at any point satisfying the indexed precondition.
Only a single pass through the block appears in the local premises. -/
namespace Gnosis.Verifier.Stream.Copy.WriteInduction
open Gnosis.Libraries Gnosis.Libraries.Control
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (dataTy Code encode)
open Horn.Algebra (pair)
open Subst
open Flow.Uniform (v0 v1 v2 v3 v4 pack expand expanded liftData)
open Flow.Uniform (weaken openRaised)

structure BodyCode (A : Type) where
  label : A -> Object.Data
  body : Script A

variable {A : Type} (d : BodyCode A) {V W : List Ty}

def pre (a x : Code V) : Formula V := .rel 16 (pair a x)
def post (a y : Code V) : Formula V := .rel 17 (pair a y)
def pass (x y : Code V) := expand 11 d.label d.body x y
def path (x y : Code V) :=
  Flow.Uniform.run 11 (encode (ApiEmbedding.bits ((Script.loop d.body).code d.label))) x y

def result (a x : Code V) : Formula V :=
  .ex dataTy (.conj (post (liftData a) v0) (path d (liftData x) v0))

def effect (a : Code V) : Formula V :=
  .all dataTy (.imp (pre (liftData a) v0) (result d (liftData a) v0))

def motive := effect d (v0 (V := []))

-- The first case preserves the point, the second executes one failing
-- write and the third executes one successful write before the child.
def casesAt : Formula [dataTy] :=
  .conj (.imp (.rel 0 v0) (.all dataTy (.imp (pre v1 v0) (post v1 v0))))
  (.conj (.imp (.rel 1 v0) (.all dataTy (.imp (pre v1 v0)
    (.ex dataTy (.conj (pass d v1 v0) (post v2 v0))))))
  (.conj (.all dataTy (.imp (.rel 2 (pair v1 v0))
    (.all dataTy (.imp (pre v2 v0) (.ex dataTy
      (.conj (pass d v1 v0) (.conj (pre v2 v0)
        (.all dataTy (.imp (post v3 v0) (post v4 v0))))))))))
  (.conj (.all dataTy (.imp (.rel 3 (pair v1 v0)) (.all dataTy (.imp (pre v2 v0) .bot))))
    (.all dataTy (.all dataTy (.imp (.rel 4 (pack v2 v1 v0))
      (.all dataTy (.imp (pre v3 v0) .bot))))))))

def laws : Formula [] := .all dataTy (casesAt d)

private theorem sub_path (x y : Code V) (f : Subst V W) :
    (path d x y).sub f = path d (image f x) (image f y) := by
  change Flow.Uniform.run 11 (image f (encode (ApiEmbedding.bits
    ((Script.loop d.body).code d.label)))) (image f x) (image f y) = _
  rw [Horn.image_encode]
  rfl

private theorem liftImage (x : Code V) (f : Subst V W) :
    image (lift dataTy f) (liftData x) = liftData (image f x) := by
  simp only [liftData, image_wk, image_lift]

private theorem sub_result (a x : Code V) (f : Subst V W) :
    (result d a x).sub f = result d (image f a) (image f x) := by
  change Formula.ex dataTy (.conj (post (image (lift dataTy f) (liftData a)) v0)
    ((path d (liftData x) v0).sub (lift dataTy f))) = _
  rw [sub_path, liftImage, liftImage]
  rfl

theorem sub_effect (a : Code V) (f : Subst V W) :
    (effect d a).sub f = effect d (image f a) := by
  change Formula.all dataTy (.imp (pre (image (lift dataTy f) (liftData a)) v0)
    ((result d (liftData a) v0).sub (lift dataTy f))) = _
  rw [sub_result, liftImage]
  rfl

variable {H : Context V} {a x y z : Code V}

private theorem wrap (ok : Derives .free H (post a y)) (h : Derives .free H (path d x y)) :
    Derives .free H (result d a x) := by
  refine .exI _ _ y ?_
  change Derives _ H (.conj (post (image (inst y) (liftData a)) y)
    ((path d (liftData x) v0).sub (inst y)))
  have eq (t : Code V) : image (inst y) (liftData t) = t := by
    rw [liftData, image_comp]; exact image_id _
  rw [sub_path, eq, eq]
  exact .pair _ _ ok h

private theorem prepend (h : Derives .free H (pass d x y)) (k : Derives .free H (path d y z)) :
    Derives .free H (path d x z) :=
  Flow.Uniform.more (expanded h) k

private theorem raisedPass {B : Formula (dataTy :: V)} (h : Derives .free H (pass d x y)) :
    Derives .free (B :: raise dataTy H) (pass d (liftData x) (liftData y)) := by
  have w := h.sub (wk dataTy)
  unfold pass at w
  rw [Flow.Uniform.expand_sub] at w
  exact weaken w

private theorem base {H : Context [dataTy]}
    (rule : Derives .free H (.all dataTy (.imp (pre v1 v0) (post v1 v0)))) :
    Derives .free H (effect d v0) := by
  apply Derives.allI
  apply Derives.introImp
  exact wrap d (y := v0) (.applyImp _ _ (weaken (openRaised rule)) (.hyp _ (.head _)))
    (Flow.Uniform.stop (s := encode (ApiEmbedding.bits (d.body.code d.label))))

private theorem stopped {H : Context [dataTy]}
    (rule : Derives .free H (.all dataTy (.imp (pre v1 v0)
      (.ex dataTy (.conj (pass d v1 v0) (post v2 v0)))))) :
    Derives .free H (effect d v0) := by
  apply Derives.allI
  apply Derives.introImp
  apply Derives.exE _ _ _ (.applyImp _ _ (weaken (openRaised rule)) (.hyp _ (.head _)))
  unfold Formula.up
  rw [sub_result]
  exact wrap d (y := v0) (.second _ _ (.hyp _ (.head _)))
    (prepend d (y := v0) (.first _ _ (.hyp _ (.head _)))
      (Flow.Uniform.stop (s := encode (ApiEmbedding.bits (d.body.code d.label)))))

private theorem emitted {H : Context [dataTy,dataTy]}
    (rule : Derives .free H (.all dataTy (.imp (pre v2 v0) (.ex dataTy
      (.conj (pass d v1 v0) (.conj (pre v2 v0)
        (.all dataTy (.imp (post v3 v0) (post v4 v0)))))))))
    (child : Derives .free H (effect d v0)) : Derives .free H (effect d v1) := by
  apply Derives.allI
  apply Derives.introImp
  have first : Derives .free (pre v2 v0 :: raise dataTy H) (.ex dataTy
      (.conj (pass d v1 v0) (.conj (pre v2 v0)
        (.all dataTy (.imp (post v3 v0) (post v4 v0)))))) :=
    .applyImp _ _ (weaken (openRaised rule)) (.hyp _ (.head _))
  apply Derives.exE _ _ _ first
  unfold Formula.up
  rw [sub_result]
  let K := Formula.conj (pass d v1 v0) (.conj (pre v2 v0)
    (.all dataTy (.imp (post v3 v0) (post v4 v0)))) :: raise dataTy (pre v2 v0 :: raise dataTy H)
  have hit : Derives .free K (.conj (pass d v1 v0) (.conj (pre v2 v0)
      (.all dataTy (.imp (post v3 v0) (post v4 v0))))) := .hyp _ (.head _)
  have ch := child.sub (wk dataTy)
  rw [sub_effect] at ch
  have tail : Derives .free K (result d v2 v0) :=
    .applyImp _ _ (weaken (weaken (openRaised ch))) (.first _ _ (.second _ _ hit))
  apply Derives.exE _ _ _ tail
  unfold Formula.up
  rw [sub_result]
  exact wrap d (y := v0)
    (.applyImp _ _ (weaken (openRaised (.second _ _ (.second _ _ hit))))
      (.first _ _ (.hyp _ (.head _))))
    (prepend d (y := v1) (raisedPass d (.first _ _ hit)) (.second _ _ (.hyp _ (.head _))))

theorem closure : Derives .free [laws d] (Protocol.laws (motive d)) := by
  apply Derives.allI
  have rules : Derives .free (raise dataTy [laws d]) (casesAt d) := openRaised (.hyp _ (.head _))
  simp only [Protocol.conditions, instanceAt, motive, sub_effect]
  refine .pair _ _ ?_ (.pair _ _ ?_ (.pair _ _ ?_ (.pair _ _ ?_ ?_)))
  . exact .introImp _ _ (base d (.applyImp _ _ (weaken (.first _ _ rules)) (.hyp _ (.head _))))
  . exact .introImp _ _ (stopped d
      (.applyImp _ _ (weaken (.first _ _ (.second _ _ rules))) (.hyp _ (.head _))))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    unfold Formula.up
    rw [sub_effect]
    have step := openRaised (Derives.first _ _ (.second _ _ (.second _ _ rules)))
    exact emitted d (.applyImp _ _ (weaken (weaken step)) (.first _ _ (.hyp _ (.head _))))
      (.second _ _ (.hyp _ (.head _)))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    unfold Formula.up
    rw [sub_effect]
    have step := openRaised (Derives.first _ _ (.second _ _ (.second _ _ (.second _ _ rules))))
    apply Derives.allI
    apply Derives.introImp
    refine .absurd _ (.applyImp _ _ (weaken (openRaised (.applyImp _ _ (weaken (weaken step))
      (.first _ _ (.hyp _ (.head _)))))) (.hyp _ (.head _)))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    unfold Formula.up
    rw [sub_effect, sub_effect]
    have step := openRaised (openRaised
      (Derives.second _ _ (.second _ _ (.second _ _ (.second _ _ rules)))))
    apply Derives.allI
    apply Derives.introImp
    exact .absurd _ (.applyImp _ _ (weaken (openRaised (.applyImp _ _ (weaken (weaken (weaken step)))
      (.first _ _ (.hyp _ (.head _)))))) (.hyp _ (.head _)))

theorem inductionProof :
    Derives .free [] (.imp (laws d) (Protocol.conclusion (motive d) .drain)) :=
  .introImp _ _ (.applyImp _ _
    (Inclusion.transport (Protocol.inductionProof (motive d) .drain) (fun m => nomatch m))
    (closure d))

end Gnosis.Verifier.Stream.Copy.WriteInduction
