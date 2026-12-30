import Verifier.ControlInduction
import Verifier.ResourceInduction
import Verifier.SessionEvidence

/-! One R derivation for all session indices and endpoints. The control
result binds the final point. Two independent uses of the same cursor
theorem will check memory and descriptors in disjoint parts of one model.
Symbol 5 records the observation invariant for this same node. -/
namespace Gnosis.Verifier.Stream.Copy.SessionEntry
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (dataTy Code)
open Flow.Uniform (v0 v1 v2 v3 v4 weaken openRaised)
open ResourcePlan (boundary travel)
open Subst

variable {A : Type} {d : ControlPlan.Program A} (P : ControlPlan.Plans d)

def premises : Formula [] :=
  .conj (ControlPlan.localLaws P) (.conj ResourcePlan.localLaws (Protocol.laws Protocol.invariant))

def cursors : Formula [dataTy] :=
  .all dataTy (.all dataTy (.all dataTy (.all dataTy
    (.imp (.conj (boundary v4 v3 v2) (boundary v4 v1 v0))
      (.conj (travel v3 v2) (travel v1 v0))))))

def conclusion (d : ControlPlan.Program A) : Formula [] :=
  .all dataTy (.imp (Protocol.query .session v0)
    (.conj (ControlPlan.effect d .session v0) (.conj cursors (.rel 5 v0))))

private theorem both {H : Context [dataTy]}
    (rule : Derives .free H (.all dataTy (.all dataTy
      (.imp (Protocol.query .session v2) (.imp (boundary v2 v1 v0) (travel v1 v0))))))
    (session : Derives .free H (Protocol.query .session v0)) :
    Derives .free H cursors := by
  have left := ((openRaised (openRaised rule)).sub (wk dataTy)).sub (wk dataTy)
  have right := openRaised (openRaised ((rule.sub (wk dataTy)).sub (wk dataTy)))
  have ready := (((session.sub (wk dataTy)).sub (wk dataTy)).sub (wk dataTy)).sub (wk dataTy)
  iterate 4 apply Derives.allI
  apply Derives.introImp
  exact .pair _ _
    (.applyImp _ _ (.applyImp _ _ (Flow.Uniform.weaken left) (Flow.Uniform.weaken ready)) (.first _ _ (.hyp _ (.head _))))
    (.applyImp _ _ (.applyImp _ _ (Flow.Uniform.weaken right) (Flow.Uniform.weaken ready)) (.second _ _ (.hyp _ (.head _))))

theorem proof : Derives .free [] (.imp (premises P) (conclusion d)) := by
  apply Derives.introImp
  have h : Derives .free [premises P] (premises P) := .hyp _ (.head _)
  have control := openRaised (Derives.applyImp _ _ (Flow.Uniform.weaken (ControlPlan.inductionProof P .session))
    (.first _ _ h))
  have resource := openRaised (Derives.applyImp _ _ (Flow.Uniform.weaken ResourcePlan.entryProof)
    (.first _ _ (.second _ _ h)))
  have account := openRaised (Derives.applyImp _ _
    (Flow.Uniform.weaken (Protocol.inductionProof Protocol.invariant .session)) (.second _ _ (.second _ _ h)))
  apply Derives.allI
  apply Derives.introImp
  have session : Derives .free (Protocol.query .session v0 :: raise dataTy [premises P])
      (Protocol.query .session v0) := .hyp _ (.head _)
  have inv := Derives.applyImp _ _ (Flow.Uniform.weaken control) session
  exact .pair _ _ (.second _ _ (.second _ _ (.second _ _ (.second _ _ inv))))
    (.pair _ _ (both (Flow.Uniform.weaken resource) session) (.applyImp _ _ (Flow.Uniform.weaken account) session))

end Gnosis.Verifier.Stream.Copy.SessionEntry
