import Verifier.WriteInduction

/-! Embed the drain proof between two finite instruction blocks.
A single label assignment covers the enclosing script and the child.
The same quantified witness closes the write and starts the suffix. -/
namespace Gnosis.Verifier.Stream.Copy.WriteInduction
open Gnosis.Libraries Gnosis.Libraries.Control
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (Code dataTy encode read)
open Subst
open Flow.Uniform (v0 v1 v2 v3 v4 expand expanded weaken openRaised)

variable {A : Type} (d : BodyCode A) (before after : Script A)

def grouped := Script.seq before (.seq (.loop d.body) after)

def surrounds : Formula [dataTy,dataTy,dataTy,dataTy] :=
  .conj (expand 11 d.label before v2 v0) (.conj (pre v3 v0)
    (.all dataTy (.imp (post v4 v0) (expand 11 d.label after v0 v2))))

-- Quantified arguments are the drain index, the start and end of
-- the enclosing block and the state just before the inner loop.
def composition : Formula [] :=
  .imp (laws d) (.all dataTy (.imp (Protocol.query .drain v0)
    (.all dataTy (.all dataTy (.all dataTy (.imp (surrounds d before after)
      (Flow.Uniform.run 11 (encode (ApiEmbedding.bits ((grouped d before after).code d.label)))
        v2 v1)))))))

theorem composeProof : Derives .free [] (composition d before after) := by
  apply Derives.introImp
  have allNodes : Derives .free [laws d] (Protocol.conclusion (motive d) .drain) :=
    .applyImp _ _ (weaken (inductionProof d)) (.hyp _ (.head _))
  apply Derives.allI
  apply Derives.introImp
  let K := Protocol.query .drain v0 :: raise dataTy [laws d]
  have first : Derives .free K (effect d v0) :=
    .applyImp _ _ (weaken (openRaised allNodes)) (.hyp _ (.head _))
  have raised := (first.sub (wk dataTy)).sub (wk dataTy)
  rw [sub_effect, sub_effect] at raised
  iterate 3 apply Derives.allI
  apply Derives.introImp
  let H := surrounds d before after :: raise dataTy (raise dataTy (raise dataTy K))
  have sides : Derives .free H (surrounds d before after) := .hyp _ (.head _)
  have child : Derives .free H (result d v3 v0) :=
    .applyImp _ _ (weaken (openRaised raised)) (.first _ _ (.second _ _ sides))
  apply Derives.exE _ _ _ child
  change Derives _ _ (Flow.Uniform.run 11
    (image (wk dataTy) (encode (ApiEmbedding.bits ((grouped d before after).code d.label)))) v3 v2)
  rw [Horn.image_encode]
  have front := (Derives.first _ _ sides).sub (wk dataTy)
  rw [Flow.Uniform.expand_sub] at front
  refine Flow.Uniform.seq (y := v1) (s := encode (ApiEmbedding.bits (before.code d.label)))
    (t := encode (ApiEmbedding.bits ((Script.seq (.loop d.body) after).code d.label)))
    (expanded (weaken front)) ?_
  refine Flow.Uniform.seq (y := v0)
    (s := encode (ApiEmbedding.bits ((Script.loop d.body).code d.label)))
    (t := encode (ApiEmbedding.bits (after.code d.label)))
    (.second _ _ (.hyp _ (.head _))) ?_
  exact expanded (.applyImp _ _ (weaken (openRaised (.second _ _ (.second _ _ sides))))
    (.first _ _ (.hyp _ (.head _))))

open ApiEmbedding (bits)
open Flow.Uniform (Straight Row)

theorem composeAt {X : Type} {step : A -> X -> X -> Prop} {state : X -> Object.Data}
    {g : LocalEvidence.Facts} (localOk : Forces (LocalEvidence.model g) () empty (laws d))
    (rows : forall t, g 11 t <-> Row step d.label state t) (inj : Function.Injective state)
    (sep : Execution.Separates d.label (grouped d before after))
    (front : Straight before) (back : Straight after) (t : Code [])
    (session : Forces (LocalEvidence.model g) () (push t empty) (Protocol.query .drain v0))
    {x y u z : X} (first : Flow.Run step before x y)
    (ready : g 16 (.pair (read t) (bits (state y))))
    (finishAt : forall r, g 17 (.pair (read t) r) -> r = bits (state u))
    (last : Flow.Run step after u z) :
    Flow.Run step (grouped d before after) x z := by
  let term (a : X) : Code [] := encode (bits (state a))
  let f := push (term y) (push (term z) (push (term x) (push t empty)))
  have proof := (composeProof d before after).soundness (LocalEvidence.model g) () empty
    (by intro _ m; cases m)
  have path := proof () trivial localOk () trivial t () trivial session () trivial (term x)
    () trivial (term z) () trivial (term y)
  have glue : Forces (LocalEvidence.model g) () f (surrounds d before after) := by
    refine .intro ?_ (.intro ?_ ?_)
    . exact Flow.Uniform.expandAt (fun i => (rows i).mpr) front first
        (Horn.read_encode _) (Horn.read_encode _)
    . change g 16 (.pair (read t) (read (encode (bits (state y)) : Code [])))
      rwa [Horn.read_encode]
    . intro _ _ v _ _ final
      exact Flow.Uniform.expandAt (fun i => (rows i).mpr) back last
        (finishAt (read v) final) (Horn.read_encode _)
  refine Flow.Uniform.reflectAt inj sep (fun i => (rows i).mp) (e := f)
    (a := encode (bits ((grouped d before after).code d.label))) (b := v2) (c := v1)
    (path () trivial glue) ?_ (Horn.read_encode _) (Horn.read_encode _)
  rw [Horn.image_encode, Horn.read_encode]

/-- EOF and read errors share a point across an empty inner loop.
The suffix must still justify the false guard at precisely that point. -/
def skip : Formula [] :=
  .all dataTy (.all dataTy (.all dataTy
    (.imp (.conj (expand 11 d.label before v2 v1) (expand 11 d.label after v1 v0))
      (Flow.Uniform.run 11 (encode (bits ((grouped d before after).code d.label))) v2 v0))))

theorem skipProof : Derives .free [] (skip d before after) := by
  iterate 3 apply Derives.allI
  apply Derives.introImp
  refine Flow.Uniform.seq (y := v1) (s := encode (bits (before.code d.label)))
    (t := encode (bits ((Script.seq (.loop d.body) after).code d.label)))
    (expanded (.first _ _ (.hyp _ (.head _)))) ?_
  exact Flow.Uniform.seq (y := v1) (t := encode (bits (after.code d.label)))
    (Flow.Uniform.stop (s := encode (bits (d.body.code d.label))))
    (expanded (.second _ _ (.hyp _ (.head _))))

theorem skipAt {X : Type} {step : A -> X -> X -> Prop} {state : X -> Object.Data}
    (inj : Function.Injective state) (sep : Execution.Separates d.label (grouped d before after))
    (front : Straight before) (back : Straight after)
    {x y z : X} (first : Flow.Run step before x y) (last : Flow.Run step after y z) :
    Flow.Run step (grouped d before after) x z := by
  let g : LocalEvidence.Facts := fun n t => n = 11 /\ Row step d.label state t
  let term (a : X) : Code [] := encode (bits (state a))
  let f := push (term z) (push (term y) (push (term x) empty))
  have proof := (skipProof d before after).soundness (LocalEvidence.model g) () empty
    (by intro _ m; cases m)
  have path := proof () trivial (term x) () trivial (term y) () trivial (term z)
  have glue : Forces (LocalEvidence.model g) () f
      (.conj (expand 11 d.label before v2 v1) (expand 11 d.label after v1 v0)) :=
    .intro (Flow.Uniform.expandAt (fun _ h => .intro rfl h) front first
      (Horn.read_encode _) (Horn.read_encode _))
      (Flow.Uniform.expandAt (fun _ h => .intro rfl h) back last
        (Horn.read_encode _) (Horn.read_encode _))
  refine Flow.Uniform.reflectAt (f := g) (n := 11) inj sep (fun _ h => h.2) (e := f)
    (a := encode (bits ((grouped d before after).code d.label))) (b := v2) (c := v0)
    (path () trivial glue) ?_ (Horn.read_encode _) (Horn.read_encode _)
  rw [Horn.image_encode, Horn.read_encode]

end Gnosis.Verifier.Stream.Copy.WriteInduction
