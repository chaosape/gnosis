import Lucifer.Inductive.General.Soundness
import Lucifer.Semantics.ResourceAlgebra

namespace Lucifer.Inductive.General

/-- Every existing resource model supplies a complete stable-predicate lattice.
    Here every predicate is designated, so mu is the genuine least fixed point. -/
def resourceModel (r : ResourceModel) : Model where
  toAlgebraModel := r.asAlgebra
  inf s := .mk (fun a => forall x : r.StablePred, s x -> x.val a) (by
    intro a b c j hd h x hx
    exact x.property j hd (h x hx))
  infGlb := fun _ _ => .intro (fun h y hy a ha => h a ha y hy)
    (fun h a ha y hy => h y hy a ha)
  designated _ := True

theorem resourceAdmissible (r : ResourceModel) : (resourceModel r).Admissible :=
  fun _ => True.intro

theorem resourceSoundness {m g c} (d : Derives m g c) (r : ResourceModel) :
    (resourceModel r).Valid g c := soundness d (resourceModel r) (resourceAdmissible r)

theorem embedInterpretation (r : ResourceModel) (a : Lucifer.Formula) :
    ((resourceModel r).interp (Formula.embed a)).val = r.interp a := by
  induction a with
  | atom | one | top | zero => rfl
  | tensor a b ia ib | lolli a b ia ib | conj a b ia ib | plus a b ia ib =>
    simp only [Formula.embed, Model.interp, ResourceModel.interp]
    change _ = _
    rw [<- ia, <- ib]
    rfl
  | bang a ia =>
    change r.bang ((resourceModel r).interp (Formula.embed a)).val = r.bang (r.interp a)
    rw [ia]

theorem embedContext (r : ResourceModel) (g : Lucifer.Context) :
    ((resourceModel r).context (g.map Formula.embed)).val = r.context g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change r.pcm.star ((resourceModel r).interp (Formula.embed a)).val
      ((resourceModel r).context (g.map Formula.embed)).val = r.pcm.star (r.interp a) (r.context g)
    rw [embedInterpretation, ih]

theorem embedValid (r : ResourceModel) (g : Lucifer.Context) (c : Lucifer.Formula) :
    (resourceModel r).Valid (g.map Formula.embed) (Formula.embed c) <-> r.Valid g c := by
  change (forall a, ((resourceModel r).context (g.map Formula.embed)).val a ->
    ((resourceModel r).interp (Formula.embed c)).val a) <-> r.Valid g c
  rw [embedContext, embedInterpretation]
  rfl

end Lucifer.Inductive.General
