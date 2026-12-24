import Lucifer.Semantics.Algebra
import Lucifer.Semantics.Resource

/-! Every previous resource interpretation is an instance of the algebraic
    semantics. Only stable predicates have discard as their tensor unit. -/
namespace Lucifer.ResourceModel
open Formula
variable (M : ResourceModel)

abbrev StablePred := {P : M.pcm.Pred // M.Stable P}

private def tensorPred (P Q : M.StablePred) : M.StablePred :=
  .mk (M.pcm.star P.val Q.val) (M.stableStar P.property)

private def boxPred (P : M.StablePred) : M.StablePred :=
  .mk (M.bang P.val) (M.bangPersistent P.val).stable

/-- Inclusion orders stable predicates. Additives here are pointwise, so
    this particular algebra has a distributive underlying lattice. -/
def asAlgebra : AlgebraModel where
  Carrier := M.StablePred
  le P Q := forall r, P.val r -> Q.val r
  refl := fun _ _ h => h
  trans := fun h k r p => k r (h r p)
  antisymm := fun h k => Subtype.ext (funext fun r => propext (.intro (h r) (k r)))
  unit := .mk M.discard M.discardPersistent.stable
  mul := M.tensorPred
  hom P Q := .mk (M.pcm.wand P.val Q.val) (M.stableWand Q.property)
  leftId := fun P => Subtype.ext (M.discardStar P.property)
  comm := fun P Q => Subtype.ext (M.pcm.star_comm P.val Q.val)
  assoc := fun P Q R => Subtype.ext (M.pcm.star_assoc P.val Q.val R.val)
  residual := fun P Q R => M.pcm.residual P.val Q.val R.val
  meet P Q := .mk (fun r => P.val r /\ Q.val r)
    (fun j d h => .intro (P.property j d h.left) (Q.property j d h.right))
  join P Q := .mk (fun r => P.val r \/ Q.val r)
    (fun j d h => h.elim (fun p => .inl (P.property j d p)) (fun q => .inr (Q.property j d q)))
  greatest := .mk (fun _ => True) (fun _ _ _ => True.intro)
  least := .mk (fun _ => False) (fun _ _ h => False.elim h)
  glb := fun _ _ _ => .intro
    (fun h => .intro (fun r p => (h r p).left) (fun r p => (h r p).right))
    (fun h r p => .intro (h.left r p) (h.right r p))
  lub := fun _ _ _ => .intro
    (fun h => .intro (fun r p => h r (.inl p)) (fun r p => h r (.inr p)))
    (fun h r p => p.elim (h.left r) (h.right r))
  leTop := fun _ _ _ => True.intro
  botLe := fun _ _ h => False.elim h
  box := M.boxPred
  boxMono := fun {P Q} h =>
    M.bangGreatest (M.bangPersistent P.val) (fun r p => h r (M.derelict p))
  boxUnit := M.bangGreatest M.discardPersistent (fun _ h => h)
  boxMul := by
    intro P Q
    apply M.bangGreatest (M.persistentStar (M.bangPersistent P.val) (M.bangPersistent Q.val))
    intro r h
    apply M.pcm.starCases h
    exact fun _ _ j p q => M.pcm.starIntro j (M.derelict p) (M.derelict q)
  unbox := fun _ _ h => M.derelict h
  dig := fun P => M.bangGreatest (M.bangPersistent P.val) (fun _ h => h)
  drop := fun P _ h => (M.bangPersistent P.val).drop h
  copy := fun P _ h => (M.bangPersistent P.val).copy h
  val i := .mk (M.pcm.val i) (fun j => M.extend j)

theorem asAlgebra_interp (A : Formula) :
    (M.asAlgebra.interp A : M.StablePred).val = M.interp A := by
  induction A with
  | atom | one | top | zero => rfl
  | bang _ ih => rw [interp, <- ih]; rfl
  | tensor _ _ ih1 ih2 | lolli _ _ ih1 ih2 | conj _ _ ih1 ih2 | plus _ _ ih1 ih2 =>
    simp only [interp, <- ih1, <- ih2] <;> rfl

theorem asAlgebra_context (G : Context) :
    (M.asAlgebra.context G : M.StablePred).val = M.context G := by
  induction G with
  | nil => rfl
  | cons A G ih => rw [context, <- M.asAlgebra_interp, <- ih]; rfl

theorem asAlgebra_valid (G : Context) (C : Formula) :
    M.asAlgebra.Valid G C <-> M.Valid G C := by
  unfold Valid
  rw [<- M.asAlgebra_context, <- M.asAlgebra_interp]
  rfl

end Lucifer.ResourceModel
