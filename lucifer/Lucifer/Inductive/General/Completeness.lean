import Lucifer.Inductive.General.Cut
import Lucifer.Inductive.General.Soundness

namespace Lucifer.Inductive.General.Phase

private theorem congrTwo {a b c : Type} (f : a -> b -> c)
    {x y : a} {u v : b} (h : x = y) (k : u = v) : f x u = f y v := by
  cases h
  cases k
  rfl

abbrev ClosedPred := {x : Pred // Closed x}

/-- A concrete model built from tests against cut-free continuations. All
    algebra laws are consequences of closure, exchange and inference rules. -/
def model : Model where
  Carrier := ClosedPred
  le x y := Below x.val y.val
  refl := fun _ => Below.refl _
  trans := Below.trans
  antisymm := fun h k => Subtype.ext (funext fun g => propext (.intro (h g) (k g)))
  unit := .mk unit (closedClose _)
  mul x y := .mk (tensor x.val y.val) (closedClose _)
  hom x y := .mk (hom x.val y.val) (closedHom _ y.property)
  leftId := fun x => Subtype.ext (tensorUnit x.property)
  comm := fun x y => Subtype.ext (tensorComm _ _)
  assoc := fun x y z => Subtype.ext (tensorAssoc _ _ _)
  residual := fun _ _ z => residual z.property
  meet x y := .mk (meet x.val y.val) (closedMeet x.property y.property)
  join x y := .mk (join x.val y.val) (closedClose _)
  greatest := .mk greatest closedTop
  least := .mk bottom (closedClose _)
  glb := fun _ _ _ => meetGlb
  lub := fun _ _ z => joinLub z.property
  leTop := fun _ _ _ => True.intro
  botLe := fun x => closeLeast x.property (fun _ h => h.elim)
  box x := .mk (box x.val) (closedClose _)
  boxMono := boxMono
  boxUnit := boxUnit
  boxMul := fun x y => boxMul x.val y.val
  unbox := fun x => unbox x.property
  dig := fun x => boxDig x.val
  drop := fun x => boxDrop x.val
  copy := fun x => boxCopy x.val
  val n := .mk (fun g => CutFree g (.atom n)) (closedProof _)
  inf s := .mk (fun g => forall x : ClosedPred, s x -> x.val g) (by
    intro g h x hx
    exact x.property g (closeMono (fun _ k => k x hx) g h))
  infGlb := fun _ _ => .intro (fun h y hy g hg => h g hg y hy)
    (fun h g hg y hy => h y hy g hg)
  designated x := Eligible x.val

mutual
  theorem interpAgreement (a : Formula) : (model.interp a).val = a.interp := by
    cases a with
    | atom | one | zero | top => rfl
    | tensor a b => exact congrTwo tensor (interpAgreement a) (interpAgreement b)
    | lolli a b => exact congrTwo hom (interpAgreement a) (interpAgreement b)
    | conj a b => exact congrTwo meet (interpAgreement a) (interpAgreement b)
    | plus a b => exact congrTwo join (interpAgreement a) (interpAgreement b)
    | bang a => exact congrArg box (interpAgreement a)
    | mu b =>
      funext g
      apply propext
      constructor
      . intro h x hx pre
        let .intro i hi := hx
        exact h (.mk x hi.closed) (.intro (.intro i hi) (by
          change Below (model.body b (.mk x hi.closed)).val x
          rw [bodyAgreement]
          exact pre))
      . intro h x hx
        apply h x.val hx.left
        have pre := hx.right
        change Below (model.body b x).val x.val at pre
        rw [bodyAgreement] at pre
        exact pre
  theorem bodyAgreement (b : Body) (x : ClosedPred) :
      (model.body b x).val = b.interp x.val := by
    cases b with
    | recur => rfl
    | fixed a => exact interpAgreement a
    | tensor a b => exact congrTwo tensor (bodyAgreement a x) (bodyAgreement b x)
    | conj a b => exact congrTwo meet (bodyAgreement a x) (bodyAgreement b x)
    | plus a b => exact congrTwo join (bodyAgreement a x) (bodyAgreement b x)
    | lolli a b => exact congrTwo hom (interpAgreement a) (bodyAgreement b x)
    | bang a => exact congrArg box (bodyAgreement a x)
end

theorem admissible : model.Admissible := by
  intro a
  change Eligible (model.interp a).val
  rw [interpAgreement]
  exact .intro a a.fundamental

theorem contextAgreement (g : Context) : (model.context g).val = context g := by
  induction g with
  | nil => rfl
  | cons a g ih => exact congrTwo tensor (interpAgreement a) ih

end Lucifer.Inductive.General.Phase

namespace Lucifer.Inductive.General

/-- Cut-free completeness for all admissible complete-lattice Henkin models. -/
theorem completeness {g c} (h : Valid g c) : CutFree g c := by
  have v := h Phase.model Phase.admissible
  change Phase.Below (Phase.model.context g).val (Phase.model.interp c).val at v
  rw [Phase.contextAgreement, Phase.interpAgreement] at v
  exact continuationComplete v

theorem validIffCutFree {g c} : Valid g c <-> CutFree g c :=
  .intro completeness soundness

theorem validIffProvable {g c} : Valid g c <-> Provable g c :=
  .intro (fun h => (completeness h).toFull) soundness

theorem countermodel {g c} (h : Not (Provable g c)) : Not (Phase.model.Valid g c) := by
  intro v
  apply h
  apply Derives.toFull
  apply continuationComplete
  change Phase.Below (Phase.model.context g).val (Phase.model.interp c).val at v
  rwa [Phase.contextAgreement, Phase.interpAgreement] at v

end Lucifer.Inductive.General
