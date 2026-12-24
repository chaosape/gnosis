import Lucifer.Inductive.General.Model
import Lucifer.Inductive.General.Derivation

namespace Lucifer.Inductive.General

/-- Soundness for the algebraic models, with or without primitive cut. -/
theorem soundness {m G C} (d : Derives m G C) : Valid G C := by
  intro M good
  unfold Model.Valid
  induction d with
  | id => rw [M.singleton]; exact M.refl _
  | exchange p _ ih => rw [<- M.perm p]; exact ih
  | oneR => exact M.refl _
  | oneL _ ih => rw [Model.context, Model.interp, M.leftId]; exact ih
  | tensorR _ _ ih1 ih2 => rw [M.append]; exact M.mono ih1 ih2
  | tensorL _ ih =>
    rw [Model.context, Model.interp, M.assoc]
    exact ih
  | lolliR _ ih => exact (M.residual _ _ _).mp ih
  | lolliL _ _ ih1 ih2 =>
    rw [Model.context, M.append, <- M.assoc, M.comm (M.interp (.lolli _ _))]
    exact M.trans (M.monoLeft (M.trans (M.monoLeft ih1 _) (M.evalHom _ _)) _) ih2
  | withR _ _ ih1 ih2 => exact (M.glb _ _ _).mpr (.intro ih1 ih2)
  | @withL1 _ A B _ _ ih =>
    have h := (M.glb _ (M.interp A) (M.interp B)).mp (M.refl _)
    exact M.trans (M.monoLeft h.left _) ih
  | @withL2 _ A B _ _ ih =>
    have h := (M.glb _ (M.interp A) (M.interp B)).mp (M.refl _)
    exact M.trans (M.monoLeft h.right _) ih
  | @plusR1 _ A B _ ih =>
    have h := (M.lub (M.interp A) (M.interp B) _).mp (M.refl _)
    exact M.trans ih h.left
  | @plusR2 _ A B _ ih =>
    have h := (M.lub (M.interp A) (M.interp B) _).mp (M.refl _)
    exact M.trans ih h.right
  | plusL _ _ ih1 ih2 =>
    -- Residuation moves the common context out of the join.
    rw [Model.context, M.comm, M.residual]
    apply (M.lub _ _ _).mpr
    rw [Model.context, M.comm, M.residual] at ih1 ih2
    exact And.intro ih1 ih2
  | topR => exact M.leTop _
  | zeroL =>
    rw [Model.context, M.comm, M.residual]
    exact M.botLe _
  | promote g _ ih => exact M.trans (M.reusable g) (M.boxMono ih)
  | derelict _ ih => exact M.trans (M.monoLeft (M.unbox _) _) ih
  | weaken _ ih =>
    apply M.trans (M.monoLeft (M.drop _) _)
    rw [M.leftId]
    exact ih
  | contract _ ih =>
    apply M.trans (M.monoLeft (M.copy _) _)
    rw [M.assoc]
    exact ih
  | @muR g b _ ih =>
    rw [M.interpFill] at ih
    exact M.trans ih (M.leastFold (M.bodyMonotone b))
  | @muL g b i c _ _ ih1 ih2 =>
    rw [M.singleton, M.interpFill] at ih1
    exact M.trans (M.monoLeft (M.leastInduction (good i) ih1) _) ih2
  | cut _ _ _ ih1 ih2 =>
    rw [M.append]
    exact M.trans (M.monoLeft ih1 _) ih2

end Lucifer.Inductive.General
