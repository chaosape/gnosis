import Lucifer.HigherOrder.Quantified.Indexed.Model
import Lucifer.HigherOrder.Quantified.Derivation

namespace Lucifer.HigherOrder.Quantified.Indexed

variable {S : Signature} {p : Ty S.arity}
namespace Doctrine
variable (M : Doctrine S p)

theorem allInstance {G} (s : Ty S.arity) (t : Term S G s) (y : (M.fiber (s :: G)).Carrier) :
    (M.fiber G).le (M.all s y) ((M.reindex (instantiateSubstitution s t)).map y) := by
  have counit := (M.allAdj s (M.all s y) y).mpr ((M.fiber G).refl _)
  simpa only [M.sectionMap] using (M.reindex (instantiateSubstitution s t)).mono counit

theorem exInstance {G} (s : Ty S.arity) (t : Term S G s) (y : (M.fiber (s :: G)).Carrier) :
    (M.fiber G).le ((M.reindex (instantiateSubstitution s t)).map y) (M.ex s y) := by
  have unit := (M.exAdj s y (M.ex s y)).mp ((M.fiber G).refl _)
  simpa only [M.sectionMap] using (M.reindex (instantiateSubstitution s t)).mono unit

end Doctrine

theorem soundness {m G D A} (d : Derives (S := S) (p := p) m (G := G) D A) : Valid D A := by
  intro M
  unfold Doctrine.Valid
  induction d with
  | @id G A =>
    simp only [Doctrine.context, (M.fiber G).comm (M.interp A), (M.fiber G).leftId]
    exact (M.fiber G).refl _
  | exchange perm _ ih => rw [<- M.perm perm]; exact ih
  | oneR => exact (M.fiber _).refl _
  | @oneL G _ _ _ ih => simpa only [Doctrine.context, Doctrine.interp, (M.fiber G).leftId] using ih
  | tensorR _ _ ih jh => rw [M.append]; exact (M.fiber _).mono ih jh
  | @tensorL G _ _ _ _ _ ih =>
    simp only [Doctrine.context, Doctrine.interp, (M.fiber G).assoc] at *
    exact ih
  | lolliR _ ih => exact ((M.fiber _).residual _ _ _).mp ih
  | @lolliL G V D A B C _ _ ih jh =>
    let L := M.fiber G
    change L.le (L.mul (M.interp (.lolli A B)) (M.context (V ++ D))) (M.interp C)
    rw [M.append, <- L.assoc, L.comm (M.interp (.lolli A B))]
    exact L.trans (L.monoLeft (L.trans (L.monoLeft ih _) (L.evalHom _ _)) _) jh
  | withR _ _ ih jh => exact ((M.fiber _).glb _ _ _).mpr (.intro ih jh)
  | @withL1 G _ A B _ _ ih =>
    let L := M.fiber G
    exact L.trans (L.monoLeft (((L.glb _ (M.interp A) (M.interp B)).mp (L.refl _)).1) _) ih
  | @withL2 G _ A B _ _ ih =>
    let L := M.fiber G
    exact L.trans (L.monoLeft (((L.glb _ (M.interp A) (M.interp B)).mp (L.refl _)).2) _) ih
  | @plusR1 G _ A B _ ih =>
    let L := M.fiber G
    exact L.trans ih (((L.lub (M.interp A) (M.interp B) _).mp (L.refl _)).1)
  | @plusR2 G _ A B _ ih =>
    let L := M.fiber G
    exact L.trans ih (((L.lub (M.interp A) (M.interp B) _).mp (L.refl _)).2)
  | @plusL G _ _ _ _ _ _ ih jh =>
    let L := M.fiber G
    rw [Doctrine.context, L.comm, L.residual]
    apply (L.lub _ _ _).mpr
    rw [Doctrine.context, L.comm, L.residual] at ih jh
    exact .intro ih jh
  | topR => exact (M.fiber _).leTop _
  | @zeroL G =>
    rw [Doctrine.context, (M.fiber G).comm, (M.fiber G).residual]
    exact (M.fiber G).botLe _
  | promote u _ ih => exact (M.fiber _).trans (M.reusable u) ((M.fiber _).boxMono ih)
  | derelict _ ih => exact (M.fiber _).trans ((M.fiber _).monoLeft ((M.fiber _).unbox _) _) ih
  | @weaken G _ _ _ _ ih =>
    apply (M.fiber G).trans ((M.fiber G).monoLeft ((M.fiber G).drop _) _)
    rw [(M.fiber G).leftId]
    exact ih
  | @contract G _ _ _ _ ih =>
    apply (M.fiber G).trans ((M.fiber G).monoLeft ((M.fiber G).copy _) _)
    rw [(M.fiber G).assoc]
    exact ih
  | allR _ ih => apply (M.allAdj _ _ _).mp; rwa [<- M.contextWeaken]
  | @allL G D s A t C _ ih =>
    apply (M.fiber G).trans ((M.fiber G).monoLeft (M.allInstance s t (M.interp A)) _)
    simpa only [Doctrine.context, instantiate, M.interpSubst] using ih
  | @exR G D s A t _ ih =>
    apply (M.fiber G).trans _ (M.exInstance s t (M.interp A))
    simpa only [instantiate, M.interpSubst] using ih
  | @exL G D s A C _ ih =>
    let L := M.fiber G
    rw [Doctrine.context, L.comm, L.residual]
    apply (M.exAdj _ _ _).mpr
    rw [(M.reindex _).hom, <- M.contextWeaken]
    rw [Doctrine.context, (M.fiber _).comm, (M.fiber _).residual] at ih
    simpa only [weakenFormula, M.interpSubst] using ih
  | cut _ _ _ ih jh => rw [M.append]; exact (M.fiber _).trans ((M.fiber _).monoLeft ih _) jh

end Lucifer.HigherOrder.Quantified.Indexed
