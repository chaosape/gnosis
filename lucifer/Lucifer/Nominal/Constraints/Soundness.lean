import Lucifer.Nominal.Constraints.Cut
import Lucifer.Nominal.Scoped.Soundness

namespace Lucifer.Nominal.Constraints
open FirstOrder Scoped
variable {N : List Ty}

theorem Conflict.sound {G} {hist : Scoped.History N G} {A : Scoped.Formula N G}
    (p : Conflict hist A) (M : Scoped.Model N) (env : Environment M.base G)
    (legal : Scoped.History.Legal M hist env) (r : M.resources.pcm.Resource) :
    Not (Scoped.interp M A env r) := by
  intro test
  cases p with
  | selfFresh allowed t =>
    let .intro _ (.intro a (.intro eq apart)) := test
    rw [eq, (M.domains _ allowed).atomNames] at apart
    exact apart (.head _)
  | equalApart p =>
    let .intro a (.intro eq apart) := p.sound M env legal
    rw [<- test.2, eq, (M.domains _ _).atomNames] at apart
    exact apart (.head _)
  | equalApartRev p =>
    let .intro a (.intro eq apart) := p.sound M env legal
    rw [test.2, eq, (M.domains _ _).atomNames] at apart
    exact apart (.head _)

theorem conflictLeftSound {G} {hist : Scoped.History N G} {Gamma : Scoped.Context N G}
    {A C : Scoped.Formula N G} (p : Conflict hist A) : Scoped.Valid hist (A :: Gamma) C := by
  intro M env legal r input
  let .intro x (.intro y (.intro join (.intro test rest))) := input
  exact (p.sound M env legal x test).elim

theorem equalFreshLeftSound {G s} {hist : Scoped.History N G} {Gamma : Scoped.Context N G}
    {allowed : List.Mem s N} {n v : Term G s} {C : Scoped.Formula N G} :
    Scoped.Valid hist (.equal n v :: .fresh s allowed n v :: Gamma) C := by
  intro M env legal r input
  let .intro x (.intro y (.intro join (.intro eq rest))) := input
  let .intro z (.intro w (.intro split (.intro fresh others))) := rest
  let .intro _ (.intro a (.intro same apart)) := fresh
  rw [<- eq.2, same, (M.domains s allowed).atomNames] at apart
  exact (apart (.head _)).elim

theorem soundness {m : Mode} {G : List Ty} {hist : Scoped.History N G} {Gamma : Scoped.Context N G} {C : Scoped.Formula N G}
    (d : Derives m hist Gamma C) : Scoped.Valid hist Gamma C := by
  induction d with
  | id => exact Scoped.identitySound
  | exchange perm _ ih => exact Scoped.exchangeSound perm ih
  | oneR => exact Scoped.oneRightSound
  | oneL _ ih => exact Scoped.oneLeftSound ih
  | tensorR _ _ ih1 ih2 => exact Scoped.tensorRightSound ih1 ih2
  | tensorL _ ih => exact Scoped.tensorLeftSound ih
  | lolliR _ ih => exact Scoped.lolliRightSound ih
  | lolliL _ _ ih1 ih2 => exact Scoped.lolliLeftSound ih1 ih2
  | withR _ _ ih1 ih2 => exact Scoped.withRightSound ih1 ih2
  | withL1 _ ih => exact Scoped.withLeftOneSound ih
  | withL2 _ ih => exact Scoped.withLeftTwoSound ih
  | plusR1 _ ih => exact Scoped.plusRightOneSound ih
  | plusR2 _ ih => exact Scoped.plusRightTwoSound ih
  | plusL _ _ ih1 ih2 => exact Scoped.plusLeftSound ih1 ih2
  | topR => exact Scoped.topRightSound
  | zeroL => exact Scoped.zeroLeftSound
  | promote reusable _ ih => exact Scoped.promoteSound reusable ih
  | derelict _ ih => exact Scoped.derelictSound ih
  | weaken _ ih => exact Scoped.weakenSound ih
  | contract _ ih => exact Scoped.contractSound ih
  | allR _ ih => exact Scoped.allRightSound ih
  | allL _ ih => exact Scoped.allLeftSound ih
  | exR _ ih => exact Scoped.exRightSound ih
  | exL _ ih => exact Scoped.exLeftSound ih
  | nablaR _ ih => exact Scoped.nablaRightSound ih
  | nablaL _ ih => exact Scoped.nablaLeftSound ih
  | generic _ ih => exact Scoped.genericSound ih
  | freshR evidence _ ih => exact Scoped.freshRightSound evidence ih
  | equalR term _ ih => exact Scoped.equalRightSound term ih
  | freshL _ ih => exact Scoped.freshLeftSound ih
  | equalL _ ih => exact Scoped.equalLeftSound ih
  | blockR _ ih => exact Scoped.blockRightSound ih
  | blockL _ ih => exact Scoped.blockLeftSound ih
  | conflictL p => exact conflictLeftSound p
  | equalFreshL => exact equalFreshLeftSound
  | cut _ _ _ ih1 ih2 => exact Scoped.cutSound ih1 ih2


end Lucifer.Nominal.Constraints
