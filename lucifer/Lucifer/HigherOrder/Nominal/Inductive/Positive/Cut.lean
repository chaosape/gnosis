import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.FactJudgment

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Phase
variable {S : Signature} {N G : List (Ty S.arity)}

/-- Every inference rule preserves the world-indexed candidate interpretation.
    The induction premise is interpreted for arbitrary formal arguments. -/
theorem candidateSoundness {m : Mode} {w : World S N G} {g c} (p : Derives m w g c) : Realizes w g c := by
  induction p with
  | id => exact Realizes.identity _ _
  | exchange perm _ ih => exact ih.exchange perm
  | oneR => exact Realizes.oneRight _
  | oneL _ ih => exact ih.oneLeft
  | tensorR _ _ ih jh => exact ih.tensorRight jh
  | tensorL _ ih => exact ih.tensorLeft
  | lolliR _ ih => exact ih.lolliRight
  | lolliL _ _ ih jh => exact ih.lolliLeft jh
  | withR _ _ ih jh => exact ih.withRight jh
  | withL1 _ ih => exact ih.withLeftOne
  | withL2 _ ih => exact ih.withLeftTwo
  | plusR1 _ ih => exact ih.plusRightOne
  | plusR2 _ ih => exact ih.plusRightTwo
  | plusL _ _ ih jh => exact ih.plusLeft jh
  | topR => exact Realizes.topRight _ _
  | zeroL => exact Realizes.zeroLeft _ _ _
  | promote reusable _ ih => exact Realizes.promote reusable ih
  | derelict _ ih => exact ih.derelict
  | weaken _ ih => exact ih.weaken
  | contract _ ih => exact ih.contract
  | allR _ ih => exact ih.allRight
  | allL _ ih => exact Realizes.allLeft _ ih
  | exR _ ih => exact Realizes.exRight _ ih
  | exL _ ih => exact ih.exLeft
  | nablaR _ ih => exact Realizes.blockRight [] _ ih
  | nablaL _ ih => exact Realizes.blockLeft [_] _ ih
  | generic _ ih => exact Realizes.blockRight [_] _ ih
  | blockR _ ih => exact Realizes.blockRight _ _ ih
  | blockL _ ih => exact Realizes.blockLeft _ _ ih
  | freshR fact _ ih => exact Realizes.testRight (.fresh _ _ _) fact ih
  | equalR fact _ ih => exact Realizes.testRight (.equal _ _) fact ih
  | freshL _ ih => exact Realizes.testDiscard (.fresh _ _ _) ih
  | equalL _ ih => exact Realizes.testDiscard (.equal _ _) ih
  | atomEq eq => exact Realizes.atomEquality eq
  | testL f _ ih => exact Realizes.testLeft f ih
  | absurd no => exact Realizes.absurd no _ _
  | muR _ ih => exact Realizes.fold _ _ _ ih
  | muL _ eq _ ih jh => exact Realizes.induction _ _ _ _ _ ih eq jh
  | cut _ _ _ ih jh => exact ih.cut jh

/-- Cut elimination for the typed nominal simultaneous fixed-point judgment.
    This is proof existence in Prop, not an executable normalization algorithm. -/
theorem cutElimination {w : World S N G} {g c} (p : Provable w g c) : CutFree w g c :=
  Realizes.reflects (candidateSoundness p)

theorem cutAdmissible {w : World S N G} {g d a c} (p : CutFree w g a) (q : CutFree w (a :: d) c) :
    CutFree w (g ++ d) c := cutElimination (.cut rfl (p.ofCutFree .full) (q.ofCutFree .full))

theorem provableIffCutFree {w : World S N G} {g c} : Provable w g c <-> CutFree w g c :=
  .intro cutElimination (fun p => p.ofCutFree .full)

end Lucifer.HigherOrder.Nominal.Inductive.Positive
