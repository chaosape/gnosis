import Lucifer.Metatheory.Cut

/-! Invertibility of the two additive rules that share a context. -/
namespace Lucifer
open Formula

/-- Project a cut-free proof without changing its context. -/
theorem withRightIff {G A B} :
    CutFree G (A & B) <-> (CutFree G A /\ CutFree G B) := by
  constructor
  . intro d
    have project : forall {X}, CutFree [A & B] X -> CutFree G X := by
      intro X p
      simpa using cutAdmissible (D := []) d p
    exact And.intro (project (.withL1 .id)) (project (.withL2 .id))
  . exact fun h => .withR h.left h.right

/-- Either summand can replace the disjunction, preserving the other assumptions. -/
theorem plusLeftIff {G A B C} :
    CutFree ((A + B) :: G) C <-> (CutFree (A :: G) C /\ CutFree (B :: G) C) := by
  constructor
  . intro d
    exact And.intro (cutAdmissible (G := [A]) (.plusR1 .id) d)
      (cutAdmissible (G := [B]) (.plusR2 .id) d)
  . exact fun h => .plusL h.left h.right

end Lucifer
