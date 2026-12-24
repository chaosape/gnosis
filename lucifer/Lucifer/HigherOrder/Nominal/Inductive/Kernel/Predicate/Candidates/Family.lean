import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Variance
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

namespace Families

def Below (v z : Valuation S N P) : Prop := forall {K} (i : Slot P K), Included (v i) (z i)
theorem belowAntisymm {v z : Valuation S N P} (vz : Below v z) (zv : Below z v) :
    @Eq (Valuation S N P) v z := by
  funext K i G w args g
  exact propext (.intro (vz i w args g) (zv i w args g))

def Eligible (v : Valuation S N P) : Prop := Exists fun rho : Assignment S N P => Represents rho v
def PreFixed (f : Valuation S N P -> Valuation S N P) (v : Valuation S N P) : Prop := Below (f v) v
def Monotone (f : Valuation S N P -> Valuation S N P) : Prop := forall {v z}, Below v z -> Below (f v) (f z)

/-- Intersect represented pre-fixed families. This definition by itself does
    not supply formulas representing the intersection or an unfolding rule. -/
def least (f : Valuation S N P -> Valuation S N P) : Valuation S N P :=
  fun {_K} i {_G} w args g => forall v, Eligible v -> PreFixed f v -> v i w args g

theorem induction (f : Valuation S N P -> Valuation S N P) {v : Valuation S N P}
    (eligible : Eligible v) (pre : PreFixed f v) : Below (least f) v :=
  fun {_K} _ {_G} _ _ _ h => h v eligible pre

theorem natural (f : Valuation S N P -> Valuation S N P) {K} (i : Slot P K) : Natural (least f i) := by
  intro G H w u args sigma legal g h v eligible pre
  let .intro rho represented := eligible
  exact (represented i).natural args sigma legal g (h v (.intro rho represented) pre)

theorem closed (f : Valuation S N P -> Valuation S N P) {K} (i : Slot P K) : Closed (least f i) := by
  intro G w args g h v eligible pre
  let .intro rho represented := eligible
  exact (represented i).closed w args g (closeMono (induction f (.intro rho represented) pre i) w args g h)

theorem respectful (f : Valuation S N P -> Valuation S N P) {K} (i : Slot P K) : Respectful (least f i) := by
  intro G w args args' eq g h v eligible pre
  let .intro rho represented := eligible
  exact (represented i).respectful w args args' eq g (h v (.intro rho represented) pre)

theorem fold (f : Valuation S N P -> Valuation S N P) (mono : Monotone f) : PreFixed f (least f) := by
  intro K i G w args g h v eligible pre
  exact pre i w args g (mono (induction f eligible pre) i w args g h)

theorem compare (f h : Valuation S N P -> Valuation S N P)
    (below : forall v, Eligible v -> Below (f v) (h v)) : Below (least f) (least h) := by
  intro K i G w args g input v eligible pre
  exact input v eligible (fun {_J} j {_H} u a d hfv => pre j u a d (below v eligible j u a d hfv))

/-- Unfolding requires a represented image of the least family. This hypothesis
    is explicit: proving it needs the missing family-call candidate theorem. -/
theorem unfoldOfRepresented (f : Valuation S N P -> Valuation S N P) (mono : Monotone f)
    (image : Eligible (f (least f))) : Below (least f) (f (least f)) :=
  induction f image (mono (fold f mono))

def greatest : Valuation S N P := fun _ => Phase.greatest

theorem greatestEligible : Eligible (greatest : Valuation S N P) :=
  .intro (fun _ => Formula.top) (fun _ => greatestCandidate)

theorem greatestPreFixed (f : Valuation S N P -> Valuation S N P) : PreFixed f greatest :=
  fun {_K} _ {_G} _ _ _ _ => True.intro

/-- The intersection always has a represented pre-fixed family to quantify over. -/
theorem hasPreFixed (f : Valuation S N P -> Valuation S N P) : Exists fun v => Eligible v /\ PreFixed f v :=
  .intro greatest (.intro greatestEligible (greatestPreFixed f))

end Families

def operator (F : Family.System S N P) (v : Valuation S N P) : Valuation S N P := fun i => interpret v (F.body i)

def unfoldAssignment (F : Family.System S N P) (rho : Assignment S N P) : Assignment S N P :=
  fun i => (F.body i).instantiate rho

theorem operatorRepresents (F : Family.System S N P) {rho : Assignment S N P} {v : Valuation S N P}
    (h : Represents rho v) : Represents (unfoldAssignment F rho) (operator F v) := fun i => representation (F.body i) (fun j => h j)

theorem operatorEligible (F : Family.System S N P) {v : Valuation S N P} (h : Families.Eligible v) :
    Families.Eligible (operator F v) := by
  let .intro rho represented := h
  exact .intro (unfoldAssignment F rho) (operatorRepresents F (fun i => represented i))

theorem operatorMonotone (F : Family.System S N P) : Families.Monotone (operator F) := by
  intro v z h K i G w args g input
  exact variance (F.body i) (fun _ => true) (F.positive i) (fun j => h j) w args g input

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
