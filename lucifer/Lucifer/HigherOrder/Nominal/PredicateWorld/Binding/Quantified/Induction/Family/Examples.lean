import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Legacy
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Nesting
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Examples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Examples
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
open Induction.Examples (noArgs openNil)
open EqualityExamples (unaryArgs)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Two different slots have the same nullary arity. The first component
    depends on the second, whose equation supplies the unit constructor. -/
def seeded : Bodies S N [[], []] P G :=
  Replacement.cons (.pred (.there .here) noArgs) (Replacement.cons (.fixed .one) (fun {K} (i : Slot [] K) => nomatch i))

theorem seededPositive : Positive (seeded (S := S) (N := N) (P := P) (G := G)) := by
  intro K i
  cases i with
  | here => exact .active _ _ rfl
  | there i => cases i with
    | here => exact .fixed _
    | there no => cases no

theorem seededFillHead (values : Replacement S N [[], []] P G) :
    fill seeded values .here = values (.there .here) := by
  change ((values (.there .here)).substitute (fun v => .var v)).substitute (fun v => .var v) = _
  rw [Formula.substituteIdentity, Formula.substituteIdentity]

theorem seededTail : CutFree h [] (leastAt seeded (.there .here) noArgs) := by
  have fold := Positive.constructor (seededPositive (S := S) (N := N) (P := P) (G := G)) h (.there .here) noArgs
  exact cutAdmissible .oneR fold

theorem seededHead : CutFree h [] (leastAt seeded .here noArgs) := by
  have fold := Positive.constructor (seededPositive (S := S) (N := N) (P := P) (G := G)) h .here noArgs
  rw [seededFillHead, leastOpen] at fold
  exact cutAdmissible seededTail fold

/-- Providing only the selected component's zero invariant would omit the
    unit component's impossible closure step. The resulting rule is refuted. -/
theorem noPartialFamilyInduction : Not (Provable (S := S) (N := N) .empty
    [leastAt seeded .here noArgs] (.fixed .zero)) := by
  intro p
  exact Quantified.Examples.consistency (.cut rfl (seededHead.ofCutFree .full) p)

def cycle : Bodies S N [[], []] P G :=
  Replacement.cons (.pred (.there .here) noArgs) (Replacement.cons (.pred .here noArgs) (fun {K} (i : Slot [] K) => nomatch i))

theorem cyclePositive : Positive (cycle (S := S) (N := N) (P := P) (G := G)) := by
  intro K i
  cases i with
  | here => exact .active _ _ rfl
  | there i => cases i with
    | here => exact .active _ _ rfl
    | there no => cases no

def zeros (R : List (List (Ty S.arity))) : Replacement S N R P G := fun _ => .fixed .zero

theorem cycleZero {K} (i : Slot [[], []] K) (args : Substitution S K G) :
    CutFree h [leastAt cycle i args] (.fixed .zero) := by
  have closed : forall {J} (j : Slot [[], []] J), CutFree (Binding.History.arguments J h)
      [fill cycle (zeros [[], []]) j] (zeros [[], []] j) := by
    intro J j
    cases j with
    | here => exact .id
    | there j => cases j with
      | here => exact .id
      | there no => cases no
  exact induction cycle (zeros [[], []]) closed i args

theorem noUnfoundedCycle : Not (Provable (S := S) (N := N) .empty [] (leastAt cycle .here noArgs)) := by
  intro p
  exact Quantified.Examples.consistency (.cut rfl p ((cycleZero .here noArgs).ofCutFree .full))

/-- The equations have different argument lists and retain both an ordinary
    capture and a nullary predicate parameter. -/
def heterogeneous (s : Ty S.arity) : Bodies S N [[], [s]] [[]] [s] :=
  Replacement.cons (.plus (.fixed .one) (.tensor (.pred (.there (.there .here)) noArgs)
      (.pred (.there .here) (unaryArgs (.var .here)))))
    (Replacement.cons (.pred .here noArgs) (fun {K} (i : Slot [] K) => nomatch i))

theorem heterogeneousPositive (s : Ty S.arity) : Positive (heterogeneous (S := S) (N := N) s) := by
  intro K i
  cases i with
  | here => exact .plus (.fixed _) (.tensor (.inactive _ _ rfl) (.active _ _ rfl))
  | there i => cases i with
    | here => exact .active _ _ rfl
    | there no => cases no

theorem heterogeneousFixedPoint (s : Ty S.arity) (k : History S N [[]] [s]) (t : Term S [s] s) :
    CutFree k [(fill (heterogeneous s) (least (heterogeneous s)) (.there .here)).openArguments (unaryArgs t)]
      (leastAt (heterogeneous s) (.there .here) (unaryArgs t)) /\
    CutFree k [leastAt (heterogeneous s) (.there .here) (unaryArgs t)]
      ((fill (heterogeneous s) (least (heterogeneous s)) (.there .here)).openArguments (unaryArgs t)) :=
  Positive.fixedPoint (heterogeneousPositive s) k (.there .here) (unaryArgs t)

theorem heterogeneousEmpty (s : Ty S.arity) (k : History S N [[]] [s]) :
    CutFree k [] (leastAt (heterogeneous s) .here noArgs) :=
  cutAdmissible (.plusR1 .oneR) (Positive.constructor (heterogeneousPositive s) k .here noArgs)

def quantified : Bodies S N [[], []] P G :=
  Replacement.cons
    (.allPred [] (.lolli (.pred .here noArgs) (.tensor (.pred .here noArgs) (.pred (.there (.there .here)) noArgs))))
    (Replacement.cons (.lolli (.lolli (.pred .here noArgs) (.fixed .one)) (.fixed .one)) (fun {K} (i : Slot [] K) => nomatch i))

theorem quantifiedPositive : Positive (quantified (S := S) (N := N) (P := P) (G := G)) := by
  intro K i
  cases i with
  | here => exact .allPred (.lolli (.inactive _ _ rfl) (.tensor (.inactive _ _ rfl) (.active _ _ rfl)))
  | there i => cases i with
    | here => exact .lolli (.lolli (.active _ _ rfl) (.fixed _)) (.fixed _)
    | there no => cases no

theorem quantifiedFixedPoint :
    CutFree h [(fill (quantified (S := S) (N := N) (P := P) (G := G)) (least quantified) .here).openArguments noArgs]
      (leastAt quantified .here noArgs) /\
    CutFree h [leastAt (quantified (S := S) (N := N) (P := P) (G := G)) .here noArgs]
      ((fill quantified (least quantified) .here).openArguments noArgs) :=
  Positive.fixedPoint quantifiedPositive h .here noArgs

theorem normalizeFamilyCut : CutFree h [] (leastAt seeded .here noArgs) := by
  have fold := Positive.constructor (seededPositive (S := S) (N := N) (P := P) (G := G)) h .here noArgs
  rw [seededFillHead, leastOpen] at fold
  exact cutElimination (.cut rfl (seededTail.ofCutFree .full) (fold.ofCutFree .full))

def resource : Bodies S N [[], []] [[]] G :=
  Replacement.cons (.pred (.there (.there .here)) noArgs) (Replacement.cons (.pred .here noArgs) (fun {K} (i : Slot [] K) => nomatch i))

theorem resourcePositive : Positive (resource (S := S) (N := N) (G := G)) := by
  intro K i
  cases i with
  | here => exact .inactive _ _ rfl
  | there i => cases i with
    | here => exact .active _ _ rfl
    | there no => cases no

theorem resourceFillHead (values : Replacement S N [[], []] [[]] G) :
    fill resource values .here = .pred .here noArgs := by
  change Formula.pred .here _ = Formula.pred .here _
  congr 1
  funext s v
  cases v

theorem resourceFillTail (values : Replacement S N [[], []] [[]] G) :
    fill resource values (.there .here) = values .here := by
  change ((values .here).substitute (fun v => .var v)).substitute (fun v => .var v) = _
  rw [Formula.substituteIdentity, Formula.substituteIdentity]

theorem wrapResource (k : History S N [[]] G) :
    CutFree k [.pred .here noArgs] (leastAt resource (.there .here) noArgs) := by
  have first := Positive.constructor (resourcePositive (S := S) (N := N) (G := G)) k .here noArgs
  rw [resourceFillHead, openNil] at first
  have second := Positive.constructor (resourcePositive (S := S) (N := N) (G := G)) k (.there .here) noArgs
  rw [resourceFillTail, leastOpen] at second
  exact cutAdmissible first second

theorem unwrapResource (k : History S N [[]] G) :
    CutFree k [leastAt resource (.there .here) noArgs] (.pred .here noArgs) := by
  have first := Positive.unfold (resourcePositive (S := S) (N := N) (G := G)) k (.there .here) noArgs
  rw [resourceFillTail, leastOpen] at first
  have second := Positive.unfold (resourcePositive (S := S) (N := N) (G := G)) k .here noArgs
  rw [resourceFillHead, openNil] at second
  exact cutAdmissible first second

theorem noFamilyDiscard : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [leastAt resource (.there .here) noArgs] (.fixed .one)) := by
  intro p
  exact Quantified.Examples.noDiscard (.cut rfl ((wrapResource _).ofCutFree .full) p)

theorem noFamilyDuplication : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [leastAt resource (.there .here) noArgs]
    (.tensor (leastAt resource (.there .here) noArgs) (leastAt resource (.there .here) noArgs))) := by
  intro p
  have unpack : Provable (S := S) (N := N) (.predicate [] .empty)
      [.tensor (leastAt resource (.there .here) noArgs) (leastAt resource (.there .here) noArgs)]
      (.tensor (.pred .here noArgs) (.pred .here noArgs)) :=
    .tensorL (.tensorR ((unwrapResource _).ofCutFree .full) ((unwrapResource _).ofCutFree .full))
  exact Quantified.Examples.noDuplication (.cut rfl ((wrapResource _).ofCutFree .full) (.cut rfl p unpack))

def generic {s} (allowed : List.Mem s N) : Bodies S N [[], []] P G :=
  Replacement.cons (.nabla s allowed (.pred (.there .here) noArgs))
    (Replacement.cons (.conj (.pred .here noArgs) (.fixed .one)) (fun {K} (i : Slot [] K) => nomatch i))

theorem genericPositive {s} (allowed : List.Mem s N) : Positive (generic (S := S) (P := P) (G := G) allowed) := by
  intro K i
  cases i with
  | here => exact .nabla allowed (.active _ _ rfl)
  | there i => cases i with
    | here => exact .conj (.active _ _ rfl) (.fixed _)
    | there no => cases no

theorem genericUnfold {s} (allowed : List.Mem s N) :
    CutFree h [leastAt (generic allowed) .here noArgs]
      ((fill (generic allowed) (least (generic allowed)) .here).openArguments noArgs) :=
  Positive.unfold (genericPositive allowed) h .here noArgs

def inner : Bodies S N [[], []] ([] :: P) G :=
  Replacement.cons (.pred (.there (.there .here)) noArgs) (Replacement.cons (.pred .here noArgs) (fun {K} (i : Slot [] K) => nomatch i))

theorem innerPositive : Positive (inner (S := S) (N := N) (P := P) (G := G)) := by
  intro K i
  cases i with
  | here => exact .inactive _ _ rfl
  | there i => cases i with
    | here => exact .active _ _ rfl
    | there no => cases no

def nested : Induction.Operator S N P G [] := leastAt inner (.there .here) noArgs

theorem nestedPositive : Induction.Positive (nested (S := S) (N := N) (P := P) (G := G)) := by
  apply leastAtVariance
  intro K i
  cases i with
  | here => exact .active _ _ rfl
  | there i => cases i with
    | here => exact .inactive _ _ rfl
    | there no => cases no

theorem nestedConstructor : CutFree h [(Induction.fill nested (Induction.least nested)).openArguments noArgs]
    (Induction.leastAt nested noArgs) := Induction.Positive.constructor nestedPositive h noArgs

theorem legacyFixedPoint {R K} (b : Inductive.Positive.Family S N R) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [(fill (Legacy.translate b) (least (Legacy.translate b)) i).openArguments args]
      (leastAt (Legacy.translate b) i args) /\
    CutFree h [leastAt (Legacy.translate b) i args]
      ((fill (Legacy.translate b) (least (Legacy.translate b)) i).openArguments args) :=
  Positive.fixedPoint (Legacy.translatePositive b) h i args

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Examples
