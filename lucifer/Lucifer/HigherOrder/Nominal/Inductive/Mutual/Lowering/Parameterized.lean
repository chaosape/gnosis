import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Family
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Variance
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Parameterized
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {Q P : List (List (Ty S.arity))}

/-- Q are parameters; P are recursive predicates. Parameters have no defining
    equations and must never be silently solved as recursive components. -/
abbrev Source (S : Signature) (N : List (Ty S.arity)) (Q P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Kernel.Predicate.Template S N (Q ++ P) K

def check (source : Source S N Q P) : Bool := allSlots (fun i => accepted (source i))

theorem checkTrue (source : Source S N Q P) :
    check source = true <-> forall {K} (i : Slot P K), accepted (source i) = true := allSlotsTrue _

/-- The auxiliary outer equations are identities used only to package a
    supported operator. Instantiation takes its inner slice, not its joint
    least fixed point. This keeps parameters supplied by the caller. -/
def auxiliary (source : Source S N Q P) (h : check source = true) : Kernel.Predicate.Family.System S N (Q ++ P) where
  body := Slots.join (fun i => .hole (Slots.left P i) (identitySubstitution _)) source
  positive := by
    apply Slots.cases
    . intro K i
      simp only [Slots.joinLeft]
      rfl
    . intro K i
      simp only [Slots.joinRight]
      exact acceptedPositive (source i) ((checkTrue source).mp h i)

theorem auxiliaryAccepted (source : Source S N Q P) (h : check source = true) :
    checkFamily (auxiliary source h) = true := by
  apply (checkFamilyTrue _).mpr
  apply Slots.cases
  . intro K i
    simp only [auxiliary, Slots.joinLeft, accepted]
  . intro K i
    simpa only [auxiliary, Slots.joinRight] using (checkTrue source).mp h i

def family (source : Source S N Q P) (h : check source = true) (params : Assignment S N Q) : Family S N P :=
  Nested.innerFamily (lowerFamily (auxiliary source h) (auxiliaryAccepted source h)) params

def compile (source : Source S N Q P) (params : Assignment S N Q) : Option (Family S N P) :=
  if h : check source = true then some (family source h params) else none

theorem fill (source : Source S N Q P) (h : check source = true) (params : Assignment S N Q)
    (inv : Assignment S N P) {K} (i : Slot P K) :
    (family source h params i).fill inv = Template.instantiate (Slots.join params inv) (source i) := by
  rw [family, Nested.innerFill, lowerFamilyFill]
  simp only [auxiliary, Slots.joinRight]

theorem compileSome (source : Source S N Q P) (params : Assignment S N Q) (b : Family S N P) :
    compile source params = some (@b) <-> exists h : check source = true, @Eq (Family S N P) (family source h params) b := by
  unfold compile
  split <;> simp_all

theorem compileNone (source : Source S N Q P) (params : Assignment S N Q) :
    compile source params = none <-> check source = false := by
  unfold compile
  split <;> simp_all

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Parameterized
