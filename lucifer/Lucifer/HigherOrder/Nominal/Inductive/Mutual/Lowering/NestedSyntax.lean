import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedBody
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N K J : List (Ty S.arity)}

private def singleton {A : Type} {a : A} {X : A -> Type} (x : X a) : {b : A} -> Slot [a] b -> X b :=
  fun i => match i with | .here => x | .there j => nomatch j

/-- X = mu Y. body[X,Y], with possibly different arities for X and Y.
    The explicit argument tuple maps the inner formal context to the outer. -/
def source (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) : Kernel.Predicate.Family.System S N [K] where
  body := singleton (X := fun L => Kernel.Predicate.Template S N [K] L) (.mu b args)
  positive := by
    intro L i
    cases i with
    | here => exact acceptedBodyPositive b h
    | there j => nomatch j

/-- Lift the inner binder into a new predicate identity. The outer equation
    calls that identity; the inner equation keeps both recursive identities. -/
def joint (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) : Family S N [K,J] :=
  Slots.join
    (singleton (X := fun L => Body S N [K,J] L) (.recur (.there .here) args))
    (singleton (X := fun L => Body S N [K,J] L) (lowerBody b h))

theorem jointLeft (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) : joint b h args .here = .recur (.there .here) args := rfl

theorem jointRight (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) : joint b h args (.there .here) = lowerBody b h := rfl

def result (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) : Formula S N K := definition (joint b h args) .here

/-- A successful result contains the actual compiled family call. -/
def compile (b : Kernel.Predicate.Definition S N [K] J J) (args : Substitution S J K) : Option (Formula S N K) :=
  if h : acceptedBody b = true then some (result b h args) else none

theorem compileSome (b : Kernel.Predicate.Definition S N [K] J J) (args : Substitution S J K) (a : Formula S N K) :
    compile b args = some a <-> exists h : acceptedBody b = true, result b h args = a := by
  unfold compile
  split <;> simp_all

theorem compileNone (b : Kernel.Predicate.Definition S N [K] J J) (args : Substitution S J K) :
    compile b args = none <-> acceptedBody b = false := by
  unfold compile
  split <;> simp_all

/-- Filling the captured inner family gives exactly the source local body.
    The auxiliary declaration itself may have a different syntactic shape. -/
theorem capturedFill (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) (rho : Assignment S N [K]) (innerInv : Assignment S N [J])
    {L} (i : Slot [J] L) :
    (innerFamily (P := [K]) (Q := [J]) (joint b h args) rho i).fill innerInv =
      (Single.singleFamily (Template.instantiateBody rho b) i).fill innerInv := by
  cases i with
  | here =>
    rw [innerFill]
    change (lowerBody b h).fill (Slots.join rho innerInv) = _
    exact lowerBodyFill b h rho innerInv
  | there i => nomatch i

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
