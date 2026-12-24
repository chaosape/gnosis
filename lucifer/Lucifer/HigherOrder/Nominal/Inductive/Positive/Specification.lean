import Lucifer.HigherOrder.Nominal.Inductive.Positive.Expression
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Family

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Specification
open Kernel.Predicate (Slot)
open Mutual.Lowering (allSlots allSlotsTrue)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

abbrev Equations (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Expression S N P K

def check (f : Equations S N P) : Bool := allSlots (fun i => (f i).check true)

theorem checkTrue (f : Equations S N P) : check f = true <-> forall {K} (i : Slot P K), (f i).check true = true :=
  allSlotsTrue _

def prepare (f : Equations S N P) (h : check f = true) : Family S N P :=
  fun i => (f i).prepare true ((checkTrue f).mp h i)

def result (f : Equations S N P) (h : check f = true) : Assignment S N P := definition (prepare f h)

def compile (f : Equations S N P) : Option (Family S N P) :=
  if h : check f = true then some (prepare f h) else none

theorem compileSome (f : Equations S N P) (b : Family S N P) :
    compile f = some (@b) <-> exists h : check f = true, @Eq (Family S N P) (prepare f h) b := by
  unfold compile
  split <;> simp_all

theorem compileSuccess (f : Equations S N P) : (compile f).isSome = check f := by
  unfold compile
  split <;> simp_all

theorem compileNone (f : Equations S N P) : compile f = none <-> check f = false := by
  unfold compile
  split <;> simp_all

theorem reconstruct (f : Equations S N P) (h : check f = true) {K} (i : Slot P K) :
    Expression.erase (prepare f h i) = f i := Expression.erasePrepare _ _ _

theorem prepareFill (f : Equations S N P) (h : check f = true) (rho : Assignment S N P) {K} (i : Slot P K) :
    (prepare f h i).fill rho = (f i).fill rho := Expression.prepareFill _ _ _ _

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Specification
