import Logic.Reasoning.Specification.Propositional.Internal.Code
import Logic.Reasoning.Higher.Horn.Model

/-! Ground data for the indexed certificate representation. A natural
and a pair have distinct outer tags. Only an outer box or a fixed
equality or freshness test can head a nonempty reusable context. -/

namespace Logic.Reasoning.Specification.Indexed
open Higher.Horn Higher.Horn.Algebra BinderTrial
open Propositional.Internal (num count count_num)
variable {X : Type} [Algebra X]

def leaf (n : Nat) : X := pair tip (num n)
def fork (x y : X) := pair (pair tip x) y

def boxed (b : X) := fork (leaf 6) b
def pureTest (tag : Nat) (b : X) := fork (leaf 0) (fork (leaf tag) b)

def reuseProgram : Program :=
  .alt (.head (leaf 0)) (.bind (.bind (.need (.var 0)
    (.alt (.head (fork (boxed (.var 1)) (.var 0)))
      (.alt (.head (fork (pureTest 1 (.var 1)) (.var 0)))
            (.head (fork (pureTest 2 (.var 1)) (.var 0))))))))

inductive Reuse : Bits -> Prop where
  | nil : Reuse (leaf 0)
  | bang (a g : Bits) (tail : Reuse g) : Reuse (fork (boxed a) g)
  | equal (a g : Bits) (tail : Reuse g) : Reuse (fork (pureTest 1 a) g)
  | fresh (a g : Bits) (tail : Reuse g) : Reuse (fork (pureTest 2 a) g)

theorem closedReuse : Closed reuseProgram Reuse :=
  And.intro .nil (fun a g tail => And.intro (.bang a g tail)
    (And.intro (.equal a g tail) (.fresh a g tail)))

theorem reuse_iff (g : Bits) :
    Higher.Derives .free [] (ask reuseProgram g) <-> Reuse g := by
  refine Iff.intro (sound closedReuse) ?_
  intro h
  have r := groundRules reuseProgram .free (V := []) []
  induction h with
  | nil => exact r.1
  | bang a g _ ih => exact (r.2 a g ih).1
  | equal a g _ ih => exact (r.2 a g ih).2.1
  | fresh a g _ ih => exact (r.2 a g ih).2.2

end Logic.Reasoning.Specification.Indexed
