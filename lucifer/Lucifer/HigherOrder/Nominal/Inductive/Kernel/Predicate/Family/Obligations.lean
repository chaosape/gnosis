import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Derivation

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Kernel-checkable invariant obligations for a simultaneous definition.
    Each premise has exactly one unfolded body as its linear assumption. -/
def Obligations (mode : Mode) (F : System S N P) (invariants : Assignment S N P) : Prop :=
  forall {K} (i : Slot P K), Derives mode (parameterWorld K) [(F.body i).instantiate invariants] (invariants i)


end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
