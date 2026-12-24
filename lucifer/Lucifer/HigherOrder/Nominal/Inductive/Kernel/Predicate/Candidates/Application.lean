import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Substitution
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Cut

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase Equational
variable {S : Signature} {N : List (Ty S.arity)}

/-- Formal arguments can be instantiated in any shared world. -/
theorem parameterAdmissible {K G} (w : World S N G) (args : Substitution S K G) :
    Admissible (parameterWorld K) w args := .intro (instantiateWorld w args) (instantiateWorldTerms w args)

/-- A proof in the formal parameter world acts on candidates in every legal
    instance. The proof may contain cut; no cut theorem is invoked. -/
theorem proofIncluded {mode : Mode} {K} {a b : Formula S N K}
    (p : Derives mode (parameterWorld K) [a] b) : Phase.Included (interpretFormula a) (interpretFormula b) := by
  intro G w args g h
  exact candidateSoundness p w args (parameterAdmissible w args) g
    ((predicateEq (contextSingleton a) w args g).mpr h)

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
