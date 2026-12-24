import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Family
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Application
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Obligations

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase Equational
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

theorem obligationsPreFixed {mode : Mode} (F : Family.System S N P) (rho : Assignment S N P)
    (proofs : Family.Obligations mode F rho) : Families.PreFixed (operator F) (formulaValuation rho) := by
  intro K i G w args g input
  have body : interpretFormula ((F.body i).instantiate rho) w args g :=
    (predicateEq (instantiation (F.body i) rho) w args g).mp input
  exact candidateSoundness (proofs i) w args (parameterAdmissible w args) g
    ((predicateEq (contextSingleton _) w args g).mpr body)

theorem invariant {mode : Mode} (F : Family.System S N P) (rho : Assignment S N P)
    (proofs : Family.Obligations mode F rho) : Families.Below (Families.least (operator F)) (formulaValuation rho) :=
  Families.induction _ (.intro rho (formulaRepresents rho)) (obligationsPreFixed F rho proofs)

/-- Reflect a family realizer into a cut-free proof of its invariant. Even
    obligations with cut are handled without invoking a cut theorem. -/
theorem reflectsInvariant {mode : Mode} (F : Family.System S N P) (rho : Assignment S N P)
    (proofs : Family.Obligations mode F rho) {K G} (i : Slot P K) (w : World S N G)
    (args : Substitution S K G) (g : Context S N G) (h : Families.least (operator F) i w args g) :
    CutFree w g (substituteFormula args (rho i)) :=
  (formulaCandidate (rho i)).reflects w args g (invariant F rho proofs i w args g h)

/-- The client consumes the invariant once and retains its entire remaining
    context. This is a continuation argument, not composition by cut. -/
theorem useInvariant {mode clientMode : Mode} (F : Family.System S N P) (rho : Assignment S N P)
    (proofs : Family.Obligations mode F rho) {K G} (i : Slot P K) (w : World S N G)
    (args : Substitution S K G) (g : Context S N G) (h : Families.least (operator F) i w args g)
    {d : Context S N K} {c : Formula S N K} (client : Derives clientMode (parameterWorld K) (rho i :: d) c) :
    CutFree w (g ++ substituteContext args d) (substituteFormula args c) := by
  apply (formulaCandidate c).reflects
  apply candidateSoundness client w args (parameterAdmissible w args)
  exact @tensorIntro S N K G (interpretFormula (rho i)) (context d) (formulaCandidate _).natural
    (contextNatural d) w args g _ (invariant F rho proofs i w args g h) (contextMember d w args)

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
