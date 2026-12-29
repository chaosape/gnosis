import Logic.Reasoning.Adequacy.Quantified.Sequents
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Soundness
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.CutFree

/-! External corollaries of quantified correspondence. None of these
theorems is used to reconstruct a proof or prove correspondence. -/
namespace Logic.Reasoning.Adequacy.Quantified.Sequents
open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified

variable {S : Logic.HigherOrder.Signature} {N G : List (Ty S.arity)}
  {P : List (List (Ty S.arity))} {h : History S N P G}
  {g d : Binding.Quantified.Context S N P G} {a c : Binding.Formula S N P G}
  {m : Logic.Mode}

theorem cutFree_iff : holds .full h g c <-> holds .free h g c :=
  (derives_iff .full h g c).trans (provableIffCutFree.trans (derives_iff .free h g c).symm)

theorem splice (producer : holds .free h g a) (consumer : holds .free h (a :: d) c) :
    holds .free h (g ++ d) c :=
  (derives_iff _ _ _ _).mpr (cutAdmissible ((derives_iff _ _ _ _).mp producer)
    ((derives_iff _ _ _ _).mp consumer))

theorem resourceSound (p : holds m h g c) : Binding.Quantified.Valid h g c :=
  Binding.Quantified.soundness ((derives_iff m h g c).mp p)

theorem algebraic_iff : holds m h g c <-> Algebraic.Valid h g c := by
  cases m with
  | full => exact (derives_iff .full h g c).trans Algebraic.valid_iff_provable.symm
  | free => exact (derives_iff .free h g c).trans Algebraic.valid_iff_cutFree.symm

end Logic.Reasoning.Adequacy.Quantified.Sequents
