import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.CutFree
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.FixedPoint
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Family

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
open Inductive.Kernel.Predicate (Slot Template)
open Quantified.Induction
variable {S : Signature} {N : List (Ty S.arity)} {R P G K}

namespace Model
variable (M : Model S N)

theorem allArgumentsUnit (h : History S N P G) (K : List (Ty S.arity)) (a : Formula S N P (K ++ G))
    (closed : (M.fiber (Binding.History.arguments K h)).le (M.fiber (Binding.History.arguments K h)).unit
      (M.toBase.interp (Binding.History.arguments K h) a)) :
    (M.fiber h).le (M.fiber h).unit (M.toBase.interp h (allArguments K a)) := by
  induction K with
  | nil => exact closed
  | cons s K ih =>
    apply ih (.all s a)
    apply (M.allAdj (Binding.History.arguments K h) s _ _).mp
    rw [(M.toBase.termWeakening _ s).unit]
    exact closed

theorem bundleUnit (h : History S N P G) (R : List (List (Ty S.arity)))
    (a : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G)
    (closed : forall {K} (i : Slot R K), (M.fiber h).le (M.fiber h).unit (M.toBase.interp h (a i))) :
    (M.fiber h).le (M.fiber h).unit (M.toBase.interp h (Family.bundle R a)) := by
  induction R with
  | nil => rw [Family.bundle, Base.interp, M.top]; exact (M.fiber h).leTop _
  | cons K R ih => exact ((M.fiber h).glb _ _ _).mpr (.intro (closed .here) (ih (fun i => a (.there i)) (fun i => closed (.there i))))

/-- These are semantic closure obligations in one model, not assumptions that
    the obligations hold in every model or have object proofs. -/
def FamilyClosed (h : History S N P G) (b : Family.Bodies S N R P G) (v : Replacement S N R P G) : Prop :=
  forall {K} (i : Slot R K), (M.fiber (Binding.History.arguments K h)).le
    (M.toBase.interp (Binding.History.arguments K h) (Family.fill b v i))
    (M.toBase.interp (Binding.History.arguments K h) (v i))

theorem familyObligation (h : History S N P G) (b : Family.Bodies S N R P G) (v : Replacement S N R P G)
    (closed : M.FamilyClosed h b v) :
    (M.fiber h).le (M.fiber h).unit (M.toBase.interp h (.bang (Family.obligation b v))) := by
  apply (M.fiber h).trans (M.fiber h).boxUnit
  apply (M.fiber h).boxMono
  apply M.bundleUnit
  intro J j
  apply M.allArgumentsUnit
  apply ((M.fiber (Binding.History.arguments J h)).residual _ _ _).mp
  rw [(M.fiber (Binding.History.arguments J h)).comm, (M.fiber (Binding.History.arguments J h)).leftId]
  exact closed j

/-- Leastness among formula-denoted invariant families in each algebraic
    model. No assertion about arbitrary external powerset invariants is made. -/
theorem familyLeast (h : History S N P G) (b : Family.Bodies S N R P G) (v : Replacement S N R P G)
    (closed : M.FamilyClosed h b v) (i : Slot R K) (args : Substitution S K G) :
    (M.fiber h).le (M.toBase.interp h (Family.leastAt b i args)) (M.toBase.interp h ((v i).openArguments args)) := by
  have valid := soundness (Family.eliminateWithStep (h := h) b v i args) M
  unfold Base.Valid at valid
  rw [Base.context, Base.singleton] at valid
  have seed := (M.fiber h).monoLeft (M.familyObligation h b v closed) (M.toBase.interp h (Family.leastAt b i args))
  rw [(M.fiber h).leftId] at seed
  exact (M.fiber h).trans seed valid

theorem familyFixed (h : History S N P G) (b : Family.Bodies S N R P G) (positive : Family.Positive b)
    (i : Slot R K) (args : Substitution S K G) :
    M.toBase.interp h (Family.leastAt b i args) = M.toBase.interp h ((Family.fill b (Family.least b) i).openArguments args) := by
  have fold := soundness (Family.Positive.constructor positive h i args) M
  have unfold := soundness (Family.Positive.unfold positive h i args) M
  unfold Base.Valid at fold unfold
  rw [Base.singleton] at fold unfold
  exact (M.fiber h).antisymm unfold fold
end Model

/-- Algebraic completeness applies to source specifications after their total
    deep elaboration. Positivity is checked separately before granting the
    recursive definition its fold/unfold rules. -/
theorem sourceCompleteness (e : Source.Equations S N R) (h : History S N P G)
    (g : List (Template S N R G)) (c : Template S N R G) :
    Valid h (Source.specificationContext e g) (Source.specification e c) <->
      CutFree h (Source.specificationContext e g) (Source.specification e c) := valid_iff_cutFree

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
