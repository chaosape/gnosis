import Logic.Reasoning.Adequacy.Quantified.Sequents
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Rules
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.CheckedRules
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Checked

/-! External transfer for signed definitions. The existing Lean compiler
checks positivity. The R conclusions concern its actual output formulas.
In particular a family step may use the explicit reusable context, never
an arbitrary linear frame. -/
namespace Logic.Reasoning.Adequacy.Quantified.Sequents
open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
variable {S : Logic.HigherOrder.Signature} {N G K : List (Ty S.arity)}
  {P R : List (List (Ty S.arity))} {h : History S N P G}
  {d : Binding.Quantified.Context S N P G}

theorem fixedPoint (body : Operator S N P G K) (ok : checkPositive body = true)
    (h : History S N P G) (args : Logic.HigherOrder.Substitution S K G) :
    holds .free h [(fill body (least body)).openArguments args] (leastAt body args) /\
    holds .free h [leastAt body args] ((fill body (least body)).openArguments args) := by
  have pos := (checkPositiveExact body).mp ok
  exact .intro ((derives_iff _ _ _ _).mpr (pos.constructor h args))
    ((derives_iff _ _ _ _).mpr (pos.unfold h args))

theorem induct (body : Operator S N P G K) (value : Binding.Formula S N P (K ++ G))
    (reuse : Binding.Quantified.Reusable d)
    (closed : holds .free (Binding.History.arguments K h)
      (d.map (Binding.Formula.substitute (captureArguments K G)) ++ [fill body value]) value)
    (args : Logic.HigherOrder.Substitution S K G) :
    holds .free h (d ++ [leastAt body args]) (value.openArguments args) :=
  (derives_iff _ _ _ _).mpr (inductionUnder body value reuse ((derives_iff _ _ _ _).mp closed) args)

def FamilyRules (b : Family.Bodies S N R P G) (a : Replacement S N R P G) :=
  forall {K} (i : Slot R K) (h : History S N P G) (args : Logic.HigherOrder.Substitution S K G),
    holds .free h [(Family.fill b a i).openArguments args] ((a i).openArguments args) /\
    holds .free h [(a i).openArguments args] ((Family.fill b a i).openArguments args) /\
    forall (v : Replacement S N R P G) (d : Binding.Quantified.Context S N P G), Binding.Quantified.Reusable d ->
      (forall {J} (j : Slot R J), holds .free (Binding.History.arguments J h)
        (d.map (Binding.Formula.substitute (captureArguments J G)) ++ [Family.fill b v j]) (v j)) ->
      holds .free h (d ++ [(a i).openArguments args]) ((v i).openArguments args)

theorem family (b : Family.Bodies S N R P G) (a : Replacement S N R P G)
    (ok : Family.compile b = some (@a)) : FamilyRules b a := by
  intro K i h args
  refine .intro ((derives_iff _ _ _ _).mpr (Family.compiledFold b a ok h i args))
    (.intro ((derives_iff _ _ _ _).mpr (Family.compiledUnfold b a ok h i args)) ?_)
  intro v d reuse steps
  exact (derives_iff _ _ _ _).mpr (Family.compiledInduction b a ok v reuse
    (fun j => (derives_iff _ _ _ _).mp (steps j)) i args)

/-- Include the exact emitted replacement in the statement. Fold and
unfold alone would not characterize what the compiler accepts. -/
theorem source_iff (e : Source.Equations S N R) (a : Replacement S N R P G) :
    Source.compile e = some (@a) <->
      Family.compile (Source.bodies e) = some (@a) /\ FamilyRules (Source.bodies e) a := by
  rw [<- Source.familyCompileAgreement]
  exact .intro (fun ok => .intro ok (family _ _ ok)) And.left

end Logic.Reasoning.Adequacy.Quantified.Sequents
