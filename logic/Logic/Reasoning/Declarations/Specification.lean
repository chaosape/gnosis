import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Family
import Logic.Reasoning.Declarations.Checking

/-! The non-kernel bridge for existing positive specification definitions.

The R declaration kernel above does not import this module.  Recursive
specification definitions retain their established dependent syntax and
positivity check.  This adapter exposes that same check and compilation
result; it does not copy templates into R, turn them into axioms, or admit
new recursion. -/

namespace Logic.Reasoning.Declarations

variable {S : Logic.HigherOrder.Signature}
variable {N : List (Logic.HigherOrder.Ty S.arity)}
variable {R : List (List (Logic.HigherOrder.Ty S.arity))}

/-- Use the existing source positivity check without changing its meaning. -/
def admitsExistingSpecification
    (equations : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Equations
      S N R) : Bool :=
  Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.check
    equations

theorem admitsExistingSpecification_iff
    (equations : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Equations
      S N R) :
    admitsExistingSpecification equations = true <->
      Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.check
        equations = true := by
  rfl

/-- Compile an existing positive block only when its own checker succeeds. -/
def compileExistingSpecification
    {P : List (List (Logic.HigherOrder.Ty S.arity))}
    {G : List (Logic.HigherOrder.Ty S.arity)}
    (equations : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Equations
      S N R) :
    Option (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement S N R P G) :=
  Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.compile
    equations

theorem compileExistingSpecification_isSome
    {P : List (List (Logic.HigherOrder.Ty S.arity))}
    {G : List (Logic.HigherOrder.Ty S.arity)}
    (equations : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Equations
      S N R) :
    (compileExistingSpecification (P := P) (G := G) equations).isSome =
      admitsExistingSpecification equations := by
  exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.compileSuccess
    (P := P) (G := G) equations

/-- An already admitted positive family is accepted by the unchanged check. -/
theorem existingSystem_accepted
    (system : Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.System S N R) :
    admitsExistingSpecification system.body = true :=
  Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.systemAccepted
    system

end Logic.Reasoning.Declarations
