import Logic.Reasoning.Declarations.ListFunctionsExamples

/-! Explicit rejection examples for the recursive-definition checker. A
checked definition has one equation for every constructor and one structural
child occurrence for every recursive call. These examples show why partial
tables, conflicting clauses, and unchanged recursive arguments cannot be
passed to it. -/

namespace Logic.Reasoning.ListRecursionExamples

open Logic.Reasoning

/-- A deliberately partial clause table: only the nil length equation is
present. -/
def partialLengthEquation :
    (constructor : description.ConstructorAt ValueSort.list) ->
      Option (Equation description Symbol.length ValueSort.list
        lengthPlan constructor)
  | Subtype.mk .listNil _ => some lengthNilEquation
  | Subtype.mk .listCons _ => none

theorem partial_length_misses_cons :
    partialLengthEquation consConstructor = none := rfl

/-- A partial table cannot cover every constructor. -/
theorem missing_length_case_rejected :
    (forall constructor : description.ConstructorAt ValueSort.list,
      (partialLengthEquation constructor).isSome) -> False := by
  intro complete
  have present := complete consConstructor
  simp [partialLengthEquation, consConstructor] at present

/-- Every accepted equation table assigns exactly one equation to each
constructor. Thus two presentations of the same constructor cannot carry
conflicting clauses. -/
theorem accepted_equations_have_no_conflicting_duplicates
    (definition : FunctionDefinition description)
    (left right : description.ConstructorAt definition.recursiveSort)
    (sameConstructor : left.val = right.val) :
    HEq (definition.equation left) (definition.equation right) := by
  have same : left = right := Subtype.ext sameConstructor
  rw [same]

/-- Replacing append's structural child tail by the unchanged static
parameter cannot supply the direct-child evidence required for a self call. -/
theorem append_unchanged_input_rejected :
    (appendDefinition.DirectChild consConstructor consParameter) -> False := by
  intro child
  cases child with
  | mk index sameSort termEq =>
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          cases sameSort
      | succ older =>
          cases older with
          | zero =>
              have variables := Term.var_injective termEq
              simp [consParameterEntry, Var.under, Var.indexed,
                Var.inPrefix] at variables
              exact Var.weaken_ne_head
                (Var.head (V := []) ValueSort.list)
                (Var.tail_injective ValueSort.number variables)
          | succ impossible =>
              have lengthTwo :
                  (description.grammar.fields consConstructor).length = 2 := rfl
              omega

/-- Two helper definitions with accepted checked evidence cannot call each
other and both decrease a shared rank. This is the reusable cycle check;
the arguments are the only way the checker can accept the two calls. -/
theorem helper_cycle_rejected
    {rank : signature.Function -> Nat}
    {first second : FunctionDefinition description}
    (firstChecked : CheckedDefinition rank first)
    (secondChecked : CheckedDefinition rank second)
    (constructor : description.ConstructorAt first.recursiveSort)
    (otherConstructor : description.ConstructorAt second.recursiveSort)
    (callsOther : FunctionDefinition.TermOccurs second.function
      (first.equation constructor).right)
    (callsFirst : FunctionDefinition.TermOccurs first.function
      (second.equation otherConstructor).right)
    (different : (second.function = first.function) -> False)
    (otherDifferent : (first.function = second.function) -> False) :
    False :=
  CheckedDefinition.no_helper_cycle firstChecked secondChecked constructor
    otherConstructor callsOther callsFirst different otherDifferent

end Logic.Reasoning.ListRecursionExamples
