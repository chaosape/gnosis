import Logic.Reasoning.Declarations.RecursionExamples
import Logic.Reasoning.Declarations.RecursionSoundness

/-! A termination certificate alone cannot justify adjoining a definition
to a generated-data theory. The proposed constant-zero function below
tries to reuse the *constructor* symbol successor as its head. -/

namespace Logic.Reasoning

namespace RecursionExamples.ConstructorClash

abbrev plan : ArgumentPlan (signature := signature) Symbol.successor ValueSort.number where
  parameterSorts := []
  recursiveArgument := (0 : Fin 1)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := fun i _ => (by match (i : Fin 1) with | Fin.mk 0 _ => rfl)
  role_sorted := fun _ i => nomatch i
  parameterArgument := fun i => nomatch i
  role_parameter := fun i => nomatch i
  role_injective := fun _ _ i => nomatch i

def clash : FunctionDefinition description where
  function := .successor
  recursiveSort := .number
  plan := plan
  equation := fun _ => { right := Term.apply (signature := signature) .zero (fun i => nomatch i) }

/-- This definition has no recursive calls. Even the helper rank decreases. -/
def terminates : CheckedDefinition functionId clash where
  strict := by
    constructor
    intro c
    refine .other (by intro h; cases h) _ ?_
    exact fun i => nomatch i
  ordered := by
    intro c
    refine .other (sort := ValueSort.number) (by intro h; cases h) (by decide) _ ?_
    exact fun i => nomatch i

theorem fails_disjoint_head : Not clash.DisjointHead := fun fresh => fresh .successor rfl

theorem addition_disjoint : additionDefinition.DisjointHead := by
  intro c eq
  cases c <;> cases eq

private theorem separate {M : KripkeModel ValueSort signature}
    (d : DataRealization description M)
    (args : (i : Fin (signature.functionArguments .successor).length) ->
      M.Carrier (signature.functionArguments .successor)[i])
    (empty : (i : Fin (signature.functionArguments .zero).length) ->
      M.Carrier (signature.functionArguments .zero)[i]) :
    M.functionInterpretation .successor args = M.functionInterpretation .zero empty -> False := by
  intro eq
  have nodes := (d.constructor_agrees .successor args).symm.trans
    ((congrArg (d.carrierEquiv .number).toFun eq).trans (d.constructor_agrees .zero empty))
  have tags := congrArg (Data.Tree.tag description.grammar) nodes
  exact Nat.noConfusion tags

/-- The equation for zero would identify two different constructor tags.
Thus there is no realization usable at even one world. -/
theorem no_realization {M : KripkeModel ValueSort signature} (world : M.frame.World)
    (r : clash.EquationRealization M) : False := by
  have h := clash.forces_equationBody r zeroConstructor
    (fun i => nomatch i) (fun _ x => nomatch x) world
  exact separate r.data _ _ h

end RecursionExamples.ConstructorClash
end Logic.Reasoning
