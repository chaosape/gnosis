import Logic.Reasoning.Specification.Propositional.EvidenceJoint

/-! Realize all sixteen context operations on the same generated trees.
For each projection, check the equations on every possible root and use
uniqueness of the R12 evaluator on arbitrary trees. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

private theorem sameNode {s : Kind} {c : grammar.ConstructorAt s}
    {xs ys : (i : Fin (grammar.grammar.fields c).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields c)[i]}
    (e : forall i, xs i = ys i) :
    Data.Tree.node (grammar := grammar.grammar) c xs = Data.Tree.node c ys :=
  congrArg _ (funext e)

-- Selection has two constructors and partition has three. In each case
-- the evaluator returns a child, a recursive result, nil, or a cons.
local macro "projection_cases " law:term : tactic =>
  `(tactic| (
    intro parameters constructor children
    cases constructor
    rename_i node result
    cases node <;> cases result <;> dsimp only <;> erw [($law)] <;> first
    | rfl
    | refine sameNode ?_; repeat' first
      | rfl
      | exact fun j => Fin.elim0 j
      | refine Fin.cases ?_ ?_))

theorem selectionSourceTree_satisfies :
    selectionSourceDefinition.SatisfiesEquations selectionSourceChecked.strict
      (selectionSourceDefinition.modelHelpers treeData)
      (fun _ tree => selectionSourceTree tree) := by
  projection_cases selectionSourceTree.eq_def

def selectionSourceRealization : selectionSourceDefinition.EquationRealization treeModel where
  checked := selectionSourceChecked.strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change selectionSourceTree (arguments 0) =
      selectionSourceDefinition.run selectionSourceChecked.strict
        (selectionSourceDefinition.modelHelpers treeData) parameters tree
    change arguments 0 = tree at recursiveAgree
    rw [recursiveAgree]
    exact selectionSourceDefinition.unique selectionSourceChecked.strict
      (selectionSourceDefinition.modelHelpers treeData) (fun _ t => selectionSourceTree t)
      selectionSourceTree_satisfies tree parameters

theorem selectionSelectedTree_satisfies :
    selectionSelectedDefinition.SatisfiesEquations selectionSelectedChecked.strict
      (selectionSelectedDefinition.modelHelpers treeData)
      (fun _ tree => selectionSelectedTree tree) := by
  projection_cases selectionSelectedTree.eq_def

def selectionSelectedRealization : selectionSelectedDefinition.EquationRealization treeModel where
  checked := selectionSelectedChecked.strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change selectionSelectedTree (arguments 0) =
      selectionSelectedDefinition.run selectionSelectedChecked.strict
        (selectionSelectedDefinition.modelHelpers treeData) parameters tree
    change arguments 0 = tree at recursiveAgree
    rw [recursiveAgree]
    exact selectionSelectedDefinition.unique selectionSelectedChecked.strict
      (selectionSelectedDefinition.modelHelpers treeData) (fun _ t => selectionSelectedTree t)
      selectionSelectedTree_satisfies tree parameters

theorem selectionResidualTree_satisfies :
    selectionResidualDefinition.SatisfiesEquations selectionResidualChecked.strict
      (selectionResidualDefinition.modelHelpers treeData)
      (fun _ tree => selectionResidualTree tree) := by
  projection_cases selectionResidualTree.eq_def

def selectionResidualRealization : selectionResidualDefinition.EquationRealization treeModel where
  checked := selectionResidualChecked.strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change selectionResidualTree (arguments 0) =
      selectionResidualDefinition.run selectionResidualChecked.strict
        (selectionResidualDefinition.modelHelpers treeData) parameters tree
    change arguments 0 = tree at recursiveAgree
    rw [recursiveAgree]
    exact selectionResidualDefinition.unique selectionResidualChecked.strict
      (selectionResidualDefinition.modelHelpers treeData) (fun _ t => selectionResidualTree t)
      selectionResidualTree_satisfies tree parameters

theorem partitionSourceTree_satisfies :
    partitionSourceDefinition.SatisfiesEquations partitionSourceChecked.strict
      (partitionSourceDefinition.modelHelpers treeData)
      (fun _ tree => partitionSourceTree tree) := by
  projection_cases partitionSourceTree.eq_def

def partitionSourceRealization : partitionSourceDefinition.EquationRealization treeModel where
  checked := partitionSourceChecked.strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change partitionSourceTree (arguments 0) =
      partitionSourceDefinition.run partitionSourceChecked.strict
        (partitionSourceDefinition.modelHelpers treeData) parameters tree
    change arguments 0 = tree at recursiveAgree
    rw [recursiveAgree]
    exact partitionSourceDefinition.unique partitionSourceChecked.strict
      (partitionSourceDefinition.modelHelpers treeData) (fun _ t => partitionSourceTree t)
      partitionSourceTree_satisfies tree parameters

theorem partitionLeftTree_satisfies :
    partitionLeftDefinition.SatisfiesEquations partitionLeftChecked.strict
      (partitionLeftDefinition.modelHelpers treeData)
      (fun _ tree => partitionLeftTree tree) := by
  projection_cases partitionLeftTree.eq_def

def partitionLeftRealization : partitionLeftDefinition.EquationRealization treeModel where
  checked := partitionLeftChecked.strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change partitionLeftTree (arguments 0) =
      partitionLeftDefinition.run partitionLeftChecked.strict
        (partitionLeftDefinition.modelHelpers treeData) parameters tree
    change arguments 0 = tree at recursiveAgree
    rw [recursiveAgree]
    exact partitionLeftDefinition.unique partitionLeftChecked.strict
      (partitionLeftDefinition.modelHelpers treeData) (fun _ t => partitionLeftTree t)
      partitionLeftTree_satisfies tree parameters

theorem partitionRightTree_satisfies :
    partitionRightDefinition.SatisfiesEquations partitionRightChecked.strict
      (partitionRightDefinition.modelHelpers treeData)
      (fun _ tree => partitionRightTree tree) := by
  projection_cases partitionRightTree.eq_def

def partitionRightRealization : partitionRightDefinition.EquationRealization treeModel where
  checked := partitionRightChecked.strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change partitionRightTree (arguments 0) =
      partitionRightDefinition.run partitionRightChecked.strict
        (partitionRightDefinition.modelHelpers treeData) parameters tree
    change arguments 0 = tree at recursiveAgree
    rw [recursiveAgree]
    exact partitionRightDefinition.unique partitionRightChecked.strict
      (partitionRightDefinition.modelHelpers treeData) (fun _ t => partitionRightTree t)
      partitionRightTree_satisfies tree parameters

private def evidenceRealization : (i : Fin 16) ->
    (evidenceFamilyDefinition i).EquationRealization treeModel
  | 0 => contextRealizationAt 0
  | 1 => contextRealizationAt 1
  | 2 => contextRealizationAt 2
  | 3 => contextRealizationAt 3
  | 4 => contextRealizationAt 4
  | 5 => contextRealizationAt 5
  | 6 => contextRealizationAt 6
  | 7 => contextRealizationAt 7
  | 8 => contextRealizationAt 8
  | 9 => contextRealizationAt 9
  | 10 => selectionSourceRealization
  | 11 => selectionSelectedRealization
  | 12 => selectionResidualRealization
  | 13 => partitionSourceRealization
  | 14 => partitionLeftRealization
  | 15 => partitionRightRealization
  | Fin.mk (n + 16) h => by omega

private theorem commonData : (i : Fin 16) -> (evidenceRealization i).data = treeData
  | 0 => contextRealization_data (Fin.mk 0 (by decide))
  | 1 => contextRealization_data (Fin.mk 1 (by decide))
  | 2 => contextRealization_data (Fin.mk 2 (by decide))
  | 3 => contextRealization_data (Fin.mk 3 (by decide))
  | 4 => contextRealization_data (Fin.mk 4 (by decide))
  | 5 => contextRealization_data (Fin.mk 5 (by decide))
  | 6 => contextRealization_data (Fin.mk 6 (by decide))
  | 7 => contextRealization_data (Fin.mk 7 (by decide))
  | 8 => contextRealization_data (Fin.mk 8 (by decide))
  | 9 => contextRealization_data (Fin.mk 9 (by decide))
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | Fin.mk (n + 16) h => by omega

def evidenceJoint : JointRealization evidenceFamily treeModel where
  data := treeData
  equation := evidenceRealization
  common := commonData

theorem evidenceSoundness {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {A : Form sig V}
    (proof : JointDerives evidenceFamily mode H A)
    (env : Env treeModel V) (h : Satisfies treeModel () env H) :
    Form.Forces treeModel () env A :=
  proof.soundness treeModel evidenceJoint () env h

theorem evidenceConsistency (mode : RMode) :
    Not (JointDerives evidenceFamily mode ([] : List (Form sig [])) .false) :=
  JointDerives.consistent treeModel evidenceJoint ()

end Logic.Reasoning.Specification.Propositional.PermutationTheory
