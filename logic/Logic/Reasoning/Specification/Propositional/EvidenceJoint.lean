import Logic.Reasoning.Specification.Propositional.ContextJoint
import Logic.Reasoning.Specification.Propositional.EvidenceRecursion

/-! A finite extension of the checked context family by the six definitions
for selection and partition projections. The original ten indices are kept
unchanged, so all T03.4 theorems transport without reindexing. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

def contextIndexToEvidence (index : contextFamily.Index) : Fin 16 :=
  Fin.mk index.val (by
    have bound : index.val < 10 := index.isLt
    omega)

def evidenceFamilyDefinition (index : Fin 16) : FunctionDefinition grammar :=
  if old : index.val < 10 then
    contextFamily.definition (Fin.mk index.val old)
  else if index.val = 10 then
    selectionSourceDefinition
  else if index.val = 11 then
    selectionSelectedDefinition
  else if index.val = 12 then
    selectionResidualDefinition
  else if index.val = 13 then
    partitionSourceDefinition
  else if index.val = 14 then
    partitionLeftDefinition
  else
    partitionRightDefinition

theorem evidenceFamilyDefinition_context (index : contextFamily.Index) :
    evidenceFamilyDefinition (contextIndexToEvidence index) =
      contextFamily.definition index := by
  have old : index.val < 10 := index.isLt
  simp [evidenceFamilyDefinition, contextIndexToEvidence, old]

private theorem contextFunction_identifier_lt (index : contextFamily.Index) :
    identifier (contextFamily.definition index).function < 22 := by
  change identifier (contextFamilyDefinition index).function < 22
  have bound : index.val < 10 := index.isLt
  have cases : index.val = 0 \/ index.val = 1 \/ index.val = 2 \/
      index.val = 3 \/ index.val = 4 \/ index.val = 5 \/ index.val = 6 \/
      index.val = 7 \/ index.val = 8 \/ index.val = 9 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h <;>
    simp_all [contextFamilyDefinition, oldFamilyIndex, permutationFamily,
      entryDefinition, entryOfIndex, identifier, appendDefinition,
      lengthDefinition]

private theorem contextFunction_ne {index : contextFamily.Index} {function : Fn}
    (large : 22 <= identifier function) :
    (contextFamily.definition index).function = function -> False := by
  intro equal
  have small := contextFunction_identifier_lt index
  have identified := congrArg identifier equal
  omega

private theorem selectionSource_disjoint (node : Node) :
    (selectionSourceDefinition.function = Fn.inl node) -> False := by
  intro equal
  cases equal

private theorem selectionSelected_disjoint (node : Node) :
    (selectionSelectedDefinition.function = Fn.inl node) -> False := by
  intro equal
  cases equal

private theorem selectionResidual_disjoint (node : Node) :
    (selectionResidualDefinition.function = Fn.inl node) -> False := by
  intro equal
  cases equal

private theorem partitionSource_disjoint (node : Node) :
    (partitionSourceDefinition.function = Fn.inl node) -> False := by
  intro equal
  cases equal

private theorem partitionLeft_disjoint (node : Node) :
    (partitionLeftDefinition.function = Fn.inl node) -> False := by
  intro equal
  cases equal

private theorem partitionRight_disjoint (node : Node) :
    (partitionRightDefinition.function = Fn.inl node) -> False := by
  intro equal
  cases equal

def evidenceFamily : DefinitionFamily grammar rank where
  size := 16
  definition := evidenceFamilyDefinition
  checked := by
    intro index
    unfold evidenceFamilyDefinition
    split
    next old => exact contextFamily.checked (Fin.mk index.val old)
    next notOld =>
      split
      next source => exact selectionSourceChecked
      next notSource =>
        split
        next selected => exact selectionSelectedChecked
        next notSelected =>
          split
          next residual => exact selectionResidualChecked
          next notResidual =>
            split
            next partSource => exact partitionSourceChecked
            next notPartSource =>
              split
              next partLeft => exact partitionLeftChecked
              next notPartLeft => exact partitionRightChecked
  disjoint := by
    intro index constructor
    unfold evidenceFamilyDefinition
    split
    next old => exact contextFamily.disjoint (Fin.mk index.val old) constructor
    next notOld =>
      split
      next source => exact selectionSource_disjoint constructor
      next notSource =>
        split
        next selected => exact selectionSelected_disjoint constructor
        next notSelected =>
          split
          next residual => exact selectionResidual_disjoint constructor
          next notResidual =>
            split
            next partSource => exact partitionSource_disjoint constructor
            next notPartSource =>
              split
              next partLeft => exact partitionLeft_disjoint constructor
              next notPartLeft => exact partitionRight_disjoint constructor
  distinct := by
    intro left right sameFunction
    by_cases leftOld : left.val < 10
    case pos =>
      let leftIndex : contextFamily.Index :=
        { val := left.val, isLt := leftOld }
      have leftDefinition : evidenceFamilyDefinition left =
          contextFamily.definition leftIndex := by
        simp [evidenceFamilyDefinition, leftIndex, leftOld]
      by_cases rightOld : right.val < 10
      case pos =>
        let rightIndex : contextFamily.Index :=
          { val := right.val, isLt := rightOld }
        have rightDefinition : evidenceFamilyDefinition right =
            contextFamily.definition rightIndex := by
          simp [evidenceFamilyDefinition, rightIndex, rightOld]
        rw [leftDefinition, rightDefinition] at sameFunction
        have indices := contextFamily.distinct sameFunction
        exact Fin.ext (by simpa [leftIndex, rightIndex] using congrArg Fin.val indices)
      case neg =>
        have rightCases : right.val = 10 \/ right.val = 11 \/
            right.val = 12 \/ right.val = 13 \/ right.val = 14 \/
            right.val = 15 := by omega
        rcases rightCases with h | h | h | h | h | h
        all_goals
          rw [leftDefinition] at sameFunction
          have large : 22 <= identifier (evidenceFamilyDefinition right).function := by
            simp [evidenceFamilyDefinition, h, identifier, selectionSourceDefinition, selectionSelectedDefinition, selectionResidualDefinition, partitionSourceDefinition, partitionLeftDefinition, partitionRightDefinition]
          have small := contextFunction_identifier_lt leftIndex
          have identified := congrArg identifier sameFunction
          omega
    case neg =>
      have leftCases : left.val = 10 \/ left.val = 11 \/
          left.val = 12 \/ left.val = 13 \/ left.val = 14 \/
          left.val = 15 := by omega
      by_cases rightOld : right.val < 10
      case pos =>
        let rightIndex : contextFamily.Index :=
          { val := right.val, isLt := rightOld }
        have rightDefinition : evidenceFamilyDefinition right =
            contextFamily.definition rightIndex := by
          simp [evidenceFamilyDefinition, rightIndex, rightOld]
        rcases leftCases with h | h | h | h | h | h
        all_goals
          rw [rightDefinition] at sameFunction
          have large : 22 <= identifier (evidenceFamilyDefinition left).function := by
            simp [evidenceFamilyDefinition, h, identifier, selectionSourceDefinition, selectionSelectedDefinition, selectionResidualDefinition, partitionSourceDefinition, partitionLeftDefinition, partitionRightDefinition]
          have small := contextFunction_identifier_lt rightIndex
          have identified := congrArg identifier sameFunction
          omega
      case neg =>
        have rightCases : right.val = 10 \/ right.val = 11 \/
            right.val = 12 \/ right.val = 13 \/ right.val = 14 \/
            right.val = 15 := by omega
        rcases leftCases with hl | hl | hl | hl | hl | hl <;>
          rcases rightCases with hr | hr | hr | hr | hr | hr
        all_goals
          have identified := congrArg identifier sameFunction
          first
          | (apply Fin.ext; omega)
          | (simp_all [evidenceFamilyDefinition,
              selectionSourceDefinition, selectionSelectedDefinition,
              selectionResidualDefinition, partitionSourceDefinition,
              partitionLeftDefinition, partitionRightDefinition])

theorem evidenceFamily_old (index : contextFamily.Index) :
    evidenceFamily.definition (contextIndexToEvidence index) =
      contextFamily.definition index :=
  evidenceFamilyDefinition_context index

/-- Transport every proved R theorem over the checked context family into the
family that also contains the selection and partition projections. -/
theorem liftContextJoint {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {formula : Form sig V}
    (proof : JointDerives contextFamily mode H formula) :
    JointDerives evidenceFamily mode H formula :=
  JointDerives.mapFamily (source := contextFamily) (target := evidenceFamily)
    contextIndexToEvidence evidenceFamily_old proof

end Logic.Reasoning.Specification.Propositional.PermutationTheory
