import Logic.Reasoning.Specification.Propositional.ProofCheck.Realization
import Logic.Reasoning.Declarations.JointRecursion

/-! The finite family of checked operations used by the local proof checker.

The family contains all 28 T04 operations, including the checked maximum
definition. This is the finite index intended by the joint-definition
metatheory; no universe of possible operations remains unrestricted. -/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

def operationAt : Fin 28 -> Operation
  | Fin.mk (0) _ => .verdictNot
  | Fin.mk (1) _ => .verdictAnd
  | Fin.mk (2) _ => .labelIsZero
  | Fin.mk (3) _ => .labelPred
  | Fin.mk (4) _ => .labelEqual
  | Fin.mk (5) _ => .labelAdd
  | Fin.mk (6) _ => .labelMax
  | Fin.mk (7) _ => .modeTag
  | Fin.mk (8) _ => .modeEqual
  | Fin.mk (9) _ => .formulaTag
  | Fin.mk (10) _ => .formulaData
  | Fin.mk (11) _ => .formulaLeft
  | Fin.mk (12) _ => .formulaRight
  | Fin.mk (13) _ => .formulaBody
  | Fin.mk (14) _ => .formulaEqual
  | Fin.mk (15) _ => .contextTag
  | Fin.mk (16) _ => .contextHead
  | Fin.mk (17) _ => .contextTail
  | Fin.mk (18) _ => .contextEqual
  | Fin.mk (19) _ => .contextAppend
  | Fin.mk (20) _ => .witnessSource
  | Fin.mk (21) _ => .witnessTarget
  | Fin.mk (22) _ => .witnessCheck
  | Fin.mk (23) _ => .proofMode
  | Fin.mk (24) _ => .proofContext
  | Fin.mk (25) _ => .proofFormula
  | Fin.mk (26) _ => .proofCheck
  | Fin.mk (27) _ => .proofHeight
  | Fin.mk (n + 28) bound => by omega

theorem operationAt_index : forall index,
    Operation.index (operationAt index) = index := by
  decide

theorem operationAt_injective : Function.Injective operationAt := by
  intro left right equal
  have indexes := congrArg Operation.index equal
  rw [operationAt_index, operationAt_index] at indexes
  exact indexes

theorem operationAt_rank : forall index,
    definitionRank (Fn.op (operationAt index)) <= 6 := by
  decide

def entryAt (index : Fin 28) : OperationEntry (operationAt index) :=
  let hnone : operationEntry (operationAt index) = none -> False := by
    cases operationAt index <;> simp [operationEntry]
  match equality : operationEntry (operationAt index) with
  | some entry => entry
  | none => False.elim (hnone equality)

theorem entryAt_equation (index : Fin 28) :
    operationEntry (operationAt index) = some (entryAt index) := by
  unfold entryAt
  split
  next entry equality => exact equality
  next equality =>
      have hnone : operationEntry (operationAt index) = none -> False := by
        cases operationAt index <;> simp [operationEntry]
      exact False.elim (hnone equality)

def proofCheckerFamily : DefinitionFamily description definitionRank where
  size := 28
  definition := fun index => (entryAt index).definition
  checked := fun index => (entryAt index).checked
  disjoint := by
    intro index constructor equal
    have contradiction :
        (Fn.op (operationAt index) : Fn) = Fn.ctor constructor :=
      (entryAt index).same.symm.trans equal
    cases contradiction
  distinct := by
    intro left right equal
    have operationEqual : operationAt left = operationAt right := by
      apply Fn.op.inj
      exact (entryAt left).same.symm.trans
        (equal.trans (entryAt right).same)
    exact operationAt_injective operationEqual

def proofCheckerJoint : JointRealization proofCheckerFamily checkerModel where
  data := checkerData
  equation := fun index =>
    checkerEntryRealization (operationAt index) (entryAt index)
      (entryAt_equation index) (operationAt_rank index)
  common := by
    intro index
    rfl

theorem checkerJointSoundness {mode : RMode} {V : List SortCode}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : JointDerives proofCheckerFamily mode H formula) :
    forall (world : checkerModel.frame.World) (environment : Env checkerModel V),
      Satisfies checkerModel world environment H ->
        Form.Forces checkerModel world environment formula :=
  fun world environment satisfied =>
    JointDerives.soundness proof checkerModel proofCheckerJoint
      world environment satisfied

theorem checkerJointCutElimination {V : List SortCode}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : JointDerives proofCheckerFamily .full H formula) :
    JointDerives proofCheckerFamily .free H formula :=
  JointDerives.eliminateCuts proof

theorem checkerJointConsistency {mode : RMode}
    (proof : JointDerives proofCheckerFamily mode
      ([] : List (Form signature [])) (.false (V := []))) : False :=
  JointDerives.consistent checkerModel proofCheckerJoint () proof

end Logic.Reasoning.Specification.Propositional.ProofCheck
