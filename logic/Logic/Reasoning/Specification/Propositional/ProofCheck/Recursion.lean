import Logic.Reasoning.Specification.Propositional.ProofCheck.Syntax
import Logic.Reasoning.Declarations.RecursionTheory

/-! R12 definitions for the local T04 proof checker.  The definitions are
ordinary terminating functions. The binary height equation uses `labelMax`,
which has its own checked recursive definition. -/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

theorem index_zero_of_length_one {n : Nat} (h : n = 1) (index : Fin n) :
    index.val = 0 := by
  have bound : index.val < 1 := Nat.lt_of_lt_of_eq index.isLt h
  omega

theorem parameter_zero {sort : SortCode} (parameter : Fin [sort].length) :
    parameter.val = 0 :=
  index_zero_of_length_one rfl parameter

def verdictNotPlan : ArgumentPlan (signature := signature) (Fn.op .verdictNot) SortCode.verdict where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def verdictAndPlan : ArgumentPlan (signature := signature) (Fn.op .verdictAnd) SortCode.verdict where
  parameterSorts := [SortCode.verdict]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have lengthTwo : (signature.functionArguments (Fn.op .verdictAnd)).length = 2 := rfl
    have bound : index.val < 2 := Nat.lt_of_lt_of_eq index.isLt lengthTwo
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      have zero : index.val = 0 := by omega
      exact zero
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [SortCode.verdict].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    have indexEq : index = Fin.mk 1 (by decide) := Fin.ext one
    subst index
    rfl
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [SortCode.verdict].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [SortCode.verdict].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

def labelIsZeroPlan : ArgumentPlan (signature := signature) (Fn.op .labelIsZero) SortCode.label where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def labelPredPlan : ArgumentPlan (signature := signature) (Fn.op .labelPred) SortCode.label where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def labelEqualPlan : ArgumentPlan (signature := signature) (Fn.op .labelEqual) SortCode.label where
  parameterSorts := [SortCode.label]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have lengthTwo : (signature.functionArguments (Fn.op .labelEqual)).length = 2 := rfl
    have bound : index.val < 2 := Nat.lt_of_lt_of_eq index.isLt lengthTwo
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      have zero : index.val = 0 := by omega
      exact zero
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    have indexEq : index = Fin.mk 1 (by decide) := Fin.ext one
    subst index
    rfl
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

def labelAddPlan : ArgumentPlan (signature := signature) (Fn.op .labelAdd) SortCode.label where
  parameterSorts := [SortCode.label]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have lengthTwo : (signature.functionArguments (Fn.op .labelAdd)).length = 2 := rfl
    have bound : index.val < 2 := Nat.lt_of_lt_of_eq index.isLt lengthTwo
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      have zero : index.val = 0 := by omega
      exact zero
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    have indexEq : index = Fin.mk 1 (by decide) := Fin.ext one
    subst index
    rfl
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

def labelMaxPlan : ArgumentPlan (signature := signature) (Fn.op .labelMax) SortCode.label where
  parameterSorts := [SortCode.label]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have lengthTwo : (signature.functionArguments (Fn.op .labelMax)).length = 2 := rfl
    have bound : index.val < 2 := Nat.lt_of_lt_of_eq index.isLt lengthTwo
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      have zero : index.val = 0 := by omega
      exact zero
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    have indexEq : index = Fin.mk 1 (by decide) := Fin.ext one
    subst index
    rfl
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [SortCode.label].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

def modeTagPlan : ArgumentPlan (signature := signature) (Fn.op .modeTag) SortCode.mode where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def modeEqualPlan : ArgumentPlan (signature := signature)
    (Fn.op .modeEqual) SortCode.mode where
  parameterSorts := [SortCode.mode]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have lengthTwo : (signature.functionArguments (Fn.op .modeEqual)).length = 2 := rfl
    have bound : index.val < 2 := Nat.lt_of_lt_of_eq index.isLt lengthTwo
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      have zero : index.val = 0 := by omega
      exact zero
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [SortCode.mode].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    have indexEq : index = Fin.mk 1 (by decide) := Fin.ext one
    subst index
    rfl
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [SortCode.mode].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [SortCode.mode].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

def formulaTagPlan : ArgumentPlan (signature := signature) (Fn.op .formulaTag) SortCode.formula where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def formulaDataPlan : ArgumentPlan (signature := signature) (Fn.op .formulaData) SortCode.formula where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def formulaLeftPlan : ArgumentPlan (signature := signature) (Fn.op .formulaLeft) SortCode.formula where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def formulaRightPlan : ArgumentPlan (signature := signature) (Fn.op .formulaRight) SortCode.formula where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def formulaEqualPlan : ArgumentPlan (signature := signature) (Fn.op .formulaEqual) SortCode.formula where
  parameterSorts := [SortCode.formula]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have lengthTwo : (signature.functionArguments (Fn.op .formulaEqual)).length = 2 := rfl
    have bound : index.val < 2 := Nat.lt_of_lt_of_eq index.isLt lengthTwo
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      have zero : index.val = 0 := by omega
      exact zero
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [SortCode.formula].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    have indexEq : index = Fin.mk 1 (by decide) := Fin.ext one
    subst index
    rfl
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [SortCode.formula].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [SortCode.formula].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

def formulaBodyPlan : ArgumentPlan (signature := signature) (Fn.op .formulaBody) SortCode.formula where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def contextTagPlan : ArgumentPlan (signature := signature) (Fn.op .contextTag) SortCode.context where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def contextHeadPlan : ArgumentPlan (signature := signature) (Fn.op .contextHead) SortCode.context where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def contextTailPlan : ArgumentPlan (signature := signature) (Fn.op .contextTail) SortCode.context where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def contextEqualPlan : ArgumentPlan (signature := signature) (Fn.op .contextEqual) SortCode.context where
  parameterSorts := [SortCode.context]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have lengthTwo : (signature.functionArguments (Fn.op .contextEqual)).length = 2 := rfl
    have bound : index.val < 2 := Nat.lt_of_lt_of_eq index.isLt lengthTwo
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      have zero : index.val = 0 := by omega
      exact zero
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [SortCode.context].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    have indexEq : index = Fin.mk 1 (by decide) := Fin.ext one
    subst index
    rfl
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [SortCode.context].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [SortCode.context].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

def contextAppendPlan : ArgumentPlan (signature := signature) (Fn.op .contextAppend) SortCode.context where
  parameterSorts := [SortCode.context]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have lengthTwo : (signature.functionArguments (Fn.op .contextAppend)).length = 2 := rfl
    have bound : index.val < 2 := Nat.lt_of_lt_of_eq index.isLt lengthTwo
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      have zero : index.val = 0 := by omega
      exact zero
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [SortCode.context].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    have indexEq : index = Fin.mk 1 (by decide) := Fin.ext one
    subst index
    rfl
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [SortCode.context].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [SortCode.context].length) := by
      apply Fin.ext
      exact parameter_zero parameter
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

def witnessSourcePlan : ArgumentPlan (signature := signature) (Fn.op .witnessSource) SortCode.witness where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def witnessTargetPlan : ArgumentPlan (signature := signature) (Fn.op .witnessTarget) SortCode.witness where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def witnessCheckPlan : ArgumentPlan (signature := signature) (Fn.op .witnessCheck) SortCode.witness where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def proofCheckPlan : ArgumentPlan (signature := signature) (Fn.op .proofCheck) SortCode.proof where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def proofModePlan : ArgumentPlan (signature := signature)
    (Fn.op .proofMode) SortCode.proof where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def proofContextPlan : ArgumentPlan (signature := signature)
    (Fn.op .proofContext) SortCode.proof where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def proofFormulaPlan : ArgumentPlan (signature := signature)
    (Fn.op .proofFormula) SortCode.proof where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter

def proofHeightPlan : ArgumentPlan (signature := signature) (Fn.op .proofHeight) SortCode.proof where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := by decide
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    exact index_zero_of_length_one rfl index
  role_sorted := by intro index parameter selected; nomatch parameter
  parameterArgument := fun parameter => nomatch parameter
  role_parameter := fun parameter => nomatch parameter
  role_injective := fun left right parameter leftRole rightRole =>
    nomatch parameter
