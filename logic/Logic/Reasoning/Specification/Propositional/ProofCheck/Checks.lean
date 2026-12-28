import Logic.Reasoning.Specification.Propositional.ProofCheck.Laws

/-! Internal local-check laws for the T04 proof checker. -/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

private abbrev verdictAndIndex : proofCheckerFamily.Index := Fin.mk 1 (by decide)

private abbrev verdictTrueConstructor :
    description.ConstructorAt verdictAndDefinition.recursiveSort :=
  (Subtype.mk .verdictTrue rfl)

private theorem verdictAnd_true_right_equation {mode : RMode}
    {V : List SortCode} {H : List (Form signature V)}
    (value : Expr V .verdict) :
    JointDerives proofCheckerFamily mode H
      (.eq (verdictAndCall verdictTrue value) value) := by
  have raw := JointDerives.equation (family := proofCheckerFamily)
    (mode := mode) (H := H) (V := V) verdictAndIndex
    verdictTrueConstructor
  change JointDerives proofCheckerFamily mode H
    (verdictAndDefinition.equationFormulaAt V verdictTrueConstructor) at raw
  unfold FunctionDefinition.equationFormulaAt at raw
  rw [Form.rename_empty_eq_subst_empty V
    (verdictAndDefinition.equationFormula verdictTrueConstructor)] at raw
  let sigma : Sub signature
      (verdictAndDefinition.fieldScope verdictTrueConstructor) V :=
    Sub.ofScope [SortCode.verdict] (fun
      | Fin.mk 0 _ => value)
  have opened := JointDerives.openQuantifiedEquation sigma
    (verdictAndDefinition.equationBody verdictTrueConstructor) raw
  change JointDerives proofCheckerFamily mode H
    (.eq
      (Term.subst sigma
        (verdictAndDefinition.equationLeft verdictTrueConstructor))
      (Term.subst sigma
        (verdictAndDefinition.equation verdictTrueConstructor).right)) at opened
  have leftSubstitution : Term.subst sigma
      (verdictAndDefinition.equationLeft verdictTrueConstructor) =
      verdictAndCall verdictTrue value := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    have recursiveSubstitution : Term.subst sigma
        (verdictAndDefinition.recursiveArgumentTerm verdictTrueConstructor) =
        verdictTrue := by
      unfold FunctionDefinition.recursiveArgumentTerm
      rw [Term.subst_cast]
      case same => exact verdictTrueConstructor.property
      simp only [Form.constructorTerm, Term.subst]
      change Term.apply (signature := signature) (Fn.ctor .verdictTrue)
          (fun index => sigma
            (constructorFields .verdictTrue)[index]
            (Var.inPrefix (V := verdictAndDefinition.plan.parameterSorts)
              (constructorFields .verdictTrue) index)) =
        Term.apply (signature := signature) (Fn.ctor .verdictTrue) at0
      have argumentsEqual :
          (fun index : Fin (constructorFields .verdictTrue).length => sigma
            (constructorFields .verdictTrue)[index]
            (Var.inPrefix (V := verdictAndDefinition.plan.parameterSorts)
              (constructorFields .verdictTrue) index)) = at0 := by
        funext index
        exact Fin.elim0 index
      exact congrArg (Term.apply (signature := signature)
        (Fn.ctor .verdictTrue)) argumentsEqual
    have parameterSubstitution : Term.subst sigma
        (verdictAndDefinition.parameterTerm verdictTrueConstructor
          (Fin.mk 0 (by decide))) = value := by
      unfold FunctionDefinition.parameterTerm
      change Sub.ofScope [SortCode.verdict] (fun
        | Fin.mk 0 _ => value) SortCode.verdict
          (Var.indexed [SortCode.verdict] (Fin.mk 0 (by decide))) = value
      exact Sub.ofScope_indexed [SortCode.verdict]
        (fun | Fin.mk 0 _ => value) (Fin.mk 0 (by decide))
    rw [recursiveSubstitution]
    change verdictAndDefinition.plan.callTerm verdictTrue
        (fun parameter => Term.subst sigma
          (verdictAndDefinition.parameterTerm verdictTrueConstructor parameter)) =
      verdictAndCall verdictTrue value
    have parameterFunction : (fun parameter => Term.subst sigma
        (verdictAndDefinition.parameterTerm verdictTrueConstructor parameter)) =
        (fun parameter => match parameter with
          | Fin.mk 0 _ => value) := by
      funext parameter
      have parameterEq : parameter =
          (Fin.mk 0 (by decide) :
            Fin verdictAndDefinition.plan.parameterSorts.length) := by
        apply Fin.ext
        exact parameter_zero parameter
      subst parameter
      exact parameterSubstitution
    rw [parameterFunction]
    unfold verdictAndCall ArgumentPlan.callTerm verdictAndDefinition
    dsimp only [verdictAndPlanLocal, verdictAndPlan,
      ArgumentPlan.callArgument, at2]
    refine congrArg (Term.apply (signature := signature)
      (Fn.op .verdictAnd)) ?_
    funext index
    match index with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have rightSubstitution : Term.subst sigma
      (verdictAndDefinition.equation verdictTrueConstructor).right = value := by
    change Term.subst sigma
      (verdictAndDefinition.parameterTerm verdictTrueConstructor
        (Fin.mk 0 (by decide))) = value
    unfold FunctionDefinition.parameterTerm
    change Sub.ofScope [SortCode.verdict] (fun
      | Fin.mk 0 _ => value) SortCode.verdict
        (Var.indexed [SortCode.verdict] (Fin.mk 0 (by decide))) = value
    exact Sub.ofScope_indexed [SortCode.verdict]
      (fun | Fin.mk 0 _ => value) (Fin.mk 0 (by decide))
  rw [leftSubstitution, rightSubstitution] at opened
  exact opened

private theorem verdictAnd_replace_left {mode : RMode}
    {V : List SortCode} {H : List (Form signature V)}
    {left right value : Expr V .verdict}
    (equal : JointDerives proofCheckerFamily mode H (.eq left right)) :
    JointDerives proofCheckerFamily mode H
      (.eq (verdictAndCall left value) (verdictAndCall right value)) := by
  let slot : Term signature (.verdict :: V) .verdict :=
    verdictAndCall (.var (.head (V := V) .verdict))
      (Term.rename (Ren.weaken .verdict) value)
  have result := JointDerives.eqCongr (family := proofCheckerFamily)
    (mode := mode) (H := H) slot equal
  unfold Term.openBinder at result
  dsimp only [slot, verdictAndCall] at result
  simp only [Term.subst] at result
  let leftArguments : (index : Fin (operationFields .verdictAnd).length) ->
      Term signature V (operationFields .verdictAnd)[index] :=
    fun index => Term.subst (Sub.head SortCode.verdict left)
      (match index with
      | Fin.mk 0 _ => Term.var (Var.head (V := V) SortCode.verdict)
      | Fin.mk 1 _ => Term.rename (Ren.weaken SortCode.verdict) value)
  let rightArguments : (index : Fin (operationFields .verdictAnd).length) ->
      Term signature V (operationFields .verdictAnd)[index] :=
    fun index => Term.subst (Sub.head SortCode.verdict right)
      (match index with
      | Fin.mk 0 _ => Term.var (Var.head (V := V) SortCode.verdict)
      | Fin.mk 1 _ => Term.rename (Ren.weaken SortCode.verdict) value)
  change JointDerives proofCheckerFamily mode H
    (.eq
      (Term.apply (signature := signature) (Fn.op .verdictAnd) leftArguments)
      (Term.apply (signature := signature) (Fn.op .verdictAnd) rightArguments)) at result
  have leftArgumentsEqual : leftArguments =
      (fun index => match index with
        | Fin.mk 0 _ => left
        | Fin.mk 1 _ => value) := by
    funext index
    dsimp only [leftArguments]
    match index with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ =>
        exact Term.open_weaken SortCode.verdict left value
  have rightArgumentsEqual : rightArguments =
      (fun index => match index with
        | Fin.mk 0 _ => right
        | Fin.mk 1 _ => value) := by
    funext index
    dsimp only [rightArguments]
    match index with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ =>
        exact Term.open_weaken SortCode.verdict right value
  rw [leftArgumentsEqual, rightArgumentsEqual] at result
  change JointDerives proofCheckerFamily mode H
    (.eq (verdictAndCall left value) (verdictAndCall right value)) at result
  exact result

theorem verdictAnd_true_intro {mode : RMode}
    {V : List SortCode} {H : List (Form signature V)}
    (left right : Expr V .verdict) :
    JointDerives proofCheckerFamily mode H
      (.imp (.eq left verdictTrue)
        (.imp (.eq right verdictTrue)
          (.eq (verdictAndCall left right) verdictTrue))) := by
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  let H' : List (Form signature V) :=
    Form.eq right verdictTrue :: Form.eq left verdictTrue :: H
  let rightMember : List.Mem (Form.eq right verdictTrue) H' :=
    List.Mem.head (Form.eq left verdictTrue :: H)
  let leftMember : List.Mem (Form.eq left verdictTrue) H' :=
    List.Mem.tail (Form.eq right verdictTrue)
      (List.Mem.head H)
  have leftTrue : JointDerives proofCheckerFamily mode
      H'
      (.eq left verdictTrue) :=
    JointDerives.hyp leftMember
  have rightTrue : JointDerives proofCheckerFamily mode
      H'
      (.eq right verdictTrue) :=
    JointDerives.hyp rightMember
  have replace := verdictAnd_replace_left (mode := mode)
    (H := H')
    (value := right) leftTrue
  have equation := verdictAnd_true_right_equation (mode := mode)
    (H := H') right
  exact JointDerives.eqTrans (JointDerives.eqTrans replace equation) rightTrue

end Logic.Reasoning.Specification.Propositional.ProofCheck
