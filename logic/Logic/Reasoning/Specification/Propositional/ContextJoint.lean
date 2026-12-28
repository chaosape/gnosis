import Logic.Reasoning.Specification.Propositional.ContextRecursion

/-! Joint permutations over the checked context append and length family. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

def contextAppendIndex : contextFamily.Index :=
  Fin.mk 8 (by decide)

def contextLengthIndex : contextFamily.Index :=
  Fin.mk 9 (by decide)

theorem contextFamily_definition_append :
    contextFamily.definition contextAppendIndex = appendDefinition := by
  change contextFamilyDefinition contextAppendIndex = appendDefinition
  simp [contextFamilyDefinition, contextAppendIndex]

theorem contextFamily_definition_length :
    contextFamily.definition contextLengthIndex = lengthDefinition := by
  change contextFamilyDefinition contextLengthIndex = lengthDefinition
  simp [contextFamilyDefinition, contextLengthIndex]

theorem contextFamily_old (index : permutationFamily.Index) :
    contextFamily.definition (oldFamilyToContext index) =
      permutationFamily.definition index := by
  change contextFamilyDefinition (oldFamilyToContext index) =
    permutationFamily.definition index
  exact contextFamilyDefinition_old index

/-- Reindex every old permutation derivation into the context family. -/
theorem liftOldJoint {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {formula : Form sig V}
    (proof : JointDerives permutationFamily mode H formula) :
    JointDerives contextFamily mode H formula :=
  JointDerives.mapFamily (source := permutationFamily) (target := contextFamily)
    oldFamilyToContext contextFamily_old proof

/-- Append two displayed context terms using the checked function symbol. -/
def appendExpr {V : List Kind} (left right : Expr V ctx) : Expr V ctx :=
  Term.apply (signature := sig) Fn.contextAppend
    (fun | Fin.mk 0 _ => left | Fin.mk 1 _ => right)

private theorem subst_nil_at {V W : List Kind} (sigma : Sub sig V W) :
    Term.subst sigma (nil (V := V)) = nil (V := W) := by
  unfold nil
  rw [Term.subst]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem subst_appendExpr_at {V W : List Kind} (sigma : Sub sig V W)
    (left right : Expr V ctx) :
    Term.subst sigma (appendExpr left right) =
      appendExpr (Term.subst sigma left) (Term.subst sigma right) := by
  unfold appendExpr
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem subst_valid {V W : List Kind} (sigma : Sub sig V W)
    (witness : Expr V .witness) (left right : Expr V ctx) :
    Form.subst sigma (valid witness left right) =
      valid (Term.subst sigma witness) (Term.subst sigma left)
        (Term.subst sigma right) := by
  unfold valid
  simp only [Form.subst, subst_call]

private theorem subst_perm {V W : List Kind} (sigma : Sub sig V W)
    (left right : Expr V ctx) :
    Form.subst sigma (perm left right) =
      perm (Term.subst sigma left) (Term.subst sigma right) := by
  unfold perm
  simp only [Form.subst]
  rw [subst_valid]
  simp only [valid]
  rw [Term.subst_lift_weaken .witness sigma left,
    Term.subst_lift_weaken .witness sigma right]
  rfl

theorem jointAppendNilAt {V : List Kind} {mode : RMode}
    {H : List (Form sig V)} (suffix : Expr V ctx) :
    JointDerives contextFamily mode H
      (.eq (appendExpr (nil (V := V)) suffix) suffix) := by
  have equation := JointDerives.equation
    (family := contextFamily) (mode := mode) (V := V) (H := H)
    contextAppendIndex contextNilNode
  change JointDerives contextFamily mode H
    (appendDefinition.equationFormulaAt V contextNilNode) at equation
  unfold FunctionDefinition.equationFormulaAt FunctionDefinition.equationFormula at equation
  rw [Form.rename_empty_eq_subst_empty V
    (FunctionDefinition.quantifyEquation
      (appendDefinition.fieldScope contextNilNode)
      (appendDefinition.equationBody contextNilNode))] at equation
  let sigma : Sub sig [ctx] V := by
    intro sort entry
    match entry with
    | .head _ => exact suffix
    | .tail _ older => nomatch older
  have opened := JointDerives.openQuantifiedEquation (family := contextFamily)
    (empty := fun sort entry => False.elim (Var.empty sort entry))
    sigma (appendDefinition.equationBody contextNilNode) equation
  have leftTerm : Term.subst sigma
      (appendDefinition.equationLeft contextNilNode) =
      appendExpr (nil (V := V)) suffix := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm appendExpr
    erw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        change Term.subst sigma
          (Form.constructorTerm (V := [ctx]) grammar
            (Node.original .contextNil)) = nil (V := V)
        have sameNil :
            Form.constructorTerm (V := [ctx]) grammar
              (Node.original .contextNil) = nil (V := [ctx]) := by
          unfold Form.constructorTerm nil
          dsimp only
          congr 1
          funext empty
          exact Fin.elim0 empty
        rw [sameNil]
        exact subst_nil_at sigma
    | Fin.mk 1 _ =>
        change Term.subst sigma
          (.var (Var.under [] (Var.indexed [ctx] 0))) = suffix
        rfl
  have rightTerm : Term.subst sigma
      ((appendDefinition.equation contextNilNode).right) = suffix := by
    change Term.subst sigma (.var appendNilParameter) = suffix
    rfl
  unfold FunctionDefinition.equationBody at opened
  dsimp only [Form.subst] at opened
  rw [leftTerm, rightTerm] at opened
  exact opened

theorem jointAppendConsAt {V : List Kind} {mode : RMode}
    {H : List (Form sig V)} (head : Expr V item)
    (tail suffix : Expr V ctx) :
    JointDerives contextFamily mode H
      (.eq (appendExpr (cons head tail) suffix)
        (cons head (appendExpr tail suffix))) := by
  have equation := JointDerives.equation
    (family := contextFamily) (mode := mode) (V := V) (H := H)
    contextAppendIndex contextConsNode
  change JointDerives contextFamily mode H
    (appendDefinition.equationFormulaAt V contextConsNode) at equation
  unfold FunctionDefinition.equationFormulaAt FunctionDefinition.equationFormula at equation
  rw [Form.rename_empty_eq_subst_empty V
    (FunctionDefinition.quantifyEquation
      (appendDefinition.fieldScope contextConsNode)
      (appendDefinition.equationBody contextConsNode))] at equation
  let sigma : Sub sig [item, ctx, ctx] V := by
    intro sort entry
    cases entry with
    | head _ => exact head
    | tail _ first =>
        cases first with
        | head _ => exact tail
        | tail _ older =>
            cases older with
            | head _ => exact suffix
            | tail _ impossible => nomatch impossible
  have opened := JointDerives.openQuantifiedEquation (family := contextFamily)
    (empty := fun sort entry => False.elim (Var.empty sort entry))
    sigma (appendDefinition.equationBody contextConsNode) equation
  have leftTerm : Term.subst sigma
      (appendDefinition.equationLeft contextConsNode) =
      appendExpr (cons head tail) suffix := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm appendExpr
    erw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        change Term.subst sigma
          (Form.constructorTerm (V := [ctx]) grammar
            (Node.original .contextCons)) =
          cons head tail
        unfold Form.constructorTerm cons
        rw [Term.subst]
        congr 1
        funext field
        match field with
        | Fin.mk 0 _ => rfl
        | Fin.mk 1 _ => rfl
    | Fin.mk 1 _ =>
        change Term.subst sigma
          (.var (Var.under [item, ctx]
            (Var.indexed [ctx] 0))) = suffix
        rfl
  have rightTerm : Term.subst sigma
      ((appendDefinition.equation contextConsNode).right) =
      cons head (appendExpr tail suffix) := by
    change Term.subst sigma appendConsEquation.right =
      cons head (appendExpr tail suffix)
    unfold appendConsEquation cons appendExpr
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ =>
        rw [Term.subst]
        congr 1
        funext inner
        match inner with
        | Fin.mk 0 _ =>
            change Term.subst sigma
              (.var (Var.inPrefix (V := [ctx]) [item, ctx] 1)) = tail
            rfl
        | Fin.mk 1 _ =>
            change Term.subst sigma
              (.var (Var.under [item, ctx]
                (Var.indexed [ctx] 0))) = suffix
            rfl
  unfold FunctionDefinition.equationBody at opened
  dsimp only [Form.subst] at opened
  rw [leftTerm, rightTerm] at opened
  exact opened

private def prefixCoreAt {V : List Kind} (p : Expr V ctx) :
    Form sig (ctx :: ctx :: V) :=
  let p' := Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) p)
  let x : Expr (ctx :: ctx :: V) ctx := .var (.tail ctx (.head (V := V) ctx))
  let y : Expr (ctx :: ctx :: V) ctx := .var (.head (V := ctx :: V) ctx)
  .imp (perm x y) (perm (appendExpr p' x) (appendExpr p' y))

private def prefixBody {V : List Kind} (p : Expr V ctx) : Form sig V :=
  .all ctx (.all ctx (prefixCoreAt p))

private def contextPrefixMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .data .context => prefixBody (.var (.head (V := V) ctx))
  | sort => .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem subst_lift_open_twice_head {V : List Kind}
    (p : Term sig V ctx) :
    Term.subst (Sub.lift ctx (Sub.lift ctx (Sub.head ctx p)))
      (.var (Var.weaken (V := ctx :: ctx :: V) ctx
        (Var.weaken (V := ctx :: V) ctx (.head (V := V) ctx)))) =
      Term.rename (Ren.weaken (V := ctx :: V) ctx)
        (Term.rename (Ren.weaken (V := V) ctx) p) := by
  change Term.subst (Sub.lift ctx (Sub.lift ctx (Sub.head ctx p)))
      (Term.rename (Ren.weaken (V := ctx :: ctx :: V) ctx)
        (Term.rename (Ren.weaken (V := ctx :: V) ctx)
          (.var (.head (V := V) ctx)))) = _
  rw [Term.subst_lift_weaken]
  rw [Term.subst_lift_weaken]
  rfl

private theorem subst_lift_open_twice_tail {V : List Kind}
    (p : Term sig V ctx) :
    Term.subst (Sub.lift ctx (Sub.lift ctx (Sub.head ctx p)))
      (.var (.tail ctx (.head (V := ctx :: V) ctx))) =
      (.var (.tail ctx (.head (V := V) ctx))) := by
  rfl

private theorem subst_lift_open_twice_new {V : List Kind}
    (p : Term sig V ctx) :
    Term.subst (Sub.lift ctx (Sub.lift ctx (Sub.head ctx p)))
      (.var (.head (V := ctx :: ctx :: V) ctx)) =
      (.var (.head (V := ctx :: V) ctx)) := by
  rfl

private theorem open_contextPrefixMotive {V : List Kind} (p : Expr V ctx) :
    Form.openBinder p (contextPrefixMotive (V := V) ctx) = prefixBody p := by
  unfold Form.openBinder contextPrefixMotive prefixBody prefixCoreAt
  dsimp only [ctx, Form.subst]
  simp only [subst_perm, subst_appendExpr_at, Ren.weaken, Term.rename]
  simp only [subst_lift_open_twice_head, subst_lift_open_twice_tail,
    subst_lift_open_twice_new]

private theorem subst_head_rename_weaken {V : List Kind} {sort result : Kind}
    (value : Term sig V sort) (term : Term sig V result) :
    Term.subst (Sub.head sort value) (Term.rename (Ren.weaken sort) term) =
      term := by
  exact Term.open_weaken sort value term

private theorem subst_open_twice_parameter {V : List Kind}
    (p : Expr V ctx) (x y : Expr V ctx) :
    Term.subst (Sub.head ctx y)
      (Term.subst (Sub.lift ctx (Sub.head ctx x))
        (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) p))) = p := by
  rw [Term.subst_lift_weaken]
  rw [subst_head_rename_weaken]
  exact subst_head_rename_weaken x p

private theorem subst_open_twice_left {V : List Kind}
    (x y : Expr V ctx) :
    Term.subst (Sub.head ctx y)
      (Term.subst (Sub.lift ctx (Sub.head ctx x))
        (.var (Var.tail ctx
          (Var.head (V := V) ctx)))) = x := by
  change Term.subst (Sub.head ctx y)
    (Term.rename (Ren.weaken ctx) x) = x
  exact subst_head_rename_weaken y x

private theorem subst_open_twice_right {V : List Kind}
    (x y : Expr V ctx) :
    Term.subst (Sub.head ctx y)
      (Term.subst (Sub.lift ctx (Sub.head ctx x))
        (.var (.head (V := ctx :: V) ctx))) = y := by
  rfl

private theorem subst_open_prefixCore {V : List Kind}
    (p : Expr V ctx) (x y : Expr V ctx) :
    Form.subst (Sub.head ctx y)
      (Form.subst (Sub.lift ctx (Sub.head ctx x)) (prefixCoreAt p)) =
      Form.imp (PermutationTheory.perm (V := V) x y)
        (PermutationTheory.perm (appendExpr p x) (appendExpr p y)) := by
  unfold prefixCoreAt
  dsimp only
  simp only [Form.subst, subst_perm, subst_appendExpr_at]
  rw [subst_open_twice_parameter, subst_open_twice_left,
    subst_open_twice_right]

private theorem rename_appendExprAt {V W : List Kind} (rho : Ren V W)
    (left right : Expr V ctx) :
    Term.rename rho (appendExpr left right) =
      appendExpr (Term.rename rho left) (Term.rename rho right) := by
  unfold appendExpr
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem rename_cons {V W : List Kind} (rho : Ren V W)
    (head : Expr V item) (tail : Expr V ctx) :
    Term.rename rho (cons head tail) =
      cons (Term.rename rho head) (Term.rename rho tail) := by
  unfold cons
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem rename_prefixTerm {V W : List Kind} (rho : Ren V W)
    (p : Expr V ctx) :
    Term.rename (Ren.lift ctx (Ren.lift ctx rho))
        (Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) p)) =
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) (Term.rename rho p)) := by
  rw [Term.rename_comp, Term.rename_comp]
  rw [Term.rename_comp, Term.rename_comp]
  apply Term.rename_congr
  intro sort entry
  rfl

private theorem rename_prefixBody {V W : List Kind} (rho : Ren V W)
    (p : Expr V ctx) :
    Form.rename rho (prefixBody p) = prefixBody (Term.rename rho p) := by
  unfold prefixBody prefixCoreAt
  simp only [Form.rename, rename_perm, rename_appendExprAt, rename_prefixTerm]
  rfl

private theorem contextPrefixMotive_rename {V : List Kind} (pre : List Kind) :
    Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (contextPrefixMotive (V := V) ctx) =
      contextPrefixMotive (V := pre ++ V) ctx := by
  change Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
      (prefixBody (.var (.head (V := V) ctx))) =
    prefixBody (.var (.head (V := pre ++ V) ctx))
  rw [rename_prefixBody]
  rfl

private theorem contextPrefixInstantiated {V : List Kind}
    (pre : List Kind) (p : Term sig (pre ++ V) ctx) :
    Form.instantiateUnder pre p (contextPrefixMotive (V := V) ctx) =
      prefixBody p := by
  unfold Form.instantiateUnder
  change Form.openBinder p
      (Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (contextPrefixMotive (V := V) ctx)) = prefixBody p
  rw [contextPrefixMotive_rename]
  exact open_contextPrefixMotive (V := pre ++ V) p

@[simp] theorem appendTree_nil (suffix : Data.Tree grammar.grammar ctx) :
    appendTree treeNil suffix = suffix := by
  unfold appendTree
  rw [foldContext]

@[simp] theorem appendTree_cons (head : Data.Tree grammar.grammar item)
    (tail suffix : Data.Tree grammar.grammar ctx) :
    appendTree (treeCons head tail) suffix =
      treeCons head (appendTree tail suffix) := by
  unfold appendTree
  rw [foldContext]

@[simp] theorem lengthTree_nil : lengthTree treeNil = treeNatZero := by
  unfold lengthTree
  rw [foldContext]

@[simp] theorem lengthTree_cons (head : Data.Tree grammar.grammar item)
    (tail : Data.Tree grammar.grammar ctx) :
    lengthTree (treeCons head tail) = treeNatSucc (lengthTree tail) := by
  unfold lengthTree
  rw [foldContext]

private theorem contextNilNode_eq
    (children : (index : Fin (grammar.grammar.fields contextNilNode).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields contextNilNode)[index]) :
    Data.Tree.node contextNilNode children = treeNil := by
  dsimp only [contextNilNode, treeNil]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem contextConsNode_eq
    (children : (index : Fin (grammar.grammar.fields contextConsNode).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields contextConsNode)[index]) :
    Data.Tree.node contextConsNode children =
      treeCons (children (Fin.mk 0 (by decide)))
        (children (Fin.mk 1 (by decide))) := by
  dsimp only [contextConsNode, treeCons]
  congr 1
  funext index
  cases index with
  | mk value bound =>
    cases value with
    | zero => rfl
    | succ older =>
      cases older with
      | zero => rfl
      | succ impossible =>
        have bound' : impossible + 2 < 2 := by
          simpa [contextConsNode, fields] using bound
        omega

theorem appendTree_satisfies :
    appendDefinition.SatisfiesEquations appendChecked.strict
      (appendDefinition.modelHelpers treeData)
      (fun parameters tree =>
        appendTree tree
          (parameters ctx (Var.indexed appendDefinition.plan.parameterSorts 0))) := by
  intro parameters constructor children
  cases constructor with
  | mk node result =>
    cases node with
    | original symbol =>
      cases symbol with
      | contextNil =>
        cases result
        rw [contextNilNode_eq]
        dsimp only
        rw [appendTree_nil]
        dsimp only [FunctionDefinition.evaluateStrict,
          FunctionDefinition.modelHelpers, appendDefinition, appendNilEquation,
          fields, List.map, TreeEnv.extendPrefix, treeModel, treeData,
          appendNilParameter, Var.under, Var.indexed, contextNilNode, treeNil]
      | contextCons =>
        cases result
        rw [contextConsNode_eq]
        dsimp only
        rw [appendTree_cons]
        change treeCons (children (Fin.mk 0 (by decide)))
            (appendTree (children (Fin.mk 1 (by decide)))
              (parameters ctx
                (Var.indexed appendDefinition.plan.parameterSorts 0))) =
          FunctionDefinition.evaluateStrict appendDefinition
            (helpers := appendDefinition.modelHelpers treeData)
            (term := Term.apply (signature := sig) (V := appendConsScope)
              (Fn.inl (.original .contextCons)) appendConsOuterArguments)
            (FunctionDefinition.StrictBody.other
              (definition := appendDefinition)
              (constructor := contextConsNode)
              (symbol := Fn.inl (.original .contextCons))
              contextCons_ne_append appendConsOuterArguments
              appendConsOuterArgumentStrict)
            (fun newParameters index childSort =>
              appendTree (cast (congrArg (Data.Tree grammar.grammar) childSort)
                (children index))
                (newParameters ctx
                  (Var.indexed appendDefinition.plan.parameterSorts 0)))
            (TreeEnv.extendPrefix (grammar.grammar.fields contextConsNode)
              children parameters)
        rw [FunctionDefinition.evaluateStrict_other]
        simp only [FunctionDefinition.modelHelpers, treeModel, treeData,
          fields, List.map, treeCons]
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ => rfl
        | Fin.mk 1 _ => rfl
      | _ => cases result
    | _ => cases result

theorem lengthTree_satisfies :
    lengthDefinition.SatisfiesEquations lengthChecked.strict
      (lengthDefinition.modelHelpers treeData)
      (fun _ tree => lengthTree tree) := by
  intro parameters constructor children
  cases constructor with
  | mk node result =>
    cases node with
    | original symbol =>
      cases symbol with
      | contextNil =>
        cases result
        rw [contextNilNode_eq]
        dsimp only
        rw [lengthTree_nil]
        have strictEq : (lengthChecked.strict).strict contextNilNode =
            FunctionDefinition.StrictBody.other
              (definition := lengthDefinition)
              (constructor := contextNilNode)
              (symbol := Fn.inl (.original .labelZero))
              labelZero_ne_length (fun index => nomatch index)
              (fun index => nomatch index) := rfl
        change treeNatZero =
          FunctionDefinition.evaluateStrict lengthDefinition
            (constructor := contextNilNode)
            (helpers := lengthDefinition.modelHelpers treeData)
            (term := Term.apply (signature := sig) (V := [])
              (Fn.inl (.original .labelZero)) (fun index => nomatch index))
            ((lengthChecked.strict).strict contextNilNode)
            (fun newParameters index childSort =>
              lengthTree (cast (congrArg (Data.Tree grammar.grammar) childSort)
                (children index)))
            (TreeEnv.extendPrefix (grammar.grammar.fields contextNilNode)
              children parameters)
        rw [strictEq, FunctionDefinition.evaluateStrict_other]
        simp only [FunctionDefinition.modelHelpers, treeModel, treeData,
          fields, List.map, treeNatZero]
        congr 1
        funext index
        exact Fin.elim0 index
      | contextCons =>
        cases result
        rw [contextConsNode_eq]
        dsimp only
        rw [lengthTree_cons]
        have strictEq : (lengthChecked.strict).strict contextConsNode =
            FunctionDefinition.StrictBody.other
              (definition := lengthDefinition)
              (constructor := contextConsNode)
              (symbol := Fn.inl (.original .labelSucc))
              labelSucc_ne_length lengthConsArguments
              lengthConsArgumentsStrict := rfl
        change treeNatSucc (lengthTree (children (Fin.mk 1 (by decide)))) =
          FunctionDefinition.evaluateStrict lengthDefinition
            (constructor := contextConsNode)
            (helpers := lengthDefinition.modelHelpers treeData)
            (term := Term.apply (signature := sig) (V := [item, ctx])
              (Fn.inl (.original .labelSucc)) lengthConsArguments)
            ((lengthChecked.strict).strict contextConsNode)
            (fun newParameters index childSort =>
              lengthTree (cast (congrArg (Data.Tree grammar.grammar) childSort)
                (children index)))
            (TreeEnv.extendPrefix (grammar.grammar.fields contextConsNode)
              children parameters)
        rw [strictEq, FunctionDefinition.evaluateStrict_other]
        simp only [FunctionDefinition.modelHelpers, treeModel, treeData,
          fields, List.map, treeNatSucc,
          lengthConsArgumentsStrict, lengthConsArguments,
          lengthConsRecursiveArguments, lengthConsSelfStrict]
        congr 1
        funext index
        cases index with
        | mk value bound =>
          cases value with
          | zero => rfl
          | succ impossible => simp at bound
      | _ => cases result
    | _ => cases result

theorem appendTree_eq_run
    (parameters : TreeEnv grammar.grammar appendDefinition.plan.parameterSorts)
    (tree : Data.Tree grammar.grammar appendDefinition.recursiveSort) :
    appendTree tree
        (parameters ctx (Var.indexed appendDefinition.plan.parameterSorts 0)) =
      appendDefinition.run appendChecked.strict
        (appendDefinition.modelHelpers treeData) parameters tree :=
  appendDefinition.unique appendChecked.strict
    (appendDefinition.modelHelpers treeData)
    (fun parameters tree =>
      appendTree tree
        (parameters ctx (Var.indexed appendDefinition.plan.parameterSorts 0)))
    appendTree_satisfies tree parameters

theorem lengthTree_eq_run
    (parameters : TreeEnv grammar.grammar lengthDefinition.plan.parameterSorts)
    (tree : Data.Tree grammar.grammar lengthDefinition.recursiveSort) :
    lengthTree tree =
      lengthDefinition.run lengthChecked.strict
        (lengthDefinition.modelHelpers treeData) parameters tree :=
  lengthDefinition.unique lengthChecked.strict
    (lengthDefinition.modelHelpers treeData) (fun _ tree => lengthTree tree)
    lengthTree_satisfies tree parameters

def appendRealization : appendDefinition.EquationRealization treeModel where
  checked := appendChecked.strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree parameterAgree
    change appendTree (arguments 0) (arguments 1) =
      appendDefinition.run appendChecked.strict
        (appendDefinition.modelHelpers treeData) parameters tree
    change arguments 0 = tree at recursiveAgree
    have parameterEq := parameterAgree 0
    change arguments 1 =
      parameters ctx (Var.indexed appendDefinition.plan.parameterSorts 0)
      at parameterEq
    rw [recursiveAgree, parameterEq]
    exact appendTree_eq_run parameters tree

theorem appendRealization_data : appendRealization.data = treeData := rfl

def lengthRealization : lengthDefinition.EquationRealization treeModel where
  checked := lengthChecked.strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change lengthTree (arguments 0) =
      lengthDefinition.run lengthChecked.strict
        (lengthDefinition.modelHelpers treeData) parameters tree
    change arguments 0 = tree at recursiveAgree
    rw [recursiveAgree]
    exact lengthTree_eq_run parameters tree

theorem lengthRealization_data : lengthRealization.data = treeData := rfl

theorem contextOldRealization_data (index : permutationFamily.Index) :
    (entryRealization (entryOfIndex index)).data = treeData :=
  entryRealization_data (entryOfIndex index)

def contextRealizationAt : (index : Fin 10) ->
    (contextFamilyDefinition index).EquationRealization treeModel
  | 0 => entryRealization (.pass .source)
  | 1 => entryRealization (.pass .target)
  | 2 => entryRealization (.pass .actual)
  | 3 => entryRealization (.pass .expected)
  | 4 => entryRealization (.projection .left)
  | 5 => entryRealization (.projection .right)
  | 6 => entryRealization (.projection .actual)
  | 7 => entryRealization (.projection .expected)
  | 8 => appendRealization
  | 9 => lengthRealization

def contextRealization (index : contextFamily.Index) :
    (contextFamily.definition index).EquationRealization treeModel := by
  change (contextFamilyDefinition index).EquationRealization treeModel
  exact contextRealizationAt index

private theorem contextRealizationAt_data : (index : Fin 10) ->
    (contextRealizationAt index).data = treeData
  | 0 => entryRealization_data (.pass .source)
  | 1 => entryRealization_data (.pass .target)
  | 2 => entryRealization_data (.pass .actual)
  | 3 => entryRealization_data (.pass .expected)
  | 4 => entryRealization_data (.projection .left)
  | 5 => entryRealization_data (.projection .right)
  | 6 => entryRealization_data (.projection .actual)
  | 7 => entryRealization_data (.projection .expected)
  | 8 => appendRealization_data
  | 9 => lengthRealization_data

theorem contextRealization_data (index : contextFamily.Index) :
    (contextRealization index).data = treeData := by
  change (contextRealizationAt index).data = treeData
  exact contextRealizationAt_data index

def contextJoint : JointRealization contextFamily treeModel where
  data := treeData
  equation := contextRealization
  common := contextRealization_data

theorem contextKeepImpAt {V : List Kind} {H : List (Form sig V)}
    (a : Expr V item) (xs ys : Expr V ctx) :
    JointDerives contextFamily .free H
      (.imp (perm xs ys) (perm (cons a xs) (cons a ys))) :=
  liftOldJoint (jointKeepImpAt (H := H) a xs ys)

theorem contextKeepApply {V : List Kind} {H : List (Form sig V)}
    (a : Expr V item) (xs ys : Expr V ctx)
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H (perm (cons a xs) (cons a ys)) :=
  JointDerives.impElim (contextKeepImpAt (H := H) a xs ys) proof

theorem contextSwapImpAt {V : List Kind} {H : List (Form sig V)}
    (a b : Expr V item) (xs ys : Expr V ctx) :
    JointDerives contextFamily .free H
      (.imp (perm xs ys)
        (perm (cons a (cons b xs)) (cons b (cons a ys)))) :=
  liftOldJoint (jointSwapImpAt (H := H) a b xs ys)

theorem contextSwapApply {V : List Kind} {H : List (Form sig V)}
    (a b : Expr V item) (xs ys : Expr V ctx)
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H
      (perm (cons a (cons b xs)) (cons b (cons a ys))) :=
  JointDerives.impElim (contextSwapImpAt (H := H) a b xs ys) proof

theorem contextTransImpAt {V : List Kind} {H : List (Form sig V)}
    (xs middle ys : Expr V ctx) :
    JointDerives contextFamily .free H
      (.imp (perm xs middle) (.imp (perm middle ys) (perm xs ys))) :=
  liftOldJoint (jointTransImpAt (H := H) xs middle ys)

theorem contextTransApply {V : List Kind} {H : List (Form sig V)}
    {xs middle ys : Expr V ctx}
    (left : JointDerives contextFamily .free H (perm xs middle))
    (right : JointDerives contextFamily .free H (perm middle ys)) :
    JointDerives contextFamily .free H (perm xs ys) :=
  JointDerives.impElim (JointDerives.impElim
    (contextTransImpAt (H := H) xs middle ys) left) right

theorem jointSymmetricContext :
    JointDerives contextFamily .free [] symmetricPermLaw :=
  liftOldJoint jointSymmetricPerm

private theorem contextNilTerm_eq {V : List Kind} :
    Form.constructorTerm (V := V) grammar (Node.original .contextNil) =
      nil (V := V) := by
  dsimp only [Form.constructorTerm, nil]
  congr 1
  funext index
  simp only [fields, List.map] at index
  exact Fin.elim0 index

private theorem contextConsTerm_eq {V : List Kind} :
    Form.constructorTerm (V := V) grammar (Node.original .contextCons) =
      cons
        (.var (Var.inPrefix (V := V) [item, ctx]
          (Fin.mk 0 (by decide))))
        (.var (Var.inPrefix (V := V) [item, ctx]
          (Fin.mk 1 (by decide)))) := by
  dsimp only [Form.constructorTerm, cons]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem rename_nilTerm {V W : List Kind} (rho : Ren V W) :
    Term.rename rho (nil (V := V)) = nil (V := W) := by
  unfold nil
  rw [Term.rename]
  congr 1
  funext index
  exact Fin.elim0 index

private def appendRightNilMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .data .context =>
      .eq (appendExpr (.var (.head (V := V) ctx)) (nil (V := ctx :: V)))
        (.var (.head (V := V) ctx))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem open_appendRightNilMotive {V : List Kind}
    (p : Expr V ctx) :
    Form.openBinder p (appendRightNilMotive (V := V) ctx) =
      .eq (appendExpr p (nil (V := V))) p := by
  unfold Form.openBinder appendRightNilMotive
  simp only [Form.subst, subst_appendExpr_at, subst_nil_at, Term.subst]
  rfl

private theorem appendRightNilMotive_rename {V : List Kind}
    (pre : List Kind) :
    Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (appendRightNilMotive (V := V) ctx) =
      appendRightNilMotive (V := pre ++ V) ctx := by
  unfold appendRightNilMotive
  simp only [Form.rename, rename_appendExprAt, rename_nilTerm, Term.rename,
    Ren.lift]

private theorem appendRightNilInstantiated {V : List Kind}
    (pre : List Kind) (p : Term sig (pre ++ V) ctx) :
    Form.instantiateUnder pre p (appendRightNilMotive (V := V) ctx) =
      .eq (appendExpr p (nil (V := pre ++ V))) p := by
  unfold Form.instantiateUnder
  change Form.openBinder p
      (Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (appendRightNilMotive (V := V) ctx)) = _
  rw [appendRightNilMotive_rename]
  exact open_appendRightNilMotive (V := pre ++ V) p

private def rotateHeadMotive {V : List Kind}
    (a : Expr V item) (q : Expr V ctx) :
    forall sort : Kind, Form sig (sort :: V)
  | .data .context =>
      let x : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
      let a' := Term.rename (Ren.weaken ctx) a
      let q' := Term.rename (Ren.weaken ctx) q
      perm (appendExpr x (cons a' q')) (cons a' (appendExpr x q'))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem open_rotateHeadMotive {V : List Kind}
    (a : Expr V item) (q x : Expr V ctx) :
    Form.openBinder x (rotateHeadMotive a q ctx) =
      perm (appendExpr x (cons a q)) (cons a (appendExpr x q)) := by
  unfold Form.openBinder rotateHeadMotive
  simp only [subst_perm, subst_appendExpr_at, subst_cons]
  rw [subst_head_rename_weaken x a, subst_head_rename_weaken x q]
  rfl

private theorem rename_lift_weaken {V W : List Kind} (rho : Ren V W)
    {sort result : Kind} (term : Term sig V result) :
    Term.rename (Ren.lift sort rho) (Term.rename (Ren.weaken sort) term) =
      Term.rename (Ren.weaken sort) (Term.rename rho term) := by
  rw [Term.rename_comp, Term.rename_comp]
  apply Term.rename_congr
  intro current entry
  rfl

@[simp] private theorem rename_under_nil {V : List Kind}
    {sort : Kind} (term : Term sig V sort) :
    Term.rename (fun _ entry => Var.under ([] : List Kind) entry) term = term := by
  change Term.rename (Ren.identity V) term = term
  exact Term.rename_identity term

private theorem rotateHeadMotive_rename {V : List Kind}
    (a : Expr V item) (q : Expr V ctx) (pre : List Kind) :
    Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (rotateHeadMotive a q ctx) =
      rotateHeadMotive
        (Term.rename (fun _ entry => Var.under pre entry) a)
        (Term.rename (fun _ entry => Var.under pre entry) q) ctx := by
  unfold rotateHeadMotive
  simp only [rename_perm, rename_appendExprAt, rename_cons,
    Term.rename, Ren.lift]
  rw [rename_lift_weaken, rename_lift_weaken]

private theorem rotateHeadInstantiated {V : List Kind}
    (a : Expr V item) (q : Expr V ctx) (pre : List Kind)
    (x : Term sig (pre ++ V) ctx) :
    Form.instantiateUnder pre x (rotateHeadMotive a q ctx) =
      perm (appendExpr x
          (cons (Term.rename (fun _ entry => Var.under pre entry) a)
            (Term.rename (fun _ entry => Var.under pre entry) q)))
        (cons (Term.rename (fun _ entry => Var.under pre entry) a)
          (appendExpr x
            (Term.rename (fun _ entry => Var.under pre entry) q))) := by
  unfold Form.instantiateUnder
  change Form.openBinder x
      (Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (rotateHeadMotive a q ctx)) = _
  rw [rotateHeadMotive_rename]
  exact open_rotateHeadMotive _ _ x

private def rotateMotive {V : List Kind} (xs : Expr V ctx) :
    forall sort : Kind, Form sig (sort :: V)
  | .data .context =>
      let xs' := Term.rename (Ren.weaken ctx) xs
      let q : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
      perm (appendExpr xs' q) (appendExpr q xs')
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem open_rotateMotive {V : List Kind}
    (xs q : Expr V ctx) :
    Form.openBinder q (rotateMotive xs ctx) =
      perm (appendExpr xs q) (appendExpr q xs) := by
  unfold Form.openBinder rotateMotive
  simp only [subst_perm, subst_appendExpr_at]
  rw [subst_head_rename_weaken q xs]
  rfl

private theorem rotateMotive_rename {V : List Kind}
    (xs : Expr V ctx) (pre : List Kind) :
    Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (rotateMotive xs ctx) =
      rotateMotive
        (Term.rename (fun _ entry => Var.under pre entry) xs) ctx := by
  unfold rotateMotive
  simp only [rename_perm, rename_appendExprAt, Term.rename, Ren.lift]
  rw [rename_lift_weaken]

private theorem rotateInstantiated {V : List Kind}
    (xs : Expr V ctx) (pre : List Kind)
    (q : Term sig (pre ++ V) ctx) :
    Form.instantiateUnder pre q (rotateMotive xs ctx) =
      perm (appendExpr (Term.rename (fun _ entry => Var.under pre entry) xs) q)
        (appendExpr q
          (Term.rename (fun _ entry => Var.under pre entry) xs)) := by
  unfold Form.instantiateUnder
  change Form.openBinder q
      (Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (rotateMotive xs ctx)) = _
  rw [rotateMotive_rename]
  exact open_rotateMotive _ q

private theorem rename_cons_weaken_twice {V : List Kind}
    (head : Expr V item) (tail : Expr V ctx) :
    Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx)
      (cons head tail)) =
      cons (Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) head))
        (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) tail)) := by
  unfold cons
  rw [Term.rename, Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem open_cons_context {V : List Kind}
    (a : Expr V item) (tail : Expr V ctx) :
    Term.openBinder tail
      (cons (Term.rename (Ren.weaken ctx) a)
        (.var (.head (V := V) ctx))) = cons a tail := by
  unfold Term.openBinder cons
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ =>
      exact Term.open_weaken ctx tail a
  | Fin.mk 1 _ => rfl

private theorem contextIdentityCase {V : List Kind}
    (constructor : grammar.Constructor)
    (notContext : (grammar.resultSort constructor = ctx) -> False) :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (contextPrefixMotive (V := V)) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notContext rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             contextPrefixMotive]
           try exact JointDerives.eqRefl _)
  | empty =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        contextPrefixMotive]
      exact JointDerives.eqRefl _
  | keep =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        contextPrefixMotive]
      exact JointDerives.eqRefl _
  | swap =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        contextPrefixMotive]
      exact JointDerives.eqRefl _
  | trans =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        contextPrefixMotive]
      exact JointDerives.eqRefl _
  | leaf =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        contextPrefixMotive]
      exact JointDerives.eqRefl _
  | branch =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        contextPrefixMotive]
      exact JointDerives.eqRefl _
  | selectHere | selectThere | partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        contextPrefixMotive]
      exact JointDerives.eqRefl _

private theorem contextPrefixNilCase :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (contextPrefixMotive (V := []))
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  rw [contextNilTerm_eq, contextPrefixInstantiated]
  unfold prefixBody prefixCoreAt
  simp only [rename_nilTerm]
  apply JointDerives.allIntro
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  let x : Expr [ctx, ctx] ctx := .var (.tail ctx (.head (V := []) ctx))
  let y : Expr [ctx, ctx] ctx := .var (.head (V := [ctx]) ctx)
  let H : List (Form sig [ctx, ctx]) := perm x y :: []
  have premise : JointDerives contextFamily .free H (perm x y) :=
    JointDerives.hyp (List.Mem.head _)
  have leftEq := jointAppendNilAt (mode := .free)
    (H := H) (V := [ctx, ctx]) x
  have rightEq := jointAppendNilAt (mode := .free)
    (H := H) (V := [ctx, ctx]) y
  exact perm_replace_right (family := contextFamily) (JointDerives.eqSymm rightEq)
    (perm_replace_left (family := contextFamily) (JointDerives.eqSymm leftEq)
      premise)

private theorem contextPrefixConsCase :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (contextPrefixMotive (V := []))
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  let a0 : Expr [item, ctx] item := .var (.head (V := [ctx]) item)
  let tail0 : Expr [item, ctx] ctx :=
    .var (.tail item (.head (V := []) ctx))
  let Hfields : List (Form sig [item, ctx]) :=
    Form.constructorHypothesis grammar (contextPrefixMotive (V := []))
      (Node.original .contextCons)
      (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (contextPrefixMotive (V := []))
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
        Form.renameList (Ren.weaken item)
          (Form.renameList (Ren.weaken ctx) [])
  have ih0 : JointDerives contextFamily .free Hfields
      (Form.instantiateUnder [item, ctx] tail0
        (contextPrefixMotive (V := []) ctx)) :=
    JointDerives.hyp (List.Mem.head _)
  rw [contextPrefixInstantiated [item, ctx] tail0] at ih0
  rw [contextConsTerm_eq]
  change JointDerives contextFamily .free Hfields
    (Form.instantiateUnder [item, ctx] (cons a0 tail0)
      (contextPrefixMotive (V := []) ctx))
  rw [contextPrefixInstantiated [item, ctx] (cons a0 tail0)]
  unfold prefixBody
  apply JointDerives.allIntro
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  let a2 : Expr [ctx, ctx, item, ctx] item :=
    Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) a0)
  let tail2 : Expr [ctx, ctx, item, ctx] ctx :=
    Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) tail0)
  let x : Expr [ctx, ctx, item, ctx] ctx :=
    .var (.tail ctx (.head (V := [item, ctx]) ctx))
  let y : Expr [ctx, ctx, item, ctx] ctx :=
    .var (.head (V := [ctx, item, ctx]) ctx)
  let H2 : List (Form sig [ctx, ctx, item, ctx]) :=
    perm x y ::
      Form.renameList (Ren.weaken ctx)
        (Form.renameList (Ren.weaken ctx) Hfields)
  have ih1 := JointDerives.rename (family := contextFamily) (mode := .free)
    (Ren.weaken ctx) ih0
  rw [rename_prefixBody] at ih1
  have ih2 := JointDerives.rename (family := contextFamily) (mode := .free)
    (Ren.weaken ctx) ih1
  rw [rename_prefixBody] at ih2
  have premise : JointDerives contextFamily .free H2 (perm x y) :=
    JointDerives.hyp (List.Mem.head _)
  have ih2W := JointDerives.weaken (extra := perm x y) ih2
  have atX := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := _) x ih2W
  have atY := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := _) y atX
  unfold Form.openBinder at atY
  rw [subst_open_prefixCore] at atY
  have tailPerm := JointDerives.impElim atY premise
  have kept := contextKeepApply (H := H2) a2
    (appendExpr tail2 x) (appendExpr tail2 y) tailPerm
  have leftEq := jointAppendConsAt (mode := .free)
    (H := H2) (V := [ctx, ctx, item, ctx]) a2 tail2 x
  have rightEq := jointAppendConsAt (mode := .free)
    (H := H2) (V := [ctx, ctx, item, ctx]) a2 tail2 y
  simp only [rename_cons_weaken_twice]
  exact perm_replace_right (family := contextFamily)
    (JointDerives.eqSymm rightEq)
    (perm_replace_left (family := contextFamily)
      (JointDerives.eqSymm leftEq) kept)

theorem jointCommonPrefixAll :
    JointDerives contextFamily .free []
      (.all ctx (contextPrefixMotive (V := []) ctx)) := by
  apply JointDerives.induct (family := contextFamily) (mode := .free) (H := [])
    (contextPrefixMotive (V := []))
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact contextPrefixNilCase
      | contextCons => exact contextPrefixConsCase
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom | formulaOne |
        formulaTensor | formulaLolli | formulaConj | formulaPlus | formulaTop |
        formulaZero | formulaBang =>
          exact contextIdentityCase _ (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch |
      selectHere | selectThere | partEmpty | partLeft | partRight =>
      exact contextIdentityCase _ (by intro equal; cases equal)

theorem jointCommonPrefix (common : Expr [] ctx) :
    JointDerives contextFamily .free [] (prefixBody common) := by
  have opened := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := contextPrefixMotive (V := []) ctx)
    common jointCommonPrefixAll
  rw [open_contextPrefixMotive] at opened
  exact opened

private theorem transport_empty {V : List Kind} {H : List (Form sig V)}
    {formula : Form sig V}
    (proof : JointDerives contextFamily .free [] formula) :
    JointDerives contextFamily .free H formula :=
  JointDerives.transport (family := contextFamily) (mode := .free)
    (H := []) (K := H)
    (fun {_formula} member => False.elim (List.not_mem_nil member)) proof

private theorem contextPrefixNilCaseAt {V : List Kind} :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (contextPrefixMotive (V := V))
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  change JointDerives contextFamily .free []
    (Form.instantiateUnder []
      (Form.constructorTerm (V := V) grammar
        (Node.original .contextNil)) (contextPrefixMotive (V := V) ctx))
  rw [contextNilTerm_eq, contextPrefixInstantiated]
  unfold prefixBody prefixCoreAt
  simp only [rename_nilTerm]
  apply JointDerives.allIntro
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  let x : Expr (ctx :: ctx :: V) ctx :=
    .var (.tail ctx (.head (V := V) ctx))
  let y : Expr (ctx :: ctx :: V) ctx :=
    .var (.head (V := ctx :: V) ctx)
  let H : List (Form sig (ctx :: ctx :: V)) := perm x y :: []
  have premise : JointDerives contextFamily .free H (perm x y) :=
    JointDerives.hyp (List.Mem.head _)
  have leftEq := jointAppendNilAt (mode := .free)
    (H := H) (V := ctx :: ctx :: V) x
  have rightEq := jointAppendNilAt (mode := .free)
    (H := H) (V := ctx :: ctx :: V) y
  exact perm_replace_right (family := contextFamily) (JointDerives.eqSymm rightEq)
    (perm_replace_left (family := contextFamily)
      (JointDerives.eqSymm leftEq) premise)

private theorem contextPrefixConsCaseAt {V : List Kind} :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (contextPrefixMotive (V := V))
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  let a0 : Expr ([item, ctx] ++ V) item :=
    .var (Var.inPrefix (V := V) [item, ctx] (Fin.mk 0 (by decide)))
  let tail0 : Expr ([item, ctx] ++ V) ctx :=
    .var (Var.inPrefix (V := V) [item, ctx] (Fin.mk 1 (by decide)))
  let Hfields : List (Form sig ([item, ctx] ++ V)) :=
    Form.constructorHypothesis grammar (contextPrefixMotive (V := V))
      (Node.original .contextCons)
      (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (contextPrefixMotive (V := V))
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
        Form.renameList (Ren.weaken item)
          (Form.renameList (Ren.weaken ctx) [])
  have ih0 : JointDerives contextFamily .free Hfields
      (Form.instantiateUnder [item, ctx] tail0
        (contextPrefixMotive (V := V) ctx)) :=
    JointDerives.hyp (List.Mem.head _)
  rw [contextPrefixInstantiated [item, ctx] tail0] at ih0
  rw [contextConsTerm_eq]
  change JointDerives contextFamily .free Hfields
    (Form.instantiateUnder [item, ctx] (cons a0 tail0)
      (contextPrefixMotive (V := V) ctx))
  rw [contextPrefixInstantiated [item, ctx] (cons a0 tail0)]
  unfold prefixBody
  apply JointDerives.allIntro
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  let a2 : Expr (ctx :: ctx :: [item, ctx] ++ V) item :=
    Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) a0)
  let tail2 : Expr (ctx :: ctx :: [item, ctx] ++ V) ctx :=
    Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) tail0)
  let x : Expr (ctx :: ctx :: [item, ctx] ++ V) ctx :=
    .var (.tail ctx (.head (V := [item, ctx] ++ V) ctx))
  let y : Expr (ctx :: ctx :: [item, ctx] ++ V) ctx :=
    .var (.head (V := ctx :: [item, ctx] ++ V) ctx)
  let H2 : List (Form sig (ctx :: ctx :: [item, ctx] ++ V)) :=
    perm x y ::
      Form.renameList (Ren.weaken ctx)
        (Form.renameList (Ren.weaken ctx) Hfields)
  have ih1 := JointDerives.rename (family := contextFamily) (mode := .free)
    (Ren.weaken ctx) ih0
  rw [rename_prefixBody] at ih1
  have ih2 := JointDerives.rename (family := contextFamily) (mode := .free)
    (Ren.weaken ctx) ih1
  rw [rename_prefixBody] at ih2
  have premise : JointDerives contextFamily .free H2 (perm x y) :=
    JointDerives.hyp (List.Mem.head _)
  have ih2W := JointDerives.weaken (extra := perm x y) ih2
  have atX := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := _) x ih2W
  have atY := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := _) y atX
  unfold Form.openBinder at atY
  rw [subst_open_prefixCore] at atY
  have tailPerm := JointDerives.impElim atY premise
  have kept := contextKeepApply (H := H2) a2
    (appendExpr tail2 x) (appendExpr tail2 y) tailPerm
  have leftEq := jointAppendConsAt (mode := .free)
    (H := H2) (V := ctx :: ctx :: [item, ctx] ++ V) a2 tail2 x
  have rightEq := jointAppendConsAt (mode := .free)
    (H := H2) (V := ctx :: ctx :: [item, ctx] ++ V) a2 tail2 y
  simp only [rename_cons_weaken_twice]
  exact perm_replace_right (family := contextFamily)
    (JointDerives.eqSymm rightEq)
    (perm_replace_left (family := contextFamily)
      (JointDerives.eqSymm leftEq) kept)

theorem jointCommonPrefixAllAt {V : List Kind} :
    JointDerives contextFamily .free []
      (.all ctx (contextPrefixMotive (V := V) ctx)) := by
  apply JointDerives.induct (family := contextFamily) (mode := .free) (H := [])
    (contextPrefixMotive (V := V))
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact contextPrefixNilCaseAt (V := V)
      | contextCons => exact contextPrefixConsCaseAt (V := V)
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom | formulaOne |
        formulaTensor | formulaLolli | formulaConj | formulaPlus | formulaTop |
        formulaZero | formulaBang =>
          exact contextIdentityCase _ (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch |
      selectHere | selectThere | partEmpty | partLeft | partRight =>
      exact contextIdentityCase _ (by intro equal; cases equal)

theorem commonPrefixAt {V : List Kind} {H : List (Form sig V)}
    (p xs ys : Expr V ctx)
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H
      (perm (appendExpr p xs) (appendExpr p ys)) := by
  have all := transport_empty (H := H) (jointCommonPrefixAllAt (V := V))
  have atP := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := contextPrefixMotive (V := V) ctx) p all
  rw [open_contextPrefixMotive] at atP
  have atX := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := _) xs atP
  have atY := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := _) ys atX
  unfold Form.openBinder at atY
  rw [subst_open_prefixCore] at atY
  exact JointDerives.impElim atY proof

private def symmetricCoreAt (V : List Kind) : Form sig (ctx :: ctx :: V) :=
  let inner : Expr (ctx :: ctx :: V) ctx :=
    .var (.head (V := ctx :: V) ctx)
  let outer : Expr (ctx :: ctx :: V) ctx :=
    .var (.tail ctx (.head (V := V) ctx))
  .imp (perm inner outer) (perm outer inner)

private theorem subst_open_symmetricCore {V : List Kind}
    (xs ys : Expr V ctx) :
    Form.subst (Sub.head ctx xs)
      (Form.subst (Sub.lift ctx (Sub.head ctx ys)) (symmetricCoreAt V)) =
      .imp (perm xs ys) (perm ys xs) := by
  unfold symmetricCoreAt
  dsimp only
  simp only [Form.subst, subst_perm, Term.subst, Sub.lift, Sub.head]
  rw [subst_head_rename_weaken xs ys]

private def symmetricLawAt (V : List Kind) : Form sig V :=
  .all ctx (.all ctx (symmetricCoreAt V))

private theorem symmetricLawAt_nil : symmetricLawAt ([] : List Kind) =
    symmetricPermLaw := by
  unfold symmetricLawAt symmetricCoreAt symmetricPermLaw field
  dsimp only
  simp only [Var.inPrefix]
  rfl

private theorem rename_symmetricLaw {W : List Kind}
    (rho : Ren ([] : List Kind) W) :
    Form.rename rho (symmetricLawAt []) = symmetricLawAt W := by
  unfold symmetricLawAt symmetricCoreAt
  simp only [Form.rename, rename_perm, Term.rename, Ren.lift]

theorem contextSymmetricApply {V : List Kind} {H : List (Form sig V)}
    {xs ys : Expr V ctx}
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H (perm ys xs) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have base0 : JointDerives contextFamily .free [] symmetricPermLaw :=
    liftOldJoint jointSymmetricPerm
  have base : JointDerives contextFamily .free [] (symmetricLawAt []) := by
    rw [symmetricLawAt_nil]
    exact base0
  have renamed := JointDerives.rename (family := contextFamily)
    (mode := .free) (V := []) (W := V) rho base
  rw [rename_symmetricLaw] at renamed
  have weakened := transport_empty (H := H) renamed
  have atOuter := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := .all ctx (symmetricCoreAt V)) ys weakened
  have atInner := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := Form.subst (Sub.lift ctx (Sub.head ctx ys))
      (symmetricCoreAt V)) xs atOuter
  unfold Form.openBinder at atInner
  rw [subst_open_symmetricCore] at atInner
  exact JointDerives.impElim atInner proof

private theorem appendRightNilIdentityCase (constructor : grammar.Constructor)
    (notContext : (grammar.resultSort constructor = ctx) -> False) :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (appendRightNilMotive (V := [])) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notContext rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             appendRightNilMotive]
           try exact JointDerives.eqRefl _)
  | empty =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        appendRightNilMotive]
      exact JointDerives.eqRefl _
  | keep =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        appendRightNilMotive]
      exact JointDerives.eqRefl _
  | swap =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        appendRightNilMotive]
      exact JointDerives.eqRefl _
  | trans =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        appendRightNilMotive]
      exact JointDerives.eqRefl _
  | leaf =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        appendRightNilMotive]
      exact JointDerives.eqRefl _
  | branch =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        appendRightNilMotive]
      exact JointDerives.eqRefl _
  | selectHere | selectThere | partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        appendRightNilMotive]
      exact JointDerives.eqRefl _

private theorem appendRightNilNilCase :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (appendRightNilMotive (V := []))
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  change JointDerives contextFamily .free []
    (Form.instantiateUnder []
      (Form.constructorTerm (V := []) grammar
        (Node.original .contextNil)) (appendRightNilMotive (V := []) ctx))
  rw [contextNilTerm_eq, appendRightNilInstantiated]
  exact jointAppendNilAt (mode := .free) (H := []) (V := []) nil

private theorem appendRightNilConsCase :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (appendRightNilMotive (V := []))
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  let a0 : Expr [item, ctx] item := .var (.head (V := [ctx]) item)
  let tail0 : Expr [item, ctx] ctx :=
    .var (.tail item (.head (V := []) ctx))
  let Hfields : List (Form sig [item, ctx]) :=
    Form.constructorHypothesis grammar (appendRightNilMotive (V := []))
      (Node.original .contextCons)
      (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (appendRightNilMotive (V := []))
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
        Form.renameList (Ren.weaken item)
          (Form.renameList (Ren.weaken ctx) [])
  have ih0 : JointDerives contextFamily .free Hfields
      (Form.instantiateUnder [item, ctx] tail0
        (appendRightNilMotive (V := []) ctx)) :=
    JointDerives.hyp (List.Mem.head _)
  rw [appendRightNilInstantiated [item, ctx] tail0] at ih0
  rw [contextConsTerm_eq]
  change JointDerives contextFamily .free Hfields
    (Form.instantiateUnder [item, ctx] (cons a0 tail0)
      (appendRightNilMotive (V := []) ctx))
  rw [appendRightNilInstantiated [item, ctx] (cons a0 tail0)]
  have consEq := jointAppendConsAt (mode := .free) (H := Hfields)
    (V := [item, ctx]) a0 tail0 (nil (V := [item, ctx]))
  have tailCong := JointDerives.eqCongr (family := contextFamily)
    (mode := .free)
    (cons (Term.rename (Ren.weaken ctx) a0)
      (.var (.head (V := [item, ctx]) ctx))) ih0
  rw [open_cons_context a0 (appendExpr tail0 (nil (V := [item, ctx]))),
    open_cons_context a0 tail0] at tailCong
  exact JointDerives.eqTrans (family := contextFamily) consEq tailCong

theorem jointAppendRightNilAll :
    JointDerives contextFamily .free []
      (.all ctx (appendRightNilMotive (V := []) ctx)) := by
  apply JointDerives.induct (family := contextFamily) (mode := .free) (H := [])
    appendRightNilMotive
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact appendRightNilNilCase
      | contextCons => exact appendRightNilConsCase
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom | formulaOne |
        formulaTensor | formulaLolli | formulaConj | formulaPlus | formulaTop |
        formulaZero | formulaBang =>
          exact appendRightNilIdentityCase _ (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch |
      selectHere | selectThere | partEmpty | partLeft | partRight =>
      exact appendRightNilIdentityCase _ (by intro equal; cases equal)

private theorem rename_appendRightNilAll {W : List Kind}
    (rho : Ren ([] : List Kind) W) :
    Form.rename rho
        (.all ctx (appendRightNilMotive (V := []) ctx)) =
      .all ctx (appendRightNilMotive (V := W) ctx) := by
  unfold appendRightNilMotive
  simp only [Form.rename, rename_appendExprAt, rename_nilTerm, Term.rename,
    Ren.lift]

theorem appendRightNilAt {V : List Kind} {H : List (Form sig V)}
    (xs : Expr V ctx) :
    JointDerives contextFamily .free H
      (.eq (appendExpr xs (nil (V := V))) xs) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have renamed := JointDerives.rename (family := contextFamily)
    (mode := .free) (V := []) (W := V) rho jointAppendRightNilAll
  rw [rename_appendRightNilAll] at renamed
  have weakened := JointDerives.transport (family := contextFamily)
    (mode := .free) (H := []) (K := H)
    (fun {formula} member => False.elim (List.not_mem_nil member))
    renamed
  have opened := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := appendRightNilMotive (V := V) ctx)
    xs weakened
  rw [open_appendRightNilMotive] at opened
  exact opened

private def contextReflexiveLawAt (V : List Kind) : Form sig V :=
  .all ctx (perm (.var (.head (V := V) ctx))
    (.var (.head (V := V) ctx)))

private theorem rename_contextReflexiveLaw {W : List Kind}
    (rho : Ren ([] : List Kind) W) :
    Form.rename rho (contextReflexiveLawAt []) =
      contextReflexiveLawAt W := by
  unfold contextReflexiveLawAt
  simp only [Form.rename, rename_perm, Term.rename, Ren.lift]

private theorem open_contextReflexive {V : List Kind}
    (xs : Expr V ctx) :
    Form.openBinder xs
      (perm (.var (.head (V := V) ctx))
        (.var (.head (V := V) ctx))) = perm xs xs := by
  unfold Form.openBinder perm valid
  simp only [Form.subst, subst_call]
  rw [Term.subst_lift_weaken]
  simp only [Sub.lift, Sub.head, Term.subst]

theorem contextReflexiveAt {V : List Kind} {H : List (Form sig V)}
    (xs : Expr V ctx) :
    JointDerives contextFamily .free H (perm xs xs) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have base : JointDerives contextFamily .free []
      (contextReflexiveLawAt []) :=
    liftOldJoint jointContextReflexive
  have renamed := JointDerives.rename (family := contextFamily)
    (mode := .free) (V := []) (W := V) rho base
  rw [rename_contextReflexiveLaw] at renamed
  have weakened := JointDerives.transport (family := contextFamily)
    (mode := .free) (H := []) (K := H)
    (fun {formula} member => False.elim (List.not_mem_nil member))
    renamed
  have opened := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := perm (.var (.head (V := V) ctx))
      (.var (.head (V := V) ctx))) xs weakened
  rw [open_contextReflexive] at opened
  exact opened

private theorem rotateHeadIdentityCase {V : List Kind}
    (a : Expr V item) (q : Expr V ctx)
    (constructor : grammar.Constructor)
    (notContext : (grammar.resultSort constructor = ctx) -> False) :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (rotateHeadMotive a q) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notContext rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             rotateHeadMotive]
           try exact JointDerives.eqRefl _)
  | empty =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateHeadMotive]
      exact JointDerives.eqRefl _
  | keep =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateHeadMotive]
      exact JointDerives.eqRefl _
  | swap =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateHeadMotive]
      exact JointDerives.eqRefl _
  | trans =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateHeadMotive]
      exact JointDerives.eqRefl _
  | leaf =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateHeadMotive]
      exact JointDerives.eqRefl _
  | branch =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateHeadMotive]
      exact JointDerives.eqRefl _
  | selectHere | selectThere | partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateHeadMotive]
      exact JointDerives.eqRefl _

private theorem rotateHeadNilCase {V : List Kind}
    (a : Expr V item) (q : Expr V ctx) :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (rotateHeadMotive a q)
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  change JointDerives contextFamily .free []
    (Form.instantiateUnder []
      (Form.constructorTerm (V := V) grammar
        (Node.original .contextNil)) (rotateHeadMotive a q ctx))
  rw [contextNilTerm_eq, rotateHeadInstantiated]
  simp only [rename_under_nil]
  let H : List (Form sig V) := []
  have leftEq := jointAppendNilAt (mode := .free) (H := H) (V := V)
    (cons a q)
  have rightEq := jointAppendNilAt (mode := .free) (H := H) (V := V) q
  have rightCong := JointDerives.eqCongr (family := contextFamily)
    (mode := .free)
    (cons (Term.rename (Ren.weaken ctx) a)
      (.var (.head (V := V) ctx))) (JointDerives.eqSymm rightEq)
  rw [open_cons_context a q, open_cons_context a (appendExpr (nil (V := V)) q)]
    at rightCong
  have base := perm_replace_right (family := contextFamily) rightCong
    (contextReflexiveAt (H := H) (cons a q))
  exact perm_replace_left (family := contextFamily)
    (JointDerives.eqSymm leftEq) base

private theorem rotateHeadConsCase {V : List Kind}
    (a : Expr V item) (q : Expr V ctx) :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (rotateHeadMotive a q)
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  let a0 : Expr ([item, ctx] ++ V) item :=
    .var (Var.inPrefix (V := V) [item, ctx] (Fin.mk 0 (by decide)))
  let tail0 : Expr ([item, ctx] ++ V) ctx :=
    .var (Var.inPrefix (V := V) [item, ctx] (Fin.mk 1 (by decide)))
  let a2 : Expr ([item, ctx] ++ V) item :=
    Term.rename (fun _ entry => Var.under [item, ctx] entry) a
  let q2 : Expr ([item, ctx] ++ V) ctx :=
    Term.rename (fun _ entry => Var.under [item, ctx] entry) q
  let Hfields : List (Form sig ([item, ctx] ++ V)) :=
    Form.constructorHypothesis grammar (rotateHeadMotive a q)
      (Node.original .contextCons)
      (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (rotateHeadMotive a q)
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
        Form.renameList (Ren.weaken item)
          (Form.renameList (Ren.weaken ctx) [])
  have ih0 : JointDerives contextFamily .free Hfields
      (Form.instantiateUnder [item, ctx] tail0
        (rotateHeadMotive a q ctx)) :=
    JointDerives.hyp (List.Mem.head _)
  rw [rotateHeadInstantiated a q [item, ctx] tail0] at ih0
  rw [contextConsTerm_eq]
  change JointDerives contextFamily .free Hfields
    (Form.instantiateUnder [item, ctx] (cons a0 tail0)
      (rotateHeadMotive a q ctx))
  rw [rotateHeadInstantiated a q [item, ctx] (cons a0 tail0)]
  have kept := contextKeepApply (H := Hfields) a0
    (appendExpr tail0 (cons a2 q2))
    (cons a2 (appendExpr tail0 q2)) ih0
  have swapped := contextSwapApply (H := Hfields) a0 a2
    (appendExpr tail0 q2) (appendExpr tail0 q2)
    (contextReflexiveAt (H := Hfields) (appendExpr tail0 q2))
  have combined := contextTransApply (H := Hfields) kept swapped
  have leftEq := jointAppendConsAt (mode := .free) (H := Hfields)
    (V := [item, ctx] ++ V) a0 tail0 (cons a2 q2)
  have rightEq := jointAppendConsAt (mode := .free) (H := Hfields)
    (V := [item, ctx] ++ V) a0 tail0 q2
  have rightCong := JointDerives.eqCongr (family := contextFamily)
    (mode := .free)
    (cons (Term.rename (Ren.weaken ctx) a2)
      (.var (.head (V := [item, ctx] ++ V) ctx))) rightEq
  rw [open_cons_context a2 (appendExpr (cons a0 tail0) q2),
    open_cons_context a2 (cons a0 (appendExpr tail0 q2))] at rightCong
  have fixedRight := perm_replace_right (family := contextFamily)
    (JointDerives.eqSymm rightCong) combined
  exact perm_replace_left (family := contextFamily)
    (JointDerives.eqSymm leftEq) fixedRight

theorem jointRotateHeadAll {V : List Kind}
    (a : Expr V item) (q : Expr V ctx) :
    JointDerives contextFamily .free []
      (.all ctx (rotateHeadMotive a q ctx)) := by
  apply JointDerives.induct (family := contextFamily) (mode := .free) (H := [])
    (rotateHeadMotive a q)
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact rotateHeadNilCase a q
      | contextCons => exact rotateHeadConsCase a q
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom | formulaOne |
        formulaTensor | formulaLolli | formulaConj | formulaPlus | formulaTop |
        formulaZero | formulaBang =>
          exact rotateHeadIdentityCase a q _ (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch |
      selectHere | selectThere | partEmpty | partLeft | partRight =>
      exact rotateHeadIdentityCase a q _ (by intro equal; cases equal)

theorem rotateHead {V : List Kind}
    (a : Expr V item) (q xs : Expr V ctx) :
    JointDerives contextFamily .free []
      (perm (appendExpr xs (cons a q)) (cons a (appendExpr xs q))) := by
  have opened := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := rotateHeadMotive a q ctx) xs
    (jointRotateHeadAll a q)
  rw [open_rotateHeadMotive] at opened
  exact opened

private theorem rotateIdentityCase {V : List Kind}
    (xs : Expr V ctx) (constructor : grammar.Constructor)
    (notContext : (grammar.resultSort constructor = ctx) -> False) :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (rotateMotive xs) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notContext rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             rotateMotive]
           try exact JointDerives.eqRefl _)
  | empty =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateMotive]
      exact JointDerives.eqRefl _
  | keep =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateMotive]
      exact JointDerives.eqRefl _
  | swap =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateMotive]
      exact JointDerives.eqRefl _
  | trans =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateMotive]
      exact JointDerives.eqRefl _
  | leaf =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateMotive]
      exact JointDerives.eqRefl _
  | branch =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateMotive]
      exact JointDerives.eqRefl _
  | selectHere | selectThere | partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        rotateMotive]
      exact JointDerives.eqRefl _

private theorem rotateNilCase {V : List Kind} (xs : Expr V ctx) :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (rotateMotive xs)
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  change JointDerives contextFamily .free []
    (Form.instantiateUnder []
      (Form.constructorTerm (V := V) grammar
        (Node.original .contextNil)) (rotateMotive xs ctx))
  rw [contextNilTerm_eq, rotateInstantiated]
  simp only [rename_under_nil]
  let H : List (Form sig V) := []
  have leftEq := appendRightNilAt (H := H) xs
  have rightEq := jointAppendNilAt (mode := .free) (H := H) (V := V) xs
  have base := perm_replace_right (family := contextFamily)
    (JointDerives.eqSymm rightEq) (contextReflexiveAt (H := H) xs)
  exact perm_replace_left (family := contextFamily)
    (JointDerives.eqSymm leftEq) base

private theorem rotateConsCase {V : List Kind} (xs : Expr V ctx) :
    JointDerives contextFamily .free []
      (Form.inductionCase grammar (rotateMotive xs)
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  let a0 : Expr ([item, ctx] ++ V) item :=
    .var (Var.inPrefix (V := V) [item, ctx] (Fin.mk 0 (by decide)))
  let tail0 : Expr ([item, ctx] ++ V) ctx :=
    .var (Var.inPrefix (V := V) [item, ctx] (Fin.mk 1 (by decide)))
  let xs2 : Expr ([item, ctx] ++ V) ctx :=
    Term.rename (fun _ entry => Var.under [item, ctx] entry) xs
  let Hfields : List (Form sig ([item, ctx] ++ V)) :=
    Form.constructorHypothesis grammar (rotateMotive xs)
      (Node.original .contextCons)
      (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (rotateMotive xs)
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
        Form.renameList (Ren.weaken item)
          (Form.renameList (Ren.weaken ctx) [])
  have ih0 : JointDerives contextFamily .free Hfields
      (Form.instantiateUnder [item, ctx] tail0
        (rotateMotive xs ctx)) :=
    JointDerives.hyp (List.Mem.head _)
  rw [rotateInstantiated xs [item, ctx] tail0] at ih0
  rw [contextConsTerm_eq]
  change JointDerives contextFamily .free Hfields
    (Form.instantiateUnder [item, ctx] (cons a0 tail0)
      (rotateMotive xs ctx))
  rw [rotateInstantiated xs [item, ctx] (cons a0 tail0)]
  have first := rotateHead a0 tail0 xs2
  have firstH := JointDerives.transport (family := contextFamily)
    (mode := .free) (H := []) (K := Hfields)
    (fun {formula} member => False.elim (List.not_mem_nil member)) first
  have kept := contextKeepApply (H := Hfields) a0
    (appendExpr xs2 tail0) (appendExpr tail0 xs2) ih0
  have both := contextTransApply (H := Hfields) firstH kept
  have rightEq := jointAppendConsAt (mode := .free) (H := Hfields)
    (V := [item, ctx] ++ V) a0 tail0 xs2
  exact perm_replace_right (family := contextFamily)
    (JointDerives.eqSymm rightEq) both

theorem jointRotateAll {V : List Kind} (xs : Expr V ctx) :
    JointDerives contextFamily .free []
      (.all ctx (rotateMotive xs ctx)) := by
  apply JointDerives.induct (family := contextFamily) (mode := .free) (H := [])
    (rotateMotive xs)
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact rotateNilCase xs
      | contextCons => exact rotateConsCase xs
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom | formulaOne |
        formulaTensor | formulaLolli | formulaConj | formulaPlus | formulaTop |
        formulaZero | formulaBang =>
          exact rotateIdentityCase xs _ (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch |
      selectHere | selectThere | partEmpty | partLeft | partRight =>
      exact rotateIdentityCase xs _ (by intro equal; cases equal)

theorem rotate {V : List Kind} (xs q : Expr V ctx) :
    JointDerives contextFamily .free []
      (perm (appendExpr xs q) (appendExpr q xs)) := by
  have opened := JointDerives.allElim (family := contextFamily)
    (sort := ctx) (body := rotateMotive xs ctx) q (jointRotateAll xs)
  rw [open_rotateMotive] at opened
  exact opened

theorem commonSuffixAt {V : List Kind} {H : List (Form sig V)}
    (xs ys suffix : Expr V ctx)
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H
      (perm (appendExpr xs suffix) (appendExpr ys suffix)) := by
  have leftRot := transport_empty (H := H) (rotate xs suffix)
  have middle := commonPrefixAt (H := H) suffix xs ys proof
  have rightRot := transport_empty (H := H) (rotate ys suffix)
  have rightSym := contextSymmetricApply rightRot
  exact contextTransApply (H := H)
    (contextTransApply (H := H) leftRot middle) rightSym

end Logic.Reasoning.Specification.Propositional.PermutationTheory
