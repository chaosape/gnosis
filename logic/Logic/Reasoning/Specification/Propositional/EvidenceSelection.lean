import Logic.Reasoning.Specification.Propositional.EvidenceLaws

/-! Pullback of an exact occurrence selection through permutation evidence.
The proof inducts on the generated witness and keeps the residual permutation
as an explicit part of the result. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

private theorem rename_call {V W : List Kind} (rho : Ren V W)
    (p : Pass) (w : Expr V .witness) :
    Term.rename rho (call p w) = call p (Term.rename rho w) := by
  unfold call
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_lift_weaken_evidence {V W : List Kind}
    (rho : Ren V W) (sort : Kind) {result : Kind}
    (term : Term sig V result) :
    Term.rename (Ren.lift sort rho) (Term.rename (Ren.weaken sort) term) =
      Term.rename (Ren.weaken sort) (Term.rename rho term) := by
  rw [Term.rename_comp, Term.rename_comp]
  apply Term.rename_congr
  intro current entry
  rfl

private theorem subst_consEvidence {V W : List Kind} (sigma : Sub sig V W)
    (head : Expr V item) (tail : Expr V ctx) :
    Term.subst sigma (cons head tail) =
      cons (Term.subst sigma head) (Term.subst sigma tail) := by
  unfold cons
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem subst_permEvidence {V W : List Kind} (sigma : Sub sig V W)
    (left right : Expr V ctx) :
    Form.subst sigma (perm left right) =
      perm (Term.subst sigma left) (Term.subst sigma right) := by
  unfold perm valid
  simp only [Form.subst, subst_call]
  rw [Term.subst_lift_weaken .witness sigma left,
    Term.subst_lift_weaken .witness sigma right]
  rfl

private theorem subst_appendEvidence {V W : List Kind} (sigma : Sub sig V W)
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

private theorem rename_appendEvidence {V W : List Kind} (rho : Ren V W)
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

private theorem rename_nilEvidence {V W : List Kind} (rho : Ren V W) :
    Term.rename rho (nil (V := V)) = nil (V := W) := by
  unfold nil
  rw [Term.rename]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem rename_consEvidence {V W : List Kind} (rho : Ren V W)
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

private theorem open_cons_context_evidence {V : List Kind}
    (head : Expr V item) (tail : Expr V ctx) :
    Term.openBinder tail
      (cons (Term.rename (Ren.weaken ctx) head)
        (.var (.head (V := V) ctx))) = cons head tail := by
  unfold Term.openBinder cons
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ =>
      exact Term.open_weaken ctx tail head
  | Fin.mk 1 _ => rfl


private theorem subst_head_rename_weaken_evidence {V : List Kind}
    {sort result : Kind} (value : Term sig V sort)
    (term : Term sig V result) :
    Term.subst (Sub.head sort value) (Term.rename (Ren.weaken sort) term) =
      term := by
  exact Term.open_weaken sort value term

def pullbackAtBody {V : List Kind} (selected : Expr V item)
    (source target : Expr V ctx) : Form sig (ctx :: V) :=
  .conj
    (select (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) source)
      (.var (.head (V := V) ctx)))
    (perm (.var (.head (V := V) ctx))
      (Term.rename (Ren.weaken ctx) target))

def pullbackAt {V : List Kind} (selected : Expr V item)
    (source target : Expr V ctx) : Form sig V :=
  .ex ctx (pullbackAtBody selected source target)

private def selectAppendLeftBody {V : List Kind} (selected : Expr V item)
    (left right residual : Expr V ctx) : Form sig (ctx :: V) :=
  let value : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  .conj
    (select (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) left) value)
    (.eq (Term.rename (Ren.weaken ctx) residual)
      (appendExpr value (Term.rename (Ren.weaken ctx) right)))

private def selectAppendRightBody {V : List Kind} (selected : Expr V item)
    (left right residual : Expr V ctx) : Form sig (ctx :: V) :=
  let value : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  .conj
    (select (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) right) value)
    (.eq (Term.rename (Ren.weaken ctx) residual)
      (appendExpr (Term.rename (Ren.weaken ctx) left) value))

/-- A selection in an appended context occurs in exactly one side. The
displayed residual records the complete remaining context. -/
def selectAppend {V : List Kind} (selected : Expr V item)
    (left right residual : Expr V ctx) : Form sig V :=
  .disj
    (.ex ctx (selectAppendLeftBody selected left right residual))
    (.ex ctx (selectAppendRightBody selected left right residual))

private theorem open_selectAppendLeftBody {V : List Kind}
    (selected : Expr V item) (left right residual value : Expr V ctx) :
    Form.openBinder value
        (selectAppendLeftBody selected left right residual) =
      .conj (select selected left value)
        (.eq residual (appendExpr value right)) := by
  unfold selectAppendLeftBody Form.openBinder
  simp only [Form.subst, subst_selectFree, subst_appendEvidence,
    subst_head_rename_weaken_evidence]
  rfl

private theorem open_selectAppendRightBody {V : List Kind}
    (selected : Expr V item) (left right residual value : Expr V ctx) :
    Form.openBinder value
        (selectAppendRightBody selected left right residual) =
      .conj (select selected right value)
        (.eq residual (appendExpr left value)) := by
  unfold selectAppendRightBody Form.openBinder
  simp only [Form.subst, subst_selectFree, subst_appendEvidence,
    subst_head_rename_weaken_evidence]
  rfl

private theorem rename_selectAppend {V W : List Kind} (rho : Ren V W)
    (selected : Expr V item) (left right residual : Expr V ctx) :
    Form.rename rho (selectAppend selected left right residual) =
      selectAppend (Term.rename rho selected) (Term.rename rho left)
        (Term.rename rho right) (Term.rename rho residual) := by
  unfold selectAppend selectAppendLeftBody selectAppendRightBody
  simp only [Form.rename, rename_select, rename_appendEvidence,
    rename_lift_weaken_evidence, Term.rename]
  rfl

private theorem subst_selectAppend {V W : List Kind} (sigma : Sub sig V W)
    (selected : Expr V item) (left right residual : Expr V ctx) :
    Form.subst sigma (selectAppend selected left right residual) =
      selectAppend (Term.subst sigma selected) (Term.subst sigma left)
        (Term.subst sigma right) (Term.subst sigma residual) := by
  unfold selectAppend selectAppendLeftBody selectAppendRightBody
  simp only [Form.subst, subst_selectFree, subst_appendEvidence,
    Term.subst_lift_weaken]
  rfl

private theorem open_selectAppendResidual {V : List Kind}
    (selected : Expr V item) (left right residual : Expr V ctx) :
    Form.openBinder residual
        (selectAppend (Term.rename (Ren.weaken ctx) selected)
          (Term.rename (Ren.weaken ctx) left)
          (Term.rename (Ren.weaken ctx) right)
          (.var (.head (V := V) ctx))) =
      selectAppend selected left right residual := by
  unfold Form.openBinder
  rw [subst_selectAppend]
  simp only [subst_head_rename_weaken_evidence, Term.subst, Sub.head]

private theorem selectAppend_replace_right {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {selected : Expr V item}
    {left right oldResidual newResidual : Expr V ctx}
    (equal : JointDerives evidenceFamily mode H
      (.eq oldResidual newResidual))
    (proof : JointDerives evidenceFamily mode H
      (selectAppend selected left right oldResidual)) :
    JointDerives evidenceFamily mode H
      (selectAppend selected left right newResidual) := by
  let slot : Form sig (ctx :: V) :=
    selectAppend (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) left)
      (Term.rename (Ren.weaken ctx) right)
      (.var (.head (V := V) ctx))
  have atOld : JointDerives evidenceFamily mode H
      (Form.openBinder oldResidual slot) := by
    rw [open_selectAppendResidual]
    exact proof
  have replaced := JointDerives.eqReplace equal slot atOld
  rw [open_selectAppendResidual] at replaced
  exact replaced

private theorem selectAppend_under_head {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head selected : Expr V item)
    (left right residual : Expr V ctx)
    (proof : JointDerives evidenceFamily mode H
      (selectAppend selected left right residual)) :
    JointDerives evidenceFamily mode H
      (selectAppend selected (cons head left) right
        (cons head residual)) := by
  unfold selectAppend at proof
  unfold selectAppend
  apply JointDerives.disjElim (family := evidenceFamily) (mode := mode)
    (H := H)
    (left := .ex ctx (selectAppendLeftBody selected left right residual))
    (right := .ex ctx (selectAppendRightBody selected left right residual))
    (goal := .disj
      (.ex ctx (selectAppendLeftBody selected (cons head left)
        right (cons head residual)))
      (.ex ctx (selectAppendRightBody selected (cons head left)
        right (cons head residual))))
    proof
  case leftProof =>
    apply JointDerives.exElim (family := evidenceFamily) (mode := mode)
      (sort := ctx)
      (body := selectAppendLeftBody selected left right residual)
      (goal := .disj
        (.ex ctx (selectAppendLeftBody selected (cons head left)
          right (cons head residual)))
        (.ex ctx (selectAppendRightBody selected (cons head left)
          right (cons head residual))))
      (JointDerives.hyp (List.Mem.head _)) ?_
    change JointDerives evidenceFamily mode
      (selectAppendLeftBody selected left right residual ::
        Form.renameList (Ren.weaken ctx)
          (.ex ctx (selectAppendLeftBody selected left right residual) :: H))
      (Form.rename (Ren.weaken ctx)
        (selectAppend selected (cons head left) right (cons head residual)))
    rw [rename_selectAppend]
    unfold selectAppend
    apply JointDerives.disjIntroLeft
    apply JointDerives.exIntro (family := evidenceFamily) (mode := mode)
      (H := _) (sort := ctx)
      (body := selectAppendLeftBody
        (Term.rename (Ren.weaken ctx) selected)
        (Term.rename (Ren.weaken ctx) (cons head left))
        (Term.rename (Ren.weaken ctx) right)
        (Term.rename (Ren.weaken ctx) (cons head residual)))
      (term := cons (Term.rename (Ren.weaken ctx) head)
        (.var (.head (V := V) ctx)))
    rw [open_selectAppendLeftBody, rename_consEvidence, rename_consEvidence]
    let body := selectAppendLeftBody selected left right residual
    let originalEx : Form sig V :=
      .ex ctx (selectAppendLeftBody selected left right residual)
    let Hinner : List (Form sig (ctx :: V)) :=
      body :: Form.renameList (Ren.weaken ctx) (originalEx :: H)
    have bodyProof : JointDerives evidenceFamily mode Hinner body :=
      JointDerives.hyp (List.Mem.head _)
    simp only [body, selectAppendLeftBody] at bodyProof
    have selection := JointDerives.conjElimLeft bodyProof
    have residualEq := JointDerives.conjElimRight bodyProof
    have selectionHead := selectThere (mode := mode) (H := Hinner)
      (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) head)
      (Term.rename (Ren.weaken ctx) left)
      (.var (.head (V := V) ctx)) selection
    have appended := liftContextJoint
      (jointAppendConsAt (mode := mode) (H := Hinner)
        (V := ctx :: V) (Term.rename (Ren.weaken ctx) head)
        (.var (.head (V := V) ctx))
        (Term.rename (Ren.weaken ctx) right))
    have contextEq := JointDerives.eqCongr (family := evidenceFamily)
        (mode := mode)
        (cons (Term.rename (Ren.weaken ctx)
            (Term.rename (Ren.weaken ctx) head))
          (.var (.head (V := ctx :: V) ctx)))
        residualEq
    let weakenedHead : Expr (ctx :: V) item :=
      Term.rename (Ren.weaken ctx) head
    let weakenedResidual : Expr (ctx :: V) ctx :=
      appendExpr (.var (.head (V := V) ctx))
        (Term.rename (Ren.weaken ctx) right)
    have openedLeft := open_cons_context_evidence weakenedHead
      (Term.rename (Ren.weaken ctx) residual)
    have openedRight := open_cons_context_evidence weakenedHead weakenedResidual
    rw [openedLeft, openedRight] at contextEq
    have lhsEq := JointDerives.eqTrans contextEq
      (JointDerives.eqSymm appended)
    exact JointDerives.conjIntro selectionHead
      lhsEq
  case rightProof =>
    apply JointDerives.exElim (family := evidenceFamily) (mode := mode)
      (sort := ctx)
      (body := selectAppendRightBody selected left right residual)
      (goal := .disj
        (.ex ctx (selectAppendLeftBody selected (cons head left)
          right (cons head residual)))
        (.ex ctx (selectAppendRightBody selected (cons head left)
          right (cons head residual))))
      (JointDerives.hyp (List.Mem.head _)) ?_
    change JointDerives evidenceFamily mode
      (selectAppendRightBody selected left right residual ::
        Form.renameList (Ren.weaken ctx)
          (.ex ctx (selectAppendRightBody selected left right residual) :: H))
      (Form.rename (Ren.weaken ctx)
        (selectAppend selected (cons head left) right (cons head residual)))
    rw [rename_selectAppend]
    unfold selectAppend
    apply JointDerives.disjIntroRight
    apply JointDerives.exIntro (family := evidenceFamily) (mode := mode)
      (H := _) (sort := ctx)
      (body := selectAppendRightBody
        (Term.rename (Ren.weaken ctx) selected)
        (Term.rename (Ren.weaken ctx) (cons head left))
        (Term.rename (Ren.weaken ctx) right)
        (Term.rename (Ren.weaken ctx) (cons head residual)))
      (term := .var (.head (V := V) ctx))
    rw [open_selectAppendRightBody, rename_consEvidence, rename_consEvidence]
    let body := selectAppendRightBody selected left right residual
    let originalEx : Form sig V :=
      .ex ctx (selectAppendRightBody selected left right residual)
    let Hinner : List (Form sig (ctx :: V)) :=
      body :: Form.renameList (Ren.weaken ctx) (originalEx :: H)
    have bodyProof : JointDerives evidenceFamily mode Hinner body :=
      JointDerives.hyp (List.Mem.head _)
    simp only [body, selectAppendRightBody] at bodyProof
    have selection := JointDerives.conjElimLeft bodyProof
    have residualEq := JointDerives.conjElimRight bodyProof
    have appended := liftContextJoint
      (jointAppendConsAt (mode := mode) (H := Hinner)
        (V := ctx :: V) (Term.rename (Ren.weaken ctx) head)
        (Term.rename (Ren.weaken ctx) left)
        (.var (.head (V := V) ctx)))
    have contextEq := JointDerives.eqCongr (family := evidenceFamily)
        (mode := mode)
        (cons (Term.rename (Ren.weaken ctx)
            (Term.rename (Ren.weaken ctx) head))
          (.var (.head (V := ctx :: V) ctx)))
        residualEq
    let weakenedHead : Expr (ctx :: V) item :=
      Term.rename (Ren.weaken ctx) head
    let weakenedResidual : Expr (ctx :: V) ctx :=
      appendExpr (Term.rename (Ren.weaken ctx) left)
        (.var (.head (V := V) ctx))
    have openedLeft := open_cons_context_evidence weakenedHead
      (Term.rename (Ren.weaken ctx) residual)
    have openedRight := open_cons_context_evidence weakenedHead weakenedResidual
    rw [openedLeft, openedRight] at contextEq
    have lhsEq := JointDerives.eqTrans contextEq
      (JointDerives.eqSymm appended)
    exact JointDerives.conjIntro selection lhsEq

private def selectionAppendBody {V : List Kind}
    (selected : Expr V item) (right : Expr V ctx) :
    Form sig (ctx :: ctx :: V) :=
  let residual : Expr (ctx :: ctx :: V) ctx :=
    .var (.head (V := ctx :: V) ctx)
  let left : Expr (ctx :: ctx :: V) ctx :=
    .var (.tail ctx (.head (V := V) ctx))
  let selected' : Expr (ctx :: ctx :: V) item :=
    Term.rename (Ren.weaken ctx)
      (Term.rename (Ren.weaken ctx) selected)
  let right' : Expr (ctx :: ctx :: V) ctx :=
    Term.rename (Ren.weaken ctx)
      (Term.rename (Ren.weaken ctx) right)
  .imp
    (select selected' (appendExpr left right') residual)
    (selectAppend selected' left right' residual)

private def selectionAppendMotive {V : List Kind}
    (selected : Expr V item) (right : Expr V ctx) :
    forall sort : Kind, Form sig (sort :: V)
  | .data .context => .all ctx (selectionAppendBody selected right)
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem open_selectionAppendResidual {V : List Kind}
    (selected : Expr V item) (right : Expr V ctx)
    (residual : Expr (ctx :: V) ctx) :
    Form.openBinder residual
        (selectionAppendBody selected right) =
      let current : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
      let selected' := Term.rename (Ren.weaken ctx) selected
      let right' := Term.rename (Ren.weaken ctx) right
      .imp (select selected' (appendExpr current right') residual)
        (selectAppend selected' current right' residual) := by
  unfold selectionAppendBody Form.openBinder
  simp only [Form.subst, subst_selectFree, subst_selectAppend,
    subst_appendEvidence, Term.subst, Sub.head,
    subst_head_rename_weaken_evidence]

private theorem rename_selectionAppendMotive {V W : List Kind}
    (rho : Ren V W) (selected : Expr V item) (right : Expr V ctx) :
    Form.rename (Ren.lift ctx rho)
        (selectionAppendMotive selected right ctx) =
      selectionAppendMotive (Term.rename rho selected)
        (Term.rename rho right) ctx := by
  unfold selectionAppendMotive selectionAppendBody
  simp only [Form.rename, rename_select, rename_selectAppend,
    rename_appendEvidence, rename_lift_weaken_evidence, Term.rename,
    Ren.lift]

private theorem instantiateUnder_selectionAppendMotive {V : List Kind}
    (pre : List Kind) (left : Expr (pre ++ V) ctx)
    (selected : Expr V item) (right : Expr V ctx) :
    Form.instantiateUnder pre left
        (selectionAppendMotive selected right ctx) =
      let rho : Ren V (pre ++ V) := fun _ entry => Var.under pre entry
      .all ctx
        (let residual : Expr (ctx :: pre ++ V) ctx :=
          .var (.head (V := pre ++ V) ctx)
         let selected' := Term.rename (Ren.weaken ctx)
           (Term.rename rho selected)
         let left' := Term.rename (Ren.weaken ctx) left
         let right' := Term.rename (Ren.weaken ctx)
           (Term.rename rho right)
         .imp
           (select selected' (appendExpr left' right') residual)
           (selectAppend selected' left' right' residual)) := by
  unfold Form.instantiateUnder
  rw [rename_selectionAppendMotive]
  unfold Form.openBinder selectionAppendMotive selectionAppendBody
  simp only [Form.subst, subst_selectFree, subst_selectAppend,
    subst_appendEvidence, Term.subst, Sub.head, Sub.lift,
    Term.subst_lift_weaken,
    subst_head_rename_weaken_evidence]

private def selectionAppendApplyBody {V : List Kind}
    (selected : Expr V item) (right left : Expr V ctx) :
    Form sig (ctx :: V) :=
  .imp
    (select (Term.rename (Ren.weaken ctx) selected)
      (appendExpr (Term.rename (Ren.weaken ctx) left)
        (Term.rename (Ren.weaken ctx) right))
      (.var (.head (V := V) ctx)))
    (selectAppend (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) left)
      (Term.rename (Ren.weaken ctx) right)
      (.var (.head (V := V) ctx)))

private def selectionAppendAt {V : List Kind}
    (selected : Expr V item) (right left : Expr V ctx) : Form sig V :=
  .all ctx (selectionAppendApplyBody selected right left)

private theorem instantiateUnder_selectionAppendAt {V : List Kind}
    (pre : List Kind) (left : Expr (pre ++ V) ctx)
    (selected : Expr V item) (right : Expr V ctx) :
    Form.instantiateUnder pre left
        (selectionAppendMotive selected right ctx) =
      selectionAppendAt (Term.rename
          (fun _ entry => Var.under pre entry) selected)
        (Term.rename (fun _ entry => Var.under pre entry) right)
        left := by
  rw [instantiateUnder_selectionAppendMotive]
  rfl

private theorem rename_selectionAppendAt {V W : List Kind}
    (rho : Ren V W) (selected : Expr V item)
    (right left : Expr V ctx) :
    Form.rename rho (selectionAppendAt selected right left) =
      selectionAppendAt (Term.rename rho selected)
        (Term.rename rho right) (Term.rename rho left) := by
  unfold selectionAppendAt
  change Form.all ctx
      (Form.rename (Ren.lift ctx rho)
        (selectionAppendApplyBody selected right left)) = _
  unfold selectionAppendApplyBody
  simp only [Form.rename, rename_select, rename_selectAppend,
    rename_appendEvidence, rename_lift_weaken_evidence, Term.rename]
  rfl

private theorem open_selectionAppendAt {V : List Kind}
    (selected : Expr V item) (right left residual : Expr V ctx) :
    Form.openBinder residual
        (selectionAppendApplyBody selected right left) =
      .imp
        (select selected (appendExpr left right) residual)
        (selectAppend selected left right residual) := by
  unfold selectionAppendApplyBody Form.openBinder
  simp only [Form.subst, subst_selectFree, subst_selectAppend,
    subst_appendEvidence, Term.subst, Sub.head,
    subst_head_rename_weaken_evidence]

private theorem rename_pullbackAt {V W : List Kind} (rho : Ren V W)
    (selected : Expr V item) (source target : Expr V ctx) :
    Form.rename rho (pullbackAt selected source target) =
      pullbackAt (Term.rename rho selected) (Term.rename rho source)
        (Term.rename rho target) := by
  unfold pullbackAt
  change Form.ex ctx
      (Form.rename (Ren.lift ctx rho) (pullbackAtBody selected source target)) =
    Form.ex ctx
      (pullbackAtBody (Term.rename rho selected)
        (Term.rename rho source) (Term.rename rho target))
  unfold pullbackAtBody
  simp only [Form.rename, rename_select, rename_perm,
    rename_lift_weaken_evidence]
  rfl

private theorem subst_pullbackAt {V W : List Kind} (sigma : Sub sig V W)
    (selected : Expr V item) (source target : Expr V ctx) :
    Form.subst sigma (pullbackAt selected source target) =
      pullbackAt (Term.subst sigma selected) (Term.subst sigma source)
        (Term.subst sigma target) := by
  unfold pullbackAt
  change Form.ex ctx
      (Form.subst (Sub.lift ctx sigma)
        (pullbackAtBody selected source target)) =
    Form.ex ctx
      (pullbackAtBody (Term.subst sigma selected)
        (Term.subst sigma source) (Term.subst sigma target))
  unfold pullbackAtBody
  simp only [Form.subst, subst_selectFree, subst_permEvidence,
    Term.subst_lift_weaken]
  rfl

private theorem open_pullbackAtBody {V : List Kind} (selected : Expr V item)
    (source target value : Expr V ctx) :
    Form.openBinder value (pullbackAtBody selected source target) =
      .conj (select selected source value) (perm value target) := by
  unfold pullbackAtBody Form.openBinder
  simp only [Form.subst, subst_selectFree, subst_permEvidence,
    subst_head_rename_weaken_evidence]
  rfl

private def pullbackMotive {V : List Kind} (selected : Expr V item) :
    forall sort : Kind, Form sig (sort :: V)
  | .witness =>
      let witness : Expr (ctx :: Kind.witness :: V) .witness :=
        .var (.tail ctx (.head (V := V) Kind.witness))
      let target : Expr (ctx :: Kind.witness :: V) ctx :=
        .var (.head (V := Kind.witness :: V) ctx)
      let selected' : Expr (ctx :: Kind.witness :: V) item :=
        Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken Kind.witness) selected)
      .all ctx
        (.imp (.eq (call .actual witness) (call .expected witness))
          (.imp (select selected' (call .target witness) target)
            (pullbackAt selected' (call .source witness) target)))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem open_selected_under_witness {V : List Kind}
    {sort : Kind} (witness : Expr V .witness) (term : Expr V sort) :
    Term.subst (Sub.lift ctx (Sub.head Kind.witness witness))
        (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken Kind.witness) term)) =
      Term.rename (Ren.weaken ctx) term := by
  rw [Term.subst_lift_weaken]
  exact congrArg (Term.rename (Ren.weaken ctx))
    (Term.open_weaken Kind.witness witness term)

private theorem open_witness_under_context {V : List Kind}
    (witness : Expr V .witness) :
    Term.subst (Sub.lift ctx (Sub.head Kind.witness witness))
        (Term.var (.tail ctx (.head (V := V) Kind.witness))) =
      Term.rename (Ren.weaken ctx) witness := by
  unfold Term.subst Sub.lift Sub.head Term.rename
  rfl

private theorem rename_selected_under_witness {V W : List Kind}
    {sort : Kind} (rho : Ren V W) (term : Expr V sort) :
    Term.rename (Ren.lift ctx (Ren.lift Kind.witness rho))
        (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken Kind.witness) term)) =
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken Kind.witness) (Term.rename rho term)) := by
  let outer : Ren (ctx :: Kind.witness :: V) (ctx :: Kind.witness :: W) :=
    Ren.lift ctx (Ren.lift Kind.witness rho)
  let underCtx : Ren (Kind.witness :: V) (ctx :: Kind.witness :: V) :=
    Ren.weaken ctx
  let underWitness : Ren V (Kind.witness :: V) :=
    Ren.weaken Kind.witness
  let underCtxW : Ren (Kind.witness :: W) (ctx :: Kind.witness :: W) :=
    Ren.weaken ctx
  let underWitnessW : Ren W (Kind.witness :: W) :=
    Ren.weaken Kind.witness
  calc
    Term.rename outer
        (Term.rename underCtx (Term.rename underWitness term)) =
      Term.rename (Ren.comp outer underCtx)
        (Term.rename underWitness term) :=
        Term.rename_comp outer underCtx _
    _ = Term.rename
          (Ren.comp (Ren.comp outer underCtx) underWitness) term :=
        Term.rename_comp (Ren.comp outer underCtx) underWitness term
    _ = Term.rename
          (Ren.comp (Ren.comp underCtxW underWitnessW) rho) term := by
        apply Term.rename_congr
        intro sort entry
        rfl
    _ = Term.rename (Ren.comp underCtxW underWitnessW)
          (Term.rename rho term) := by
        exact (Term.rename_comp (Ren.comp underCtxW underWitnessW) rho term).symm
    _ = Term.rename underCtxW (Term.rename underWitnessW
          (Term.rename rho term)) :=
        (Term.rename_comp underCtxW underWitnessW _).symm

private def pullbackBodyAt {V : List Kind}
    (selected : Expr V item) (witness : Expr V .witness) :
    Form sig (ctx :: V) :=
  let witness' := Term.rename (Ren.weaken ctx) witness
  let selected' := Term.rename (Ren.weaken ctx) selected
  let target : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  .imp (.eq (call .actual witness') (call .expected witness'))
    (.imp (select selected' (call .target witness') target)
      (pullbackAt selected' (call .source witness') target))

private theorem open_pullbackMotive {V : List Kind}
    (witness : Expr V .witness) (selected : Expr V item) :
    Form.openBinder witness (pullbackMotive selected .witness) =
      .all ctx (pullbackBodyAt selected witness) := by
  unfold pullbackMotive pullbackBodyAt Form.openBinder
  simp only [Form.subst, subst_call, subst_selectFree,
    subst_pullbackAt, open_witness_under_context,
    open_selected_under_witness]
  rfl

private theorem rename_pullbackMotive {V W : List Kind} (rho : Ren V W)
    (selected : Expr V item) :
    Form.rename (Ren.lift Kind.witness rho)
        (pullbackMotive (V := V) selected .witness) =
      pullbackMotive (V := W) (Term.rename rho selected) .witness := by
  unfold pullbackMotive
  simp only [Form.rename, rename_call, rename_pullbackAt,
    rename_select, rename_selected_under_witness, Term.rename]
  rfl

private theorem rename_pullbackAll {V W : List Kind} (rho : Ren V W)
    (selected : Expr V item) (witness : Expr V .witness) :
    Form.rename rho (.all ctx (pullbackBodyAt selected witness)) =
      .all ctx
        (pullbackBodyAt (Term.rename rho selected)
          (Term.rename rho witness)) := by
  calc
    Form.rename rho (.all ctx (pullbackBodyAt selected witness)) =
        Form.rename rho
          (Form.openBinder witness (pullbackMotive selected .witness)) :=
        by rw [open_pullbackMotive]
    _ = Form.openBinder (Term.rename rho witness)
          (Form.rename (Ren.lift Kind.witness rho)
            (pullbackMotive selected .witness)) :=
        Form.openBinder_rename rho witness _
    _ = Form.openBinder (Term.rename rho witness)
          (pullbackMotive (Term.rename rho selected) .witness) :=
        by rw [rename_pullbackMotive]
    _ = .all ctx
          (pullbackBodyAt (Term.rename rho selected)
            (Term.rename rho witness)) :=
        open_pullbackMotive (Term.rename rho witness)
          (Term.rename rho selected)

private theorem instantiateUnder_pullbackMotive {V : List Kind}
    (pre : List Kind) (witness : Expr (pre ++ V) .witness)
    (selected : Expr V item) :
    Form.instantiateUnder pre witness
        (pullbackMotive (V := V) selected .witness) =
      let rho : Ren V (pre ++ V) :=
        fun _ entry => Var.under pre entry
      .all ctx (pullbackBodyAt (Term.rename rho selected) witness) := by
  unfold Form.instantiateUnder
  -- Rewrite the outer witness binder first, then its inner target binder.
  rw [rename_pullbackMotive]
  rw [open_pullbackMotive]

private theorem rename_instantiateUnder_pullbackMotive
    {V W : List Kind} (pre : List Kind) (rho : Ren (pre ++ V) W)
    (witness : Expr (pre ++ V) .witness) (selected : Expr V item) :
    Form.rename rho
        (Form.instantiateUnder pre witness
          (pullbackMotive (V := V) selected .witness)) =
      let rho0 : Ren V (pre ++ V) :=
        fun _ entry => Var.under pre entry
      .all ctx
        (pullbackBodyAt (Term.rename rho (Term.rename rho0 selected))
          (Term.rename rho witness)) := by
  rw [instantiateUnder_pullbackMotive]
  rw [rename_pullbackAll]

private theorem open_pullbackTarget {V : List Kind}
    (witness : Expr V .witness) (selected : Expr V item)
    (target : Expr V ctx) :
    Form.openBinder target (pullbackBodyAt selected witness) =
      .imp (.eq (call .actual witness) (call .expected witness))
        (.imp (select selected (call .target witness) target)
          (pullbackAt selected (call .source witness) target)) := by
  unfold pullbackBodyAt Form.openBinder
  simp only [Form.subst, subst_call, subst_selectFree,
    subst_pullbackAt]
  have witnessOpen : Term.subst (Sub.head ctx target)
      (Term.rename (Ren.weaken ctx) witness) = witness :=
    Term.open_weaken ctx target witness
  have selectedOpen : Term.subst (Sub.head ctx target)
      (Term.rename (Ren.weaken ctx) selected) = selected :=
    Term.open_weaken ctx target selected
  rw [witnessOpen, selectedOpen]
  rfl

private theorem rename_emptyWitness {V W : List Kind} (rho : Ren V W) :
    Term.rename rho (emptyWitnessTerm (V := V)) =
      emptyWitnessTerm (V := W) := by
  unfold emptyWitnessTerm Form.constructorTerm
  rw [Term.rename]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem rename_keepEvidence {V W : List Kind} (rho : Ren V W)
    (a : Expr V item) (witness : Expr V .witness) :
    Term.rename rho (keep a witness) =
      keep (Term.rename rho a) (Term.rename rho witness) := by
  unfold keep
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem rename_swapEvidence {V W : List Kind} (rho : Ren V W)
    (a b : Expr V item) (witness : Expr V .witness) :
    Term.rename rho (swap a b witness) =
      swap (Term.rename rho a) (Term.rename rho b)
        (Term.rename rho witness) := by
  unfold swap
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

private theorem rename_transEvidence {V W : List Kind} (rho : Ren V W)
    (middle : Expr V ctx) (left right : Expr V .witness) :
    Term.rename rho (PermutationTheory.trans middle left right) =
      PermutationTheory.trans (Term.rename rho middle)
        (Term.rename rho left) (Term.rename rho right) := by
  unfold PermutationTheory.trans
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

private theorem keepConstructorTermEvidence {V : List Kind} :
    Form.constructorTerm (V := V) grammar Node.keep =
      keep (.var (.head (V := Kind.witness :: V) item))
        (.var (.tail item (.head (V := V) Kind.witness))) := by
  dsimp only [Form.constructorTerm, keep, fields]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem swapConstructorTermEvidence {V : List Kind} :
    Form.constructorTerm (V := V) grammar Node.swap =
      swap (.var (.head (V := [item, Kind.witness] ++ V) item))
        (.var (.tail item (.head (V := [Kind.witness] ++ V) item)))
        (.var (.tail item (.tail item (.head (V := V) Kind.witness)))) := by
  dsimp only [Form.constructorTerm, swap, fields]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

private theorem transConstructorTermEvidence {V : List Kind} :
    Form.constructorTerm (V := V) grammar Node.trans =
      PermutationTheory.trans
        (.var (.head (V := [Kind.witness, Kind.witness] ++ V) ctx))
        (.var (.tail ctx (.head (V := [Kind.witness] ++ V) Kind.witness)))
        (.var (.tail ctx (.tail Kind.witness
          (.head (V := V) Kind.witness)))) := by
  dsimp only [Form.constructorTerm, PermutationTheory.trans, fields]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

private theorem contextNilTermEvidence {V : List Kind} :
    Form.constructorTerm (V := V) grammar
      (Node.original .contextNil) = nil (V := V) := by
  dsimp only [Form.constructorTerm, nil]
  congr 1
  funext index
  simp only [fields, List.map] at index
  exact Fin.elim0 index

private theorem contextConsTermEvidence {V : List Kind} :
    Form.constructorTerm (V := V) grammar
      (Node.original .contextCons) =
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

private theorem rename_under_nil {V : List Kind} {sort : Kind}
    (term : Expr V sort) :
    Term.rename (fun _ entry => Var.under ([] : List Kind) entry) term = term :=
  Term.rename_identity term

private theorem pullbackIntro {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source target residual : Expr V ctx)
    (selection : JointDerives evidenceFamily mode H
      (select selected source residual))
    (permutation : JointDerives evidenceFamily mode H
      (perm residual target)) :
    JointDerives evidenceFamily mode H (pullbackAt selected source target) := by
  unfold pullbackAt
  apply JointDerives.exIntro (family := evidenceFamily) (mode := mode)
    (H := H) (sort := ctx)
    (body := pullbackAtBody selected source target) (term := residual)
  rw [open_pullbackAtBody]
  exact JointDerives.conjIntro selection permutation

private theorem open_valid_head {V : List Kind}
    (witness : Expr V .witness) (xs ys : Expr V ctx) :
    Form.openBinder witness
      (valid (Term.var (Var.head (V := V) Kind.witness))
        (Term.rename (Ren.weaken Kind.witness) xs)
        (Term.rename (Ren.weaken Kind.witness) ys)) =
      valid witness xs ys := by
  unfold Form.openBinder valid
  simp only [Form.subst, subst_call]
  have xsOpen : Term.subst (Sub.head Kind.witness witness)
      (Term.rename (Ren.weaken Kind.witness) xs) = xs :=
    Term.open_weaken Kind.witness witness xs
  have ysOpen : Term.subst (Sub.head Kind.witness witness)
      (Term.rename (Ren.weaken Kind.witness) ys) = ys :=
    Term.open_weaken Kind.witness witness ys
  rw [xsOpen, ysOpen]
  rfl

private theorem validPerm {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {witness : Expr V .witness}
    {source target : Expr V ctx}
    (validity : JointDerives evidenceFamily mode H
      (valid witness source target)) :
    JointDerives evidenceFamily mode H (perm source target) := by
  unfold perm
  apply JointDerives.exIntro (family := evidenceFamily) (mode := mode)
    (H := H) (sort := Kind.witness)
    (body := valid (.var (.head (V := V) Kind.witness))
      (Term.rename (Ren.weaken Kind.witness) source)
      (Term.rename (Ren.weaken Kind.witness) target))
    (term := witness)
  rw [open_valid_head]
  exact validity

private theorem pullbackElim {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source target : Expr V ctx)
    (proof : JointDerives evidenceFamily mode H
      (pullbackAt selected source target))
    (goal : Form sig V)
    (branch : forall residual : Expr (ctx :: V) ctx,
      JointDerives evidenceFamily mode
        (pullbackAtBody (V := V) selected source target ::
          Form.renameList (Ren.weaken ctx) H)
        (select (Term.rename (Ren.weaken ctx) selected)
          (Term.rename (Ren.weaken ctx) source) residual) ->
      JointDerives evidenceFamily mode
        (pullbackAtBody (V := V) selected source target ::
          Form.renameList (Ren.weaken ctx) H)
        (perm residual (Term.rename (Ren.weaken ctx) target)) ->
      JointDerives evidenceFamily mode
        (pullbackAtBody (V := V) selected source target ::
          Form.renameList (Ren.weaken ctx) H)
        (Form.rename (Ren.weaken (V := V) ctx) goal)) :
    JointDerives evidenceFamily mode H goal :=
  JointDerives.exElim (family := evidenceFamily) (mode := mode) (H := H)
    (sort := ctx) (body := pullbackAtBody (V := V) selected source target)
    (goal := goal) proof (by
      let residual : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
      have bodyProof : JointDerives evidenceFamily mode
          (pullbackAtBody (V := V) selected source target ::
            Form.renameList (Ren.weaken ctx) H)
          (pullbackAtBody (V := V) selected source target) :=
        JointDerives.hyp (List.Mem.head _)
      have opened := bodyProof
      unfold pullbackAtBody at opened
      have selection : JointDerives evidenceFamily mode
          (pullbackAtBody (V := V) selected source target ::
            Form.renameList (Ren.weaken ctx) H)
          (select (Term.rename (Ren.weaken ctx) selected)
            (Term.rename (Ren.weaken ctx) source) residual) :=
        JointDerives.conjElimLeft opened
      have permutation : JointDerives evidenceFamily mode
          (pullbackAtBody (V := V) selected source target ::
            Form.renameList (Ren.weaken ctx) H)
          (perm residual (Term.rename (Ren.weaken ctx) target)) :=
        JointDerives.conjElimRight opened
      exact branch residual selection permutation)

private theorem pullbackReplaceSource {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    {source source' target : Expr V ctx}
    (equal : JointDerives evidenceFamily mode H (.eq source source'))
    (proof : JointDerives evidenceFamily mode H
      (pullbackAt selected source target)) :
    JointDerives evidenceFamily mode H
      (pullbackAt selected source' target) := by
  refine pullbackElim selected source target proof
    (pullbackAt selected source' target) ?_
  rw [rename_pullbackAt]
  intro residual selection permutation
  let body := pullbackAtBody (V := V) selected source target
  let Hinner := body :: Form.renameList (Ren.weaken ctx) H
  have equalRenamed := JointDerives.rename (family := evidenceFamily)
    (mode := mode) (Ren.weaken (V := V) ctx) equal
  have equalInner := JointDerives.weaken (extra := body) equalRenamed
  exact pullbackIntro (Term.rename (Ren.weaken ctx) selected)
    (Term.rename (Ren.weaken ctx) source')
    (Term.rename (Ren.weaken ctx) target) residual
    (select_replace_source (mode := mode) (H := Hinner) equalInner selection)
    permutation

private theorem labelZero_ne_succ {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (value : Expr V (Kind.data .label))
    (equal : JointDerives evidenceFamily mode H
      (.eq (labelZeroTerm (V := V)) (labelSuccTerm value))) :
    JointDerives evidenceFamily mode H (.false (V := V)) :=
  JointDerives.constructorClash
    (family := evidenceFamily) (mode := mode) (H := H)
    (Node.original .labelZero) (Node.original .labelSucc)
    (by intro same; cases same) rfl
    (fun index => nomatch index)
    (fun | Fin.mk 0 _ => value)
    equal

private theorem selectionNilFalse {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (residual : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H
      (select selected (nil (V := V)) residual)) :
    JointDerives evidenceFamily .free H (.false (V := V)) := by
  have selectedLength := selectionLengthFree selected (nil (V := V)) residual proof
  have nilLength := jointLengthNil (mode := .free) (H := H) (V := V)
  exact labelZero_ne_succ (lengthCall residual)
    (JointDerives.eqTrans (JointDerives.eqSymm nilLength) selectedLength)

private theorem weakenFromEmpty {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {formula : Form sig V}
    (proof : JointDerives evidenceFamily mode [] formula) :
    JointDerives evidenceFamily mode H formula := by
  induction H with
  | nil => exact proof
  | cons head tail induction =>
      exact JointDerives.weaken (extra := head) induction

private theorem liftPermutationEvidence {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {formula : Form sig V}
    (proof : JointDerives permutationFamily mode H formula) :
    JointDerives evidenceFamily mode H formula :=
  liftContextJoint (liftOldJoint proof)

private theorem keepEvidence {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (source target : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H (perm source target)) :
    JointDerives evidenceFamily .free H
      (perm (cons head source) (cons head target)) :=
  JointDerives.impElim
    (liftContextJoint (contextKeepImpAt (H := H) head source target)) proof

private theorem evidencePassEquation {V : List Kind} (pass : Pass) :
    JointDerives evidenceFamily .free []
      (.eq (call pass (emptyWitnessTerm (V := V)))
        (match pass with
         | .source | .target => nil (V := V)
         | .actual | .expected => leaf (V := V))) :=
  liftPermutationEvidence (basePassEquation (V := V) .free pass)

private theorem eqConsEvidence {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    {left right : Expr V ctx}
    (same : JointDerives evidenceFamily mode H (.eq left right)) :
    JointDerives evidenceFamily mode H
      (.eq (cons head left) (cons head right)) := by
  let context : Term sig (ctx :: V) ctx :=
    cons (Term.rename (Ren.weaken ctx) head)
      (.var (.head (V := V) ctx))
  have transported := JointDerives.eqCongr
    (family := evidenceFamily) (mode := mode) context same
  have opened : forall tail : Expr V ctx,
      Term.openBinder tail context = cons head tail := by
    intro tail
    unfold context cons Term.openBinder
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        change Term.subst (Sub.head ctx tail)
          (Term.rename (Ren.weaken ctx) head) = head
        exact subst_head_rename_weaken_evidence tail head
    | Fin.mk 1 _ => rfl
  simpa only [opened left, opened right] using transported

private theorem eqConsHeadEvidence {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (tail : Expr V ctx)
    {left right : Expr V item}
    (same : JointDerives evidenceFamily mode H (.eq left right)) :
    JointDerives evidenceFamily mode H
      (.eq (cons left tail) (cons right tail)) := by
  let context : Term sig (item :: V) ctx :=
    cons (.var (.head (V := V) item))
      (Term.rename (Ren.weaken item) tail)
  have transported := JointDerives.eqCongr
    (family := evidenceFamily) (mode := mode) context same
  have opened : forall head : Expr V item,
      Term.openBinder head context = cons head tail := by
    intro head
    unfold context cons Term.openBinder
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ =>
        change Term.subst (Sub.head item head)
          (Term.rename (Ren.weaken item) tail) = tail
        exact subst_head_rename_weaken_evidence head tail
  simpa only [opened left, opened right] using transported

private theorem pullbackIdentityCase {V : List Kind}
    (selected : Expr V item)
    (constructor : grammar.Constructor)
    (notWitness : grammar.resultSort constructor = Kind.witness -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (pullbackMotive selected) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notWitness rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             pullbackMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | selectHere | selectThere | partEmpty | partLeft |
      partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        pullbackMotive]
      exact JointDerives.eqRefl _
  | empty | keep | swap | trans =>
      exact False.elim (notWitness rfl)

private theorem pullbackEmptyCase {V : List Kind}
    (selected : Expr V item) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (pullbackMotive selected) Node.empty) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  simp [Form.quantifyFields]
  change JointDerives evidenceFamily .free []
    (Form.instantiateUnder [] (emptyWitnessTerm (V := V))
      (pullbackMotive selected .witness))
  rw [instantiateUnder_pullbackMotive]
  simp only [rename_under_nil]
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  let target : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  let witness : Expr (ctx :: V) .witness :=
    Term.rename (Ren.weaken ctx) (emptyWitnessTerm (V := V))
  let selected' : Expr (ctx :: V) item :=
    Term.rename (Ren.weaken ctx) selected
  let H : List (Form sig (ctx :: V)) :=
    select selected' (call .target witness) target ::
      .eq (call .actual witness) (call .expected witness) :: []
  have selectedAtTarget : JointDerives evidenceFamily .free H
      (select selected' (call .target witness) target) :=
    JointDerives.hyp (List.Mem.head _)
  have targetNil : JointDerives evidenceFamily .free H
      (.eq (call .target witness) (nil (V := ctx :: V))) :=
    by
      have base : JointDerives evidenceFamily .free H
          (.eq (call .target (emptyWitnessTerm (V := ctx :: V)))
            (nil (V := ctx :: V))) :=
        weakenFromEmpty (evidencePassEquation (V := ctx :: V) .target)
      simpa only [witness, rename_emptyWitness] using base
  have selectedAtNil := select_replace_source
    (mode := .free) (H := H) targetNil selectedAtTarget
  exact JointDerives.falseElim
    (selectionNilFalse selected' target selectedAtNil)

private theorem keepPullback {V : List Kind}
    {H : List (Form sig V)} (a : Expr V item)
    (selected : Expr V item) (child : Expr V .witness)
    (residual : Expr V ctx)
    (childIH : JointDerives evidenceFamily .free H
      (.all ctx (pullbackBodyAt selected child)))
    (childJoin : JointDerives evidenceFamily .free H
      (.eq (call .actual child) (call .expected child)))
    (selection : JointDerives evidenceFamily .free H
      (select selected (cons a (call .target child)) residual)) :
    JointDerives evidenceFamily .free H
      (pullbackAt selected (cons a (call .source child)) residual) := by
  have split := selectionConsFree selected (cons a (call .target child))
    residual a (call .target child) selection (JointDerives.eqRefl _)
  let left : Form sig V :=
    .conj (.eq selected a) (.eq residual (call .target child))
  apply JointDerives.disjElim (family := evidenceFamily) (mode := .free)
    (H := H) (left := left) (right := selectionConsTail selected a
      (call .target child) residual) (goal := pullbackAt selected
        (cons a (call .source child)) residual) split
  case leftProof =>
    let Hleft : List (Form sig V) := left :: H
    have leftProof : JointDerives evidenceFamily .free Hleft left :=
      JointDerives.hyp (List.Mem.head _)
    have selectedEq : JointDerives evidenceFamily .free Hleft
        (.eq selected a) := JointDerives.conjElimLeft leftProof
    have residualEq : JointDerives evidenceFamily .free Hleft
        (.eq residual (call .target child)) :=
      JointDerives.conjElimRight leftProof
    have atHead := selectHere (mode := .free) (H := Hleft) a
      (call .source child)
    have atSelected := select_replace_selected (mode := .free) (H := Hleft)
      (JointDerives.eqSymm selectedEq) atHead
    have childValidity : JointDerives evidenceFamily .free Hleft
        (valid child (call .source child) (call .target child)) := by
      have join := JointDerives.weaken (extra := left) childJoin
      exact JointDerives.conjIntro (JointDerives.eqRefl _)
        (JointDerives.conjIntro (JointDerives.eqRefl _) join)
    have childPerm := validPerm childValidity
    have residualPerm := perm_replace_right (family := evidenceFamily)
      (mode := .free) (H := Hleft) (JointDerives.eqSymm residualEq) childPerm
    have atSource := select_replace_source (mode := .free) (H := Hleft)
      (JointDerives.eqRefl (cons a (call .source child))) atSelected
    exact pullbackIntro selected (cons a (call .source child)) residual
      (call .source child) atSource residualPerm
  case rightProof =>
    let right : Form sig V :=
      selectionConsTail selected a (call .target child) residual
    let Hright : List (Form sig V) := right :: H
    have rightProof : JointDerives evidenceFamily .free Hright right :=
      JointDerives.hyp (List.Mem.head _)
    unfold selectionConsTail at rightProof
    refine JointDerives.exElim (family := evidenceFamily) (mode := .free)
      (H := Hright) (sort := ctx)
      (body := selectionConsTailBody selected a (call .target child) residual)
      (goal := pullbackAt selected (cons a (call .source child)) residual)
      rightProof ?_
    rw [rename_pullbackAt]
    rw [rename_consEvidence, rename_call]
    let tailWitness : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
    let selected' := Term.rename (Ren.weaken ctx) selected
    let a' := Term.rename (Ren.weaken ctx) a
    let child' := Term.rename (Ren.weaken ctx) child
    let residual' := Term.rename (Ren.weaken ctx) residual
    let body := selectionConsTailBody selected a (call .target child) residual
    let Hbranch : List (Form sig (ctx :: V)) :=
      body :: Form.renameList (Ren.weaken ctx) Hright
    have bodyProof : JointDerives evidenceFamily .free Hbranch body :=
      JointDerives.hyp (List.Mem.head _)
    dsimp only [body, selectionConsTailBody] at bodyProof
    have atTail : JointDerives evidenceFamily .free Hbranch
        (select (Term.rename (Ren.weaken ctx) selected)
          (Term.rename (Ren.weaken ctx) (call .target child))
          tailWitness) :=
      JointDerives.conjElimLeft bodyProof
    have atTailTarget : JointDerives evidenceFamily .free Hbranch
        (select selected' (call .target child') tailWitness) := by
      simpa only [selected', child', rename_call] using atTail
    have residualEq : JointDerives evidenceFamily .free Hbranch
        (.eq (Term.rename (Ren.weaken ctx) residual)
          (cons (Term.rename (Ren.weaken ctx) a) tailWitness)) :=
      JointDerives.conjElimRight bodyProof
    have ihRenamed := JointDerives.rename (family := evidenceFamily)
      (mode := .free) (Ren.weaken (V := V) ctx) childIH
    have joinRenamed := JointDerives.rename (family := evidenceFamily)
      (mode := .free) (Ren.weaken (V := V) ctx) childJoin
    rw [rename_pullbackAll (Ren.weaken (V := V) ctx)] at ihRenamed
    simp only [Form.rename, rename_call] at joinRenamed
    have ihBranch := JointDerives.weaken
      (extra := Form.rename (Ren.weaken ctx) right) ihRenamed
    have joinBranch := JointDerives.weaken
      (extra := Form.rename (Ren.weaken ctx) right) joinRenamed
    have ihBranch := JointDerives.weaken (extra := body) ihBranch
    have joinBranch := JointDerives.weaken (extra := body) joinBranch
    have atTarget := JointDerives.allElim (family := evidenceFamily)
      (mode := .free) (H := Hbranch)
      (body := pullbackBodyAt selected' child') tailWitness ihBranch
    rw [open_pullbackTarget child' selected' tailWitness] at atTarget
    have atChild : JointDerives evidenceFamily .free Hbranch
        (pullbackAt selected' (call .source child') tailWitness) :=
      JointDerives.impElim
        (JointDerives.impElim (family := evidenceFamily) (mode := .free)
          (H := Hbranch) atTarget joinBranch) atTailTarget
    refine pullbackElim selected' (call .source child') tailWitness atChild
      (pullbackAt selected' (cons a' (call .source child')) residual') ?_
    intro childResidual innerSelection innerPerm
    rw [rename_pullbackAt, rename_consEvidence, rename_call]
    let Hinner : List (Form sig (ctx :: ctx :: V)) :=
      pullbackAtBody (V := ctx :: V) selected' (call .source child') tailWitness ::
        Form.renameList (Ren.weaken ctx) Hbranch
    have innerSelection' : JointDerives evidenceFamily .free Hinner
        (select (Term.rename (Ren.weaken ctx) selected')
          (call .source (Term.rename (Ren.weaken ctx) child'))
          childResidual) := by
      simpa only [rename_call] using innerSelection
    have outerSelection : JointDerives evidenceFamily .free Hinner
        (select (Term.rename (Ren.weaken ctx) selected')
          (cons (Term.rename (Ren.weaken ctx) a')
            (call .source (Term.rename (Ren.weaken ctx) child')))
          (cons (Term.rename (Ren.weaken ctx) a') childResidual)) :=
      selectThere (mode := .free) (H := Hinner)
        (Term.rename (Ren.weaken ctx) selected')
        (Term.rename (Ren.weaken ctx) a')
        (call .source (Term.rename (Ren.weaken ctx) child'))
        childResidual innerSelection'
    have kept := keepEvidence (H := Hinner)
      (Term.rename (Ren.weaken ctx) a') childResidual
      (Term.rename (Ren.weaken ctx) tailWitness) innerPerm
    have residualEqRenamed := JointDerives.rename (family := evidenceFamily)
      (mode := .free) (Ren.weaken (V := ctx :: V) ctx) residualEq
    simp only [Form.rename, rename_consEvidence] at residualEqRenamed
    have residualEqInner := JointDerives.weaken
      (extra := pullbackAtBody (V := ctx :: V) selected'
        (call .source child') tailWitness) residualEqRenamed
    exact pullbackIntro
      (Term.rename (Ren.weaken ctx) selected')
      (cons (Term.rename (Ren.weaken ctx) a')
        (call .source (Term.rename (Ren.weaken ctx) child')))
      (Term.rename (Ren.weaken ctx) residual')
      (cons (Term.rename (Ren.weaken ctx) a') childResidual)
      outerSelection
      (perm_replace_right (family := evidenceFamily) (mode := .free)
        (H := Hinner) (JointDerives.eqSymm residualEqInner) kept)

private theorem swapPullback {V : List Kind}
    {H : List (Form sig V)} (a b selected : Expr V item)
    (child : Expr V .witness) (residual : Expr V ctx)
    (childIH : JointDerives evidenceFamily .free H
      (.all ctx (pullbackBodyAt selected child)))
    (childJoin : JointDerives evidenceFamily .free H
      (.eq (call .actual child) (call .expected child)))
    (selection : JointDerives evidenceFamily .free H
      (select selected
        (cons b (cons a (call .target child))) residual)) :
    JointDerives evidenceFamily .free H
      (pullbackAt selected
        (cons a (cons b (call .source child))) residual) := by
  have childValidity : JointDerives evidenceFamily .free H
      (valid child (call .source child) (call .target child)) :=
    JointDerives.conjIntro (JointDerives.eqRefl _)
      (JointDerives.conjIntro (JointDerives.eqRefl _) childJoin)
  have childPerm : JointDerives evidenceFamily .free H
      (perm (call .source child) (call .target child)) :=
    validPerm childValidity
  have outerSplit := selectionConsFree selected
    (cons b (cons a (call .target child))) residual b
    (cons a (call .target child)) selection (JointDerives.eqRefl _)
  let outerLeft : Form sig V :=
    .conj (.eq selected b) (.eq residual (cons a (call .target child)))
  apply JointDerives.disjElim (family := evidenceFamily) (mode := .free)
    (H := H) (left := outerLeft)
    (right := selectionConsTail selected b
      (cons a (call .target child)) residual)
    (goal := pullbackAt selected
      (cons a (cons b (call .source child))) residual)
    outerSplit
  case leftProof =>
    let Hleft : List (Form sig V) := outerLeft :: H
    have leftProof : JointDerives evidenceFamily .free Hleft outerLeft :=
      JointDerives.hyp (List.Mem.head _)
    have selectedEq : JointDerives evidenceFamily .free Hleft
        (.eq selected b) :=
      JointDerives.conjElimLeft leftProof
    have residualEq : JointDerives evidenceFamily .free Hleft
        (.eq residual (cons a (call .target child))) :=
      JointDerives.conjElimRight leftProof
    have atChild := selectThere (mode := .free) (H := Hleft)
      b a (cons b (call .source child)) (call .source child)
      (selectHere (mode := .free) (H := Hleft) b (call .source child))
    have atSelected := select_replace_selected (mode := .free) (H := Hleft)
      (JointDerives.eqSymm selectedEq) atChild
    have childPermLeft := JointDerives.weaken (extra := outerLeft) childPerm
    have kept := keepEvidence (H := Hleft) a
      (call .source child) (call .target child) childPermLeft
    have residualPerm := perm_replace_right (family := evidenceFamily)
      (mode := .free) (H := Hleft) (JointDerives.eqSymm residualEq) kept
    exact pullbackIntro selected
      (cons a (cons b (call .source child))) residual
      (cons a (call .source child)) atSelected residualPerm
  case rightProof =>
    let right := selectionConsTail selected b
      (cons a (call .target child)) residual
    let Hright : List (Form sig V) := right :: H
    have rightProof : JointDerives evidenceFamily .free Hright right :=
      JointDerives.hyp (List.Mem.head _)
    refine JointDerives.exElim (family := evidenceFamily) (mode := .free)
      (H := Hright) (sort := ctx)
      (body := selectionConsTailBody selected b
        (cons a (call .target child)) residual)
      (goal := pullbackAt selected
        (cons a (cons b (call .source child))) residual)
      rightProof ?_
    rw [rename_pullbackAt, rename_consEvidence, rename_consEvidence,
      rename_call]
    let outerResidual : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
    let selected' := Term.rename (Ren.weaken ctx) selected
    let a' := Term.rename (Ren.weaken ctx) a
    let b' := Term.rename (Ren.weaken ctx) b
    let child' := Term.rename (Ren.weaken ctx) child
    let residual' := Term.rename (Ren.weaken ctx) residual
    let body := selectionConsTailBody selected b
      (cons a (call .target child)) residual
    let Hbranch : List (Form sig (ctx :: V)) :=
      body :: Form.renameList (Ren.weaken ctx) Hright
    have bodyProof : JointDerives evidenceFamily .free Hbranch body :=
      JointDerives.hyp (List.Mem.head _)
    simp only [body, selectionConsTailBody, rename_call,
      rename_consEvidence] at bodyProof
    have bodyExpanded : JointDerives evidenceFamily .free Hbranch
        (.conj
          (select selected' (cons a' (call .target child')) outerResidual)
          (.eq residual' (cons b' outerResidual))) :=
      by simpa only [selected', a', child', residual', outerResidual,
        rename_call] using bodyProof
    have atTail : JointDerives evidenceFamily .free Hbranch
        (select selected' (cons a' (call .target child')) outerResidual) :=
      JointDerives.conjElimLeft bodyExpanded
    have residualOuter : JointDerives evidenceFamily .free Hbranch
        (.eq residual' (cons b' outerResidual)) :=
      JointDerives.conjElimRight bodyExpanded
    have childPermBase := JointDerives.weaken (extra := body)
      (JointDerives.rename (family := evidenceFamily) (mode := .free)
        (Ren.weaken (V := V) ctx)
        (JointDerives.weaken (extra := right) childPerm))
    simp only [Form.renameList, rename_perm, rename_call]
      at childPermBase
    have childJoinBase := JointDerives.weaken (extra := body)
      (JointDerives.rename (family := evidenceFamily) (mode := .free)
        (Ren.weaken (V := V) ctx)
        (JointDerives.weaken (extra := right) childJoin))
    simp only [Form.renameList, Form.rename, rename_call]
      at childJoinBase
    have childIHBase := JointDerives.weaken (extra := body)
      (JointDerives.rename (family := evidenceFamily) (mode := .free)
        (Ren.weaken (V := V) ctx)
        (JointDerives.weaken (extra := right) childIH))
    rw [rename_pullbackAll] at childIHBase
    simp only [Form.renameList] at childIHBase
    have innerSplit := selectionConsFree selected'
      (cons a' (call .target child')) outerResidual a'
      (call .target child') atTail (JointDerives.eqRefl _)
    let innerLeft : Form sig (ctx :: V) :=
      .conj (.eq selected' a') (.eq outerResidual (call .target child'))
    apply JointDerives.disjElim (family := evidenceFamily) (mode := .free)
      (H := Hbranch) (left := innerLeft)
      (right := selectionConsTail selected' a'
        (call .target child') outerResidual)
      (goal := pullbackAt selected'
        (cons a' (cons b' (call .source child'))) residual')
      innerSplit
    case leftProof =>
      let HinnerLeft : List (Form sig (ctx :: V)) := innerLeft :: Hbranch
      have leftProof : JointDerives evidenceFamily .free HinnerLeft innerLeft :=
        JointDerives.hyp (List.Mem.head _)
      have selectedEq : JointDerives evidenceFamily .free HinnerLeft
          (.eq selected' a') :=
        JointDerives.conjElimLeft leftProof
      have targetTailEq : JointDerives evidenceFamily .free HinnerLeft
          (.eq outerResidual (call .target child')) :=
        JointDerives.conjElimRight leftProof
      have atHead : JointDerives evidenceFamily .free HinnerLeft
          (select a' (cons a' (cons b' (call .source child')))
            (cons b' (call .source child'))) :=
        selectHere (mode := .free) (H := HinnerLeft) a'
          (cons b' (call .source child'))
      have atSelected := select_replace_selected (mode := .free)
        (H := HinnerLeft) (JointDerives.eqSymm selectedEq) atHead
      have childPermBranch := JointDerives.weaken (extra := innerLeft)
        childPermBase
      have kept := keepEvidence (H := HinnerLeft) b'
        (call .source child') (call .target child') childPermBranch
      have targetEq := eqConsEvidence (mode := .free) (H := HinnerLeft)
        b' targetTailEq
      have residualEq : JointDerives evidenceFamily .free HinnerLeft
          (.eq (cons b' (call .target child')) residual') :=
        JointDerives.eqTrans (JointDerives.eqSymm targetEq)
          (JointDerives.eqSymm
            (JointDerives.weaken (extra := innerLeft) residualOuter))
      have residualPerm := perm_replace_right (family := evidenceFamily)
        (mode := .free) (H := HinnerLeft) residualEq kept
      exact pullbackIntro selected'
        (cons a' (cons b' (call .source child'))) residual'
        (cons b' (call .source child')) atSelected residualPerm
    case rightProof =>
      let rightInner := selectionConsTail selected' a'
        (call .target child') outerResidual
      let HrightInner : List (Form sig (ctx :: V)) := rightInner :: Hbranch
      have rightProof : JointDerives evidenceFamily .free HrightInner
          rightInner :=
        JointDerives.hyp (List.Mem.head _)
      refine JointDerives.exElim (family := evidenceFamily) (mode := .free)
        (H := HrightInner) (sort := ctx)
        (body := selectionConsTailBody selected' a'
          (call .target child') outerResidual)
        (goal := pullbackAt selected'
          (cons a' (cons b' (call .source child'))) residual')
        rightProof ?_
      rw [rename_pullbackAt, rename_consEvidence, rename_consEvidence,
        rename_call]
      let tailResidual : Expr (ctx :: ctx :: V) ctx := .var (.head (V := ctx :: V) ctx)
      let selected'' := Term.rename (Ren.weaken ctx) selected'
      let a'' := Term.rename (Ren.weaken ctx) a'
      let b'' := Term.rename (Ren.weaken ctx) b'
      let child'' := Term.rename (Ren.weaken ctx) child'
      let residual'' := Term.rename (Ren.weaken ctx) residual'
      let tailBody := selectionConsTailBody selected' a'
        (call .target child') outerResidual
      let Htail : List (Form sig (ctx :: ctx :: V)) :=
        tailBody :: Form.renameList (Ren.weaken ctx) HrightInner
      have tailBodyProof : JointDerives evidenceFamily .free Htail tailBody :=
        JointDerives.hyp (List.Mem.head _)
      simp only [tailBody, selectionConsTailBody, rename_call]
        at tailBodyProof
      have atChildTarget : JointDerives evidenceFamily .free Htail
          (select selected'' (call .target child'') tailResidual) :=
        JointDerives.conjElimLeft tailBodyProof
      have tailEq : JointDerives evidenceFamily .free Htail
          (.eq (Term.rename (Ren.weaken ctx) outerResidual)
            (cons a'' tailResidual)) :=
        JointDerives.conjElimRight tailBodyProof
      have residualEqTail : JointDerives evidenceFamily .free Htail
          (.eq residual'' (cons b''
            (cons a'' tailResidual))) :=
        by
          have residualOuterTail := JointDerives.weaken (extra := tailBody)
            (JointDerives.rename (family := evidenceFamily) (mode := .free)
              (Ren.weaken (V := ctx :: V) ctx)
              (JointDerives.weaken (extra := rightInner) residualOuter))
          simp only [Form.renameList, Form.rename, rename_consEvidence]
            at residualOuterTail
          exact JointDerives.eqTrans residualOuterTail
            (eqConsEvidence (mode := .free) (H := Htail) b'' tailEq)
      have childIHBranch := JointDerives.weaken (extra := rightInner)
        childIHBase
      have childIHBranchRenamed := JointDerives.rename
        (family := evidenceFamily) (mode := .free)
        (Ren.weaken (V := ctx :: V) ctx) childIHBranch
      rw [rename_pullbackAll] at childIHBranchRenamed
      simp only [Form.renameList] at childIHBranchRenamed
      have ihTail := JointDerives.weaken (extra := tailBody)
        childIHBranchRenamed
      have childJoinBranch := JointDerives.weaken (extra := rightInner)
        childJoinBase
      have childJoinRenamed := JointDerives.rename
        (family := evidenceFamily) (mode := .free)
        (Ren.weaken (V := ctx :: V) ctx) childJoinBranch
      simp only [Form.renameList, Form.rename, rename_call]
        at childJoinRenamed
      have join := JointDerives.weaken (extra := tailBody) childJoinRenamed
      have ihInstantiated := JointDerives.allElim (family := evidenceFamily)
        (mode := .free) (H := Htail)
        (body := pullbackBodyAt selected'' child'') tailResidual ihTail
      rw [open_pullbackTarget child'' selected'' tailResidual]
        at ihInstantiated
      have atChild := JointDerives.impElim
        (JointDerives.impElim (family := evidenceFamily) (mode := .free)
          (H := Htail) ihInstantiated join) atChildTarget
      refine pullbackElim selected'' (call .source child'') tailResidual
        atChild (pullbackAt selected''
          (cons a'' (cons b'' (call .source child''))) residual'') ?_
      intro childResidual innerSelection innerPerm
      rw [rename_pullbackAt, rename_consEvidence, rename_consEvidence,
        rename_call]
      let Hinner : List (Form sig (ctx :: ctx :: ctx :: V)) :=
        pullbackAtBody (V := ctx :: ctx :: V) selected''
          (call .source child'') tailResidual ::
          Form.renameList (Ren.weaken ctx) Htail
      have innerSelection' : JointDerives evidenceFamily .free Hinner
          (select (Term.rename (Ren.weaken ctx) selected'')
            (call .source (Term.rename (Ren.weaken ctx) child''))
            childResidual) :=
        by simpa only [rename_call] using innerSelection
      have atSource := selectThere (mode := .free) (H := Hinner)
        (Term.rename (Ren.weaken ctx) selected'')
        (Term.rename (Ren.weaken ctx) a'')
        (cons (Term.rename (Ren.weaken ctx) b'')
          (call .source (Term.rename (Ren.weaken ctx) child'')))
        (cons (Term.rename (Ren.weaken ctx) b'') childResidual)
        (selectThere (mode := .free) (H := Hinner)
          (Term.rename (Ren.weaken ctx) selected'')
          (Term.rename (Ren.weaken ctx) b'')
          (call .source (Term.rename (Ren.weaken ctx) child''))
          childResidual innerSelection')
      have swapped := JointDerives.impElim
        (liftContextJoint (contextSwapImpAt (H := Hinner)
          (Term.rename (Ren.weaken ctx) a'')
          (Term.rename (Ren.weaken ctx) b'')
          childResidual (Term.rename (Ren.weaken ctx) tailResidual)))
        innerPerm
      have residualEqInner := JointDerives.rename (family := evidenceFamily)
        (mode := .free) (Ren.weaken (V := ctx :: ctx :: V) ctx) residualEqTail
      simp only [Form.rename, rename_consEvidence] at residualEqInner
      have residualEqFor := JointDerives.weaken
        (extra := pullbackAtBody (V := ctx :: ctx :: V) selected''
          (call .source child'') tailResidual) residualEqInner
      exact pullbackIntro (Term.rename (Ren.weaken ctx) selected'')
        (cons (Term.rename (Ren.weaken ctx) a'')
          (cons (Term.rename (Ren.weaken ctx) b'')
            (call .source (Term.rename (Ren.weaken ctx) child''))))
        (Term.rename (Ren.weaken ctx) residual'')
        (cons (Term.rename (Ren.weaken ctx) a'')
          (cons (Term.rename (Ren.weaken ctx) b'') childResidual))
        atSource
        (perm_replace_right (family := evidenceFamily) (mode := .free)
          (H := Hinner) (JointDerives.eqSymm residualEqFor) swapped)

private theorem transPullback {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (left right : Expr V .witness) (target : Expr V ctx)
    (leftIH : JointDerives evidenceFamily .free H
      (.all ctx (pullbackBodyAt selected left)))
    (rightIH : JointDerives evidenceFamily .free H
      (.all ctx (pullbackBodyAt selected right)))
    (leftJoin : JointDerives evidenceFamily .free H
      (.eq (call .actual left) (call .expected left)))
    (rightJoin : JointDerives evidenceFamily .free H
      (.eq (call .actual right) (call .expected right)))
    (middleEq : JointDerives evidenceFamily .free H
      (.eq (call .target left) (call .source right)))
    (selection : JointDerives evidenceFamily .free H
      (select selected (call .target right) target)) :
    JointDerives evidenceFamily .free H
      (pullbackAt selected (call .source left) target) := by
  have rightAll := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H)
    (body := pullbackBodyAt selected right) target rightIH
  rw [open_pullbackTarget right selected target] at rightAll
  have atRight := JointDerives.impElim
    (JointDerives.impElim (family := evidenceFamily) (mode := .free)
      (H := H) rightAll rightJoin) selection
  refine pullbackElim selected (call .source right) target atRight
    (pullbackAt selected (call .source left) target) ?_
  rw [rename_pullbackAt]
  intro rightResidual rightSelection rightPerm
  let rightBody := pullbackAtBody (V := V) selected
    (call .source right) target
  let Hinner : List (Form sig (ctx :: V)) :=
    rightBody :: Form.renameList (Ren.weaken ctx) H
  let selected' := Term.rename (Ren.weaken ctx) selected
  let left' := Term.rename (Ren.weaken ctx) left
  let right' := Term.rename (Ren.weaken ctx) right
  let target' := Term.rename (Ren.weaken ctx) target
  have leftRenamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (Ren.weaken (V := V) ctx) leftIH
  rw [rename_pullbackAll] at leftRenamed
  have leftInner := JointDerives.weaken (extra := rightBody) leftRenamed
  have leftJoinRenamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (Ren.weaken (V := V) ctx) leftJoin
  simp only [Form.rename, rename_call] at leftJoinRenamed
  have leftJoinInner := JointDerives.weaken (extra := rightBody)
    leftJoinRenamed
  have middleRenamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (Ren.weaken (V := V) ctx) middleEq
  simp only [Form.rename, rename_call] at middleRenamed
  have middleInner := JointDerives.weaken (extra := rightBody)
    middleRenamed
  have rightSelectionNorm : JointDerives evidenceFamily .free Hinner
      (select selected' (call .source right') rightResidual) :=
    by simpa only [rightBody, selected', right', rename_call] using rightSelection
  have rightSelectionAtLeft := select_replace_source (mode := .free)
    (H := Hinner) (JointDerives.eqSymm middleInner) rightSelectionNorm
  have leftAll := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := Hinner)
    (body := pullbackBodyAt selected' left') rightResidual leftInner
  rw [open_pullbackTarget left' selected' rightResidual] at leftAll
  have atLeft := JointDerives.impElim
    (JointDerives.impElim (family := evidenceFamily) (mode := .free)
      (H := Hinner) leftAll leftJoinInner) rightSelectionAtLeft
  rw [rename_call]
  refine pullbackElim selected' (call .source left') rightResidual atLeft
    (pullbackAt selected' (call .source left') target') ?_
  rw [rename_pullbackAt]
  intro leftResidual leftSelection leftPerm
  rw [rename_call]
  let leftBody := pullbackAtBody (V := ctx :: V) selected'
    (call .source left') rightResidual
  let HinnerTwo : List (Form sig (ctx :: ctx :: V)) :=
    leftBody :: Form.renameList (Ren.weaken ctx) Hinner
  have rightPermRenamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (Ren.weaken (V := ctx :: V) ctx) rightPerm
  have rightPermInner := JointDerives.weaken (extra := leftBody)
    rightPermRenamed
  simp only [Form.renameList, rename_perm]
    at rightPermInner
  have composed := JointDerives.impElim
    (JointDerives.impElim (liftContextJoint (contextTransImpAt (H := HinnerTwo)
      leftResidual (Term.rename (Ren.weaken ctx) rightResidual)
      (Term.rename (Ren.weaken ctx) target'))) leftPerm)
    rightPermInner
  simp only [rename_call] at leftSelection
  exact pullbackIntro (Term.rename (Ren.weaken ctx) selected')
    (call .source (Term.rename (Ren.weaken ctx) left'))
    (Term.rename (Ren.weaken ctx) target') leftResidual
    leftSelection composed

private theorem branchProjectionEvidence {V : List Kind}
    {H : List (Form sig V)} (projection : BranchProjection)
    {left right left' right' : Expr V ctx}
    {actual expected actual' expected' : Expr V .joins}
    (same : JointDerives evidenceFamily .free H
      (.eq (branch left right actual expected)
        (branch left' right' actual' expected'))) :
    JointDerives evidenceFamily .free H
      (.eq
        (branchProjectionValue projection left right actual expected)
        (branchProjectionValue projection left' right' actual' expected')) := by
  let context : Term sig (.joins :: V) projection.result :=
    projectionCall projection (.var (.head (V := V) .joins))
  have projected := JointDerives.eqCongr
    (family := evidenceFamily) (mode := .free) context same
  have opened : forall tree : Expr V .joins,
      Term.openBinder tree context = projectionCall projection tree := by
    intro tree
    unfold context projectionCall Term.openBinder
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
  rw [opened, opened] at projected
  have first := liftPermutationEvidence
    (projection_branch_equation (mode := .free) (H := H)
      projection left right actual expected)
  have second := liftPermutationEvidence
    (projection_branch_equation (mode := .free) (H := H)
      projection left' right' actual' expected')
  exact JointDerives.eqTrans (JointDerives.eqSymm first)
    (JointDerives.eqTrans projected second)

private theorem pullbackSwapCase {V : List Kind}
    (selected : Expr V item) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (pullbackMotive selected) Node.swap) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  rw [swapConstructorTermEvidence (V := V)]
  let pre : List Kind := [item, item, Kind.witness]
  let a0 : Expr (pre ++ V) item := .var (.head (V := [item, Kind.witness] ++ V) item)
  let b0 : Expr (pre ++ V) item :=
    .var (.tail item (.head (V := [Kind.witness] ++ V) item))
  let child0 : Expr (pre ++ V) Kind.witness :=
    .var (.tail item (.tail item (.head (V := V) Kind.witness)))
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder pre (swap a0 b0 child0)
      (pullbackMotive (V := V) selected .witness))
  rw [instantiateUnder_pullbackMotive]
  apply JointDerives.allIntro
  let rho : Ren (pre ++ V) (ctx :: pre ++ V) := Ren.weaken ctx
  let rho0 : Ren V (pre ++ V) := fun _ entry => Var.under pre entry
  let selectedBase := Term.rename rho0 selected
  let selectedHere := Term.rename rho selectedBase
  let aHere := Term.rename rho a0
  let bHere := Term.rename rho b0
  let childHere := Term.rename rho child0
  let witnessHere := Term.rename rho (swap a0 b0 child0)
  let target : Expr (ctx :: pre ++ V) ctx := .var (.head (V := pre ++ V) ctx)
  let rawIH := Form.constructorHypothesis grammar
    (pullbackMotive (V := V) selected) Node.swap
    (Fin.mk 2 (by simp [fields]))
  let H : List (Form sig (ctx :: pre ++ V)) :=
    select selectedHere (call .target witnessHere) target ::
      .eq (call .actual witnessHere) (call .expected witnessHere) ::
        Form.renameList (Ren.weaken ctx)
          (rawIH ::
            Form.constructorHypothesis grammar (pullbackMotive (V := V) selected)
                Node.swap (Fin.mk 1 (by simp [fields])) ::
              Form.constructorHypothesis grammar (pullbackMotive (V := V) selected)
                Node.swap (Fin.mk 0 (by simp [fields])) ::
                Form.renameList (Ren.weaken item)
                  (Form.renameList (Ren.weaken item)
                    (Form.renameList (Ren.weaken Kind.witness) [])))
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  change JointDerives evidenceFamily .free H
    (pullbackAt selectedHere
      (call .source witnessHere) target)
  have selectionWitness : JointDerives evidenceFamily .free H
      (select selectedHere (call .target witnessHere) target) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.head _)
  have selectionSwap : JointDerives evidenceFamily .free H
      (select selectedHere
        (call .target (swap aHere bHere childHere)) target) := by
    simpa only [selectedHere, aHere, bHere, childHere, witnessHere,
      rename_swapEvidence] using selectionWitness
  have targetEq : JointDerives evidenceFamily .free H
      (.eq (call .target (swap aHere bHere childHere))
        (cons bHere (cons aHere (call .target childHere)))) :=
    liftPermutationEvidence (swap_target_equation (mode := .free)
      aHere bHere childHere)
  have selectionCons := select_replace_source (mode := .free) (H := H)
    targetEq selectionSwap
  have joinParent : JointDerives evidenceFamily .free H
      (.eq (call .actual witnessHere) (call .expected witnessHere)) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.tail _ (List.Mem.head _))
  have actualEq : JointDerives evidenceFamily .free H
      (.eq (call .actual (swap aHere bHere childHere))
        (call .actual childHere)) :=
    liftPermutationEvidence (swap_actual_equation (mode := .free)
      aHere bHere childHere)
  have expectedEq : JointDerives evidenceFamily .free H
      (.eq (call .expected (swap aHere bHere childHere))
        (call .expected childHere)) :=
    liftPermutationEvidence (swap_expected_equation (mode := .free)
      aHere bHere childHere)
  have joinChild : JointDerives evidenceFamily .free H
      (.eq (call .actual childHere) (call .expected childHere)) := by
    have joinAtSwap : JointDerives evidenceFamily .free H
        (.eq (call .actual (swap aHere bHere childHere))
          (call .expected (swap aHere bHere childHere))) := by
      simpa only [witnessHere, rename_swapEvidence] using joinParent
    exact JointDerives.eqTrans (JointDerives.eqSymm actualEq)
      (JointDerives.eqTrans joinAtSwap expectedEq)
  have ihRaw : JointDerives evidenceFamily .free H (Form.rename rho rawIH) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have ihSource : JointDerives evidenceFamily .free H
      (Form.rename rho (Form.instantiateUnder pre child0
        (pullbackMotive (V := V) selected .witness))) := by
    dsimp only [pre, rawIH, Form.constructorHypothesis, fields]
    exact ihRaw
  rw [rename_instantiateUnder_pullbackMotive pre rho child0 selected]
    at ihSource
  have swapped := swapPullback aHere bHere selectedHere childHere target
    ihSource joinChild selectionCons
  have sourceEq : JointDerives evidenceFamily .free H
      (.eq (call .source (swap aHere bHere childHere))
        (cons aHere (cons bHere (call .source childHere)))) :=
    liftPermutationEvidence (swap_source_equation (mode := .free)
      aHere bHere childHere)
  have sourceRaw : JointDerives evidenceFamily .free H
      (.eq (call .source witnessHere)
        (cons aHere (cons bHere (call .source childHere)))) := by
    have witnessRewrite : witnessHere = swap aHere bHere childHere := by
      dsimp only [witnessHere, aHere, bHere, childHere]
      rw [rename_swapEvidence]
    rw [witnessRewrite]
    exact sourceEq
  have placed := pullbackReplaceSource selectedHere
    (JointDerives.eqSymm sourceRaw) swapped
  simpa only [pullbackBodyAt, selectedBase, selectedHere, aHere, bHere,
    childHere, witnessHere, target, rename_swapEvidence] using placed

private theorem pullbackTransCase {V : List Kind}
    (selected : Expr V item) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (pullbackMotive selected) Node.trans) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  rw [transConstructorTermEvidence (V := V)]
  let pre : List Kind := [ctx, Kind.witness, Kind.witness]
  let middle0 : Expr (pre ++ V) ctx := .var (.head (V := [Kind.witness, Kind.witness] ++ V) ctx)
  let left0 : Expr (pre ++ V) Kind.witness :=
    .var (.tail ctx (.head (V := [Kind.witness] ++ V) Kind.witness))
  let right0 : Expr (pre ++ V) Kind.witness :=
    .var (.tail ctx (.tail Kind.witness (.head (V := V) Kind.witness)))
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder pre
      (PermutationTheory.trans middle0 left0 right0)
      (pullbackMotive (V := V) selected .witness))
  rw [instantiateUnder_pullbackMotive]
  apply JointDerives.allIntro
  let rho : Ren (pre ++ V) (ctx :: pre ++ V) := Ren.weaken ctx
  let rho0 : Ren V (pre ++ V) := fun _ entry => Var.under pre entry
  let selectedBase := Term.rename rho0 selected
  let selectedHere := Term.rename rho selectedBase
  let middleHere := Term.rename rho middle0
  let leftHere := Term.rename rho left0
  let rightHere := Term.rename rho right0
  let witnessHere := Term.rename rho
    (PermutationTheory.trans middle0 left0 right0)
  let target : Expr (ctx :: pre ++ V) ctx := .var (.head (V := pre ++ V) ctx)
  let rawRight := Form.constructorHypothesis grammar
    (pullbackMotive (V := V) selected) Node.trans
    (Fin.mk 2 (by simp [fields]))
  let rawLeft := Form.constructorHypothesis grammar
    (pullbackMotive (V := V) selected) Node.trans
    (Fin.mk 1 (by simp [fields]))
  let H : List (Form sig (ctx :: pre ++ V)) :=
    select selectedHere (call .target witnessHere) target ::
      .eq (call .actual witnessHere) (call .expected witnessHere) ::
        Form.renameList (Ren.weaken ctx)
          (rawRight :: rawLeft ::
            Form.constructorHypothesis grammar (pullbackMotive (V := V) selected)
                Node.trans (Fin.mk 0 (by simp [fields])) ::
              Form.renameList (Ren.weaken ctx)
                (Form.renameList (Ren.weaken Kind.witness)
                  (Form.renameList (Ren.weaken Kind.witness) [])))
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  change JointDerives evidenceFamily .free H
    (pullbackAt selectedHere (call .source witnessHere) target)
  have selectionWitness : JointDerives evidenceFamily .free H
      (select selectedHere (call .target witnessHere) target) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.head _)
  have witnessRewrite : witnessHere =
      PermutationTheory.trans middleHere leftHere rightHere := by
    dsimp only [witnessHere, middleHere, leftHere, rightHere]
    rw [rename_transEvidence]
  have selectionTrans : JointDerives evidenceFamily .free H
      (select selectedHere
        (call .target (PermutationTheory.trans
          middleHere leftHere rightHere)) target) := by
    simpa only [selectedHere, middleHere, leftHere, rightHere,
      witnessRewrite] using selectionWitness
  have targetEq : JointDerives evidenceFamily .free H
      (.eq
        (call .target (PermutationTheory.trans
          middleHere leftHere rightHere))
        (call .target rightHere)) :=
    liftPermutationEvidence
      (trans_target_equation (mode := .free) middleHere leftHere rightHere)
  have selectionRight := select_replace_source (mode := .free) (H := H)
    targetEq selectionTrans
  have joinParent : JointDerives evidenceFamily .free H
      (.eq (call .actual witnessHere) (call .expected witnessHere)) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.tail _ (List.Mem.head _))
  have joinAtTrans : JointDerives evidenceFamily .free H
      (.eq
        (call .actual (PermutationTheory.trans
          middleHere leftHere rightHere))
        (call .expected (PermutationTheory.trans
          middleHere leftHere rightHere))) := by
    simpa only [witnessRewrite] using joinParent
  have actualEq : JointDerives evidenceFamily .free H
      (.eq
        (call .actual (PermutationTheory.trans
          middleHere leftHere rightHere))
        (branch (call .target leftHere) (call .source rightHere)
          (call .actual leftHere) (call .actual rightHere))) :=
    liftPermutationEvidence
      (trans_actual_equation (mode := .free) middleHere leftHere rightHere)
  have expectedEq : JointDerives evidenceFamily .free H
      (.eq
        (call .expected (PermutationTheory.trans
          middleHere leftHere rightHere))
        (branch middleHere middleHere
          (call .expected leftHere) (call .expected rightHere))) :=
    liftPermutationEvidence
      (trans_expected_equation (mode := .free) middleHere leftHere rightHere)
  have branchesEq : JointDerives evidenceFamily .free H
      (.eq
        (branch (call .target leftHere) (call .source rightHere)
          (call .actual leftHere) (call .actual rightHere))
        (branch middleHere middleHere
          (call .expected leftHere) (call .expected rightHere))) :=
    JointDerives.eqTrans (JointDerives.eqSymm actualEq)
      (JointDerives.eqTrans joinAtTrans expectedEq)
  have leftJoin := branchProjectionEvidence .actual branchesEq
  have rightJoin := branchProjectionEvidence .expected branchesEq
  have targetLeft := branchProjectionEvidence .left branchesEq
  have sourceRight := branchProjectionEvidence .right branchesEq
  have middleEq : JointDerives evidenceFamily .free H
      (.eq (call .target leftHere) (call .source rightHere)) :=
    JointDerives.eqTrans targetLeft (JointDerives.eqSymm sourceRight)
  have rightRaw : JointDerives evidenceFamily .free H (Form.rename rho rawRight) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have rightIH : JointDerives evidenceFamily .free H
      (Form.rename rho (Form.instantiateUnder pre right0
        (pullbackMotive (V := V) selected .witness))) := by
    dsimp only [pre, rawRight, Form.constructorHypothesis, fields]
    exact rightRaw
  rw [rename_instantiateUnder_pullbackMotive pre rho right0 selected]
    at rightIH
  have leftRaw : JointDerives evidenceFamily .free H (Form.rename rho rawLeft) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _))))
  have leftIH : JointDerives evidenceFamily .free H
      (Form.rename rho (Form.instantiateUnder pre left0
        (pullbackMotive (V := V) selected .witness))) := by
    dsimp only [pre, rawLeft, Form.constructorHypothesis, fields]
    exact leftRaw
  rw [rename_instantiateUnder_pullbackMotive pre rho left0 selected]
    at leftIH
  have pulled := transPullback selectedHere leftHere rightHere target
    leftIH rightIH leftJoin rightJoin middleEq selectionRight
  have sourceEq : JointDerives evidenceFamily .free H
      (.eq (call .source witnessHere) (call .source leftHere)) := by
    have base := liftPermutationEvidence
      (H := H)
      (trans_source_equation (mode := .free) (H := H)
        middleHere leftHere rightHere)
    simpa only [witnessRewrite] using base
  have placed := pullbackReplaceSource selectedHere
    (JointDerives.eqSymm sourceEq) pulled
  simpa only [pullbackBodyAt, selectedBase, selectedHere, middleHere,
    leftHere, rightHere, witnessHere, target, rename_transEvidence] using placed

private theorem pullbackKeepCase {V : List Kind}
    (selected : Expr V item) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (pullbackMotive selected) Node.keep) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  rw [keepConstructorTermEvidence (V := V)]
  let pre : List Kind := [item, Kind.witness]
  let a0 : Expr ([item, Kind.witness] ++ V) item :=
    .var (.inPrefix (V := V) [item, Kind.witness] (Fin.mk 0 (by decide)))
  let child0 : Expr ([item, Kind.witness] ++ V) .witness :=
    .var (.inPrefix (V := V) [item, Kind.witness] (Fin.mk 1 (by decide)))
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder pre (keep a0 child0)
      (pullbackMotive (V := V) selected .witness))
  rw [instantiateUnder_pullbackMotive]
  apply JointDerives.allIntro
  let rho : Ren (pre ++ V) (ctx :: pre ++ V) := Ren.weaken ctx
  let rho0 : Ren V (pre ++ V) :=
    fun _ entry => Var.under pre entry
  let selectedBase := Term.rename rho0 selected
  let selectedHere := Term.rename rho selectedBase
  let aHere := Term.rename rho a0
  let childHere := Term.rename rho child0
  let witnessHere := Term.rename rho (keep a0 child0)
  let target : Expr (ctx :: pre ++ V) ctx :=
    .var (.head (V := pre ++ V) ctx)
  let rawIH := Form.constructorHypothesis grammar
    (pullbackMotive (V := V) selected) Node.keep
    (Fin.mk 1 (by simp [fields]))
  let H : List (Form sig (ctx :: pre ++ V)) :=
    select selectedHere (call .target witnessHere) target ::
      .eq (call .actual witnessHere) (call .expected witnessHere) ::
        Form.renameList (Ren.weaken ctx)
          (Form.constructorHypothesis grammar (pullbackMotive (V := V) selected)
            Node.keep (Fin.mk 1 (by simp [fields])) ::
            Form.constructorHypothesis grammar (pullbackMotive (V := V) selected)
              Node.keep (Fin.mk 0 (by simp [fields])) ::
              Form.renameList (Ren.weaken item)
                (Form.renameList (Ren.weaken Kind.witness) []))
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  change JointDerives evidenceFamily .free H
    (pullbackAt selectedHere (call .source witnessHere) target)
  have selectionWitness : JointDerives evidenceFamily .free H
      (select selectedHere (call .target witnessHere) target) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.head _)
  have selectionKeep : JointDerives evidenceFamily .free H
      (select selectedHere (call .target (keep aHere childHere)) target) := by
    simpa only [selectedHere, aHere, childHere, witnessHere,
      rename_keepEvidence] using selectionWitness
  have targetEq : JointDerives evidenceFamily .free H
      (.eq (call .target (keep aHere childHere))
        (cons aHere (call .target childHere))) :=
    liftPermutationEvidence
      (keep_target_equation (mode := .free) aHere childHere)
  have selectionCons := select_replace_source
    (mode := .free) (H := H) targetEq selectionKeep
  have joinParent : JointDerives evidenceFamily .free H
      (.eq (call .actual witnessHere) (call .expected witnessHere)) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.tail _ (List.Mem.head _))
  have actualEq : JointDerives evidenceFamily .free H
      (.eq (call .actual (keep aHere childHere))
        (call .actual childHere)) :=
    liftPermutationEvidence
      (keep_actual_equation (mode := .free) aHere childHere)
  have expectedEq : JointDerives evidenceFamily .free H
      (.eq (call .expected (keep aHere childHere))
        (call .expected childHere)) :=
    liftPermutationEvidence
      (keep_expected_equation (mode := .free) aHere childHere)
  have joinChild : JointDerives evidenceFamily .free H
      (.eq (call .actual childHere) (call .expected childHere)) := by
    have joinAtKeep : JointDerives evidenceFamily .free H
        (.eq (call .actual (keep aHere childHere))
          (call .expected (keep aHere childHere))) := by
      simpa only [witnessHere, rename_keepEvidence] using joinParent
    exact JointDerives.eqTrans (JointDerives.eqSymm actualEq)
      (JointDerives.eqTrans joinAtKeep expectedEq)
  have ihRaw : JointDerives evidenceFamily .free H
      (Form.rename rho rawIH) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have ihSource : JointDerives evidenceFamily .free H
      (Form.rename rho
        (Form.instantiateUnder pre child0
          (pullbackMotive (V := V) selected .witness))) := by
    dsimp only [pre, rawIH, Form.constructorHypothesis, fields]
    exact ihRaw
  rw [rename_instantiateUnder_pullbackMotive pre rho child0 selected]
    at ihSource
  have kept := keepPullback aHere selectedHere childHere target
    ihSource joinChild selectionCons
  have sourceEq : JointDerives evidenceFamily .free H
      (.eq (call .source (keep aHere childHere))
        (cons aHere (call .source childHere))) :=
    liftPermutationEvidence
      (keep_source_equation (mode := .free) aHere childHere)
  have placed := pullbackReplaceSource selectedHere
    (JointDerives.eqSymm sourceEq) kept
  simpa only [pullbackBodyAt, selectedBase, selectedHere, aHere,
    childHere, witnessHere, target, rename_keepEvidence] using placed

private theorem pullbackAll {V : List Kind} (selected : Expr V item) :
    JointDerives evidenceFamily .free []
      (.all Kind.witness (pullbackMotive selected Kind.witness)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free)
    (H := []) (pullbackMotive selected)
  intro constructor
  cases constructor with
  | empty => exact pullbackEmptyCase selected
  | keep => exact pullbackKeepCase selected
  | swap => exact pullbackSwapCase selected
  | trans => exact pullbackTransCase selected
  | original symbol =>
      exact pullbackIdentityCase selected (Node.original symbol)
        (by intro equal; cases equal)
  | leaf | branch | selectHere | selectThere | partEmpty | partLeft |
      partRight =>
      exact pullbackIdentityCase selected _ (by intro equal; cases equal)

private theorem pullbackFromAll {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (witness : Expr V .witness) (target : Expr V ctx)
    (join : JointDerives evidenceFamily .free H
      (.eq (call .actual witness) (call .expected witness)))
    (selection : JointDerives evidenceFamily .free H
      (select selected (call .target witness) target)) :
    JointDerives evidenceFamily .free H
      (pullbackAt selected (call .source witness) target) := by
  have allWitness := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H)
    (body := pullbackMotive selected .witness) witness
    (weakenFromEmpty (H := H) (pullbackAll selected))
  rw [open_pullbackMotive witness selected] at allWitness
  have allTarget := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H)
    (body := pullbackBodyAt selected witness) target allWitness
  rw [open_pullbackTarget witness selected target] at allTarget
  exact JointDerives.impElim
    (JointDerives.impElim (family := evidenceFamily) (mode := .free)
      (H := H) allTarget join) selection

/-- A selection in a permuted context pulls back to the source context.
The returned residual still carries a displayed permutation to the original
residual. -/
theorem pullbackPermFree {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source target residual : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H
      (perm source target))
    (selection : JointDerives evidenceFamily .free H
      (select selected target residual)) :
    JointDerives evidenceFamily .free H
      (pullbackAt selected source residual) := by
  unfold perm at permutation
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := Kind.witness)
    (body := valid (.var (.head (V := V) Kind.witness))
      (Term.rename (Ren.weaken Kind.witness) source)
      (Term.rename (Ren.weaken Kind.witness) target))
    (goal := pullbackAt selected source residual) permutation ?_
  rw [rename_pullbackAt]
  let witness : Expr (Kind.witness :: V) Kind.witness :=
    .var (.head (V := V) Kind.witness)
  let selected' := Term.rename (Ren.weaken Kind.witness) selected
  let source' := Term.rename (Ren.weaken Kind.witness) source
  let target' := Term.rename (Ren.weaken Kind.witness) target
  let residual' := Term.rename (Ren.weaken Kind.witness) residual
  let Hvalid : List (Form sig (Kind.witness :: V)) :=
    valid witness source' target' ::
      Form.renameList (Ren.weaken Kind.witness) H
  have validity : JointDerives evidenceFamily .free Hvalid
      (valid witness source' target') :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := Hvalid)
      (List.Mem.head _)
  have sourceEq : JointDerives evidenceFamily .free Hvalid
      (.eq (call .source witness) source') :=
    JointDerives.conjElimLeft validity
  have targetEq : JointDerives evidenceFamily .free Hvalid
      (.eq (call .target witness) target') :=
    JointDerives.conjElimLeft (JointDerives.conjElimRight validity)
  have join : JointDerives evidenceFamily .free Hvalid
      (.eq (call .actual witness) (call .expected witness)) :=
    JointDerives.conjElimRight (JointDerives.conjElimRight validity)
  have selectionRenamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (Ren.weaken (V := V) Kind.witness) selection
  have selectionBranch : JointDerives evidenceFamily .free Hvalid
      (select selected' target' residual') :=
    by
      have weakened := JointDerives.weaken (extra := valid witness source' target')
        selectionRenamed
      simpa only [rename_select, rename_call, Hvalid, selected', target',
        residual', source'] using weakened
  have selectionAtWitness := select_replace_source (mode := .free)
    (H := Hvalid) (JointDerives.eqSymm targetEq) selectionBranch
  have pulled := pullbackFromAll selected' witness residual' join selectionAtWitness
  exact pullbackReplaceSource selected' sourceEq pulled

private theorem selectionAppendNilCase {V : List Kind}
    (selected : Expr V item) (right : Expr V ctx) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (selectionAppendMotive selected right)
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  change JointDerives evidenceFamily .free []
    (Form.instantiateUnder []
      (Form.constructorTerm (V := V) grammar
        (Node.original .contextNil))
      (selectionAppendMotive selected right ctx))
  rw [instantiateUnder_selectionAppendMotive]
  rw [contextNilTermEvidence]
  simp only [rename_under_nil]
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  let selected' := Term.rename (Ren.weaken ctx) selected
  let right' := Term.rename (Ren.weaken ctx) right
  let residual' : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  let H : List (Form sig (ctx :: V)) :=
    select selected' (appendExpr (nil (V := ctx :: V)) right') residual' :: []
  simp only [rename_nilEvidence, Form.renameList]
  change JointDerives evidenceFamily .free H
    (selectAppend selected' (nil (V := ctx :: V)) right' residual')
  have selection : JointDerives evidenceFamily .free H
      (select selected' (appendExpr (nil (V := ctx :: V)) right') residual') :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.head _)
  have nilEq : JointDerives evidenceFamily .free H
      (.eq (appendExpr (nil (V := ctx :: V)) right') right') :=
    liftContextJoint (jointAppendNilAt (mode := .free) (H := H)
      (V := ctx :: V) right')
  have atRight := select_replace_source (mode := .free) (H := H)
    nilEq selection
  unfold selectAppend
  apply JointDerives.disjIntroRight
  apply JointDerives.exIntro (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx)
    (body := selectAppendRightBody selected'
      (nil (V := ctx :: V)) right' residual')
    (term := residual')
  rw [open_selectAppendRightBody]
  have residualEq : JointDerives evidenceFamily .free H
      (.eq residual' (appendExpr (nil (V := ctx :: V)) residual')) :=
    JointDerives.eqSymm
      (liftContextJoint (jointAppendNilAt (mode := .free) (H := H)
        (V := ctx :: V) residual'))
  exact JointDerives.conjIntro atRight residualEq

private theorem selectionAppendIdentityCase {V : List Kind}
    (selected : Expr V item) (right : Expr V ctx)
    (constructor : grammar.Constructor)
    (notContext : grammar.resultSort constructor = ctx -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (selectionAppendMotive selected right) constructor) := by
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
             selectionAppendMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | empty | keep | swap | trans | selectHere | selectThere |
      partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        selectionAppendMotive]
      exact JointDerives.eqRefl _

private theorem selectionAppendConsCase {V : List Kind}
    (selected : Expr V item) (right : Expr V ctx) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (selectionAppendMotive selected right)
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  let pre : List Kind := [item, ctx]
  let a0 : Expr (pre ++ V) item :=
    .var (Var.inPrefix (V := V) pre
      (Fin.mk 0 (by decide)))
  let tail0 : Expr (pre ++ V) ctx :=
    .var (Var.inPrefix (V := V) pre
      (Fin.mk 1 (by decide)))
  let Hfields : List (Form sig (pre ++ V)) :=
    Form.constructorHypothesis grammar
        (selectionAppendMotive (V := V) selected right)
        (Node.original .contextCons)
        (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar
        (selectionAppendMotive (V := V) selected right)
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
      Form.renameList (Ren.weaken item)
        (Form.renameList (Ren.weaken ctx) [])
  have ih0 : JointDerives evidenceFamily .free Hfields
      (Form.instantiateUnder pre tail0
        (selectionAppendMotive (V := V) selected right ctx)) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free)
      (H := Hfields) (List.Mem.head _)
  rw [contextConsTermEvidence (V := V)]
  change JointDerives evidenceFamily .free Hfields
    (Form.instantiateUnder pre (cons a0 tail0)
      (selectionAppendMotive (V := V) selected right ctx))
  rw [instantiateUnder_selectionAppendMotive]
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  simp only [rename_consEvidence]
  let rho0 : Ren V (pre ++ V) :=
    fun _ entry => Var.under pre entry
  let rho : Ren (pre ++ V) (ctx :: pre ++ V) := Ren.weaken ctx
  let selectedHere := Term.rename rho (Term.rename rho0 selected)
  let rightHere := Term.rename rho (Term.rename rho0 right)
  let aHere := Term.rename rho a0
  let tailHere := Term.rename rho tail0
  let residualHere : Expr (ctx :: pre ++ V) ctx :=
    .var (.head (V := pre ++ V) ctx)
  let selectionPremise := select selectedHere
    (appendExpr (cons aHere tailHere) rightHere) residualHere
  let H : List (Form sig (ctx :: pre ++ V)) :=
    selectionPremise :: Form.renameList rho Hfields
  change JointDerives evidenceFamily .free H
    (selectAppend selectedHere (cons aHere tailHere) rightHere residualHere)
  rw [instantiateUnder_selectionAppendAt] at ih0
  change JointDerives evidenceFamily .free Hfields
    (selectionAppendAt (Term.rename rho0 selected)
      (Term.rename rho0 right) tail0) at ih0
  have ihRenamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) rho ih0
  rw [rename_selectionAppendAt] at ihRenamed
  have ihWeak := JointDerives.weaken (extra := selectionPremise) ihRenamed
  have ihAll : JointDerives evidenceFamily .free H
      (selectionAppendAt selectedHere rightHere tailHere) := by
    simpa only [selectedHere, rightHere, tailHere, rho0, rho] using ihWeak
  have selection : JointDerives evidenceFamily .free H selectionPremise :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free) (H := H)
      (List.Mem.head _)
  have appendEq := liftContextJoint
    (jointAppendConsAt (mode := .free) (H := H)
      (V := ctx :: pre ++ V) aHere tailHere rightHere)
  have atCons := select_replace_source (mode := .free) (H := H)
    appendEq selection
  have classified := selectionConsFree (H := H) selectedHere
    (appendExpr (cons aHere tailHere) rightHere) residualHere
    aHere (appendExpr tailHere rightHere) selection appendEq
  let hereCondition : Form sig (ctx :: pre ++ V) :=
    .conj (.eq selectedHere aHere)
      (.eq residualHere (appendExpr tailHere rightHere))
  let appendedTail := appendExpr tailHere rightHere
  apply JointDerives.disjElim (family := evidenceFamily) (mode := .free)
    (H := H) (left := hereCondition)
    (right := selectionConsTail selectedHere aHere appendedTail residualHere)
    (goal := selectAppend selectedHere (cons aHere tailHere)
      rightHere residualHere) classified
  case leftProof =>
    let Hhere := hereCondition :: H
    have condition : JointDerives evidenceFamily .free Hhere hereCondition :=
      JointDerives.hyp (List.Mem.head _)
    have selectedEq := JointDerives.conjElimLeft condition
    have residualEq := JointDerives.conjElimRight condition
    have here := selectHere (mode := .free) (H := Hhere)
      aHere tailHere
    have atSelected := select_replace_selected (mode := .free)
      (H := Hhere) (JointDerives.eqSymm selectedEq) here
    unfold selectAppend
    apply JointDerives.disjIntroLeft
    apply JointDerives.exIntro (family := evidenceFamily) (mode := .free)
      (H := Hhere) (sort := ctx)
      (body := selectAppendLeftBody selectedHere
        (cons aHere tailHere) rightHere residualHere)
      (term := tailHere)
    rw [open_selectAppendLeftBody]
    exact JointDerives.conjIntro atSelected residualEq
  case rightProof =>
    let rightCondition : Form sig (ctx :: pre ++ V) :=
      selectionConsTail selectedHere aHere appendedTail residualHere
    let Hright := rightCondition :: H
    apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
      (H := Hright) (sort := ctx)
      (body := selectionConsTailBody selectedHere aHere appendedTail residualHere)
      (goal := selectAppend selectedHere (cons aHere tailHere)
        rightHere residualHere)
      (JointDerives.hyp (family := evidenceFamily) (mode := .free)
        (H := Hright) (List.Mem.head _)) ?_
    rw [rename_selectAppend]
    simp only [rename_consEvidence]
    let value : Expr (ctx :: ctx :: pre ++ V) ctx :=
      .var (.head (V := ctx :: pre ++ V) ctx)
    let innerBody := selectionConsTailBody selectedHere
      aHere appendedTail residualHere
    let Hbranch := innerBody :: Form.renameList (Ren.weaken ctx) Hright
    change JointDerives evidenceFamily .free Hbranch
      (selectAppend (Term.rename (Ren.weaken ctx) selectedHere)
        (cons (Term.rename (Ren.weaken ctx) aHere)
          (Term.rename (Ren.weaken ctx) tailHere))
        (Term.rename (Ren.weaken ctx) rightHere)
        (Term.rename (Ren.weaken ctx) residualHere))
    have bodyProof : JointDerives evidenceFamily .free Hbranch innerBody :=
      JointDerives.hyp (family := evidenceFamily) (mode := .free)
        (H := Hbranch) (List.Mem.head _)
    have innerSelect := JointDerives.conjElimLeft bodyProof
    have innerResidual := JointDerives.conjElimRight bodyProof
    have ihRenamed := JointDerives.rename (family := evidenceFamily)
      (mode := .free) (Ren.weaken ctx) ihAll
    rw [rename_selectionAppendAt] at ihRenamed
    have ihRight := JointDerives.weaken
      (extra := Form.rename (Ren.weaken ctx) rightCondition) ihRenamed
    have ihBranch := JointDerives.weaken (extra := innerBody) ihRight
    have ihAt := JointDerives.allElim (family := evidenceFamily)
      (mode := .free) (H := Hbranch) (sort := ctx)
      (body := selectionAppendApplyBody
        (Term.rename (Ren.weaken ctx) selectedHere)
        (Term.rename (Ren.weaken ctx) rightHere)
        (Term.rename (Ren.weaken ctx) tailHere))
      value ihBranch
    rw [open_selectionAppendAt] at ihAt
    have innerSelectAppend : JointDerives evidenceFamily .free Hbranch
        (select (Term.rename (Ren.weaken ctx) selectedHere)
          (appendExpr (Term.rename (Ren.weaken ctx) tailHere)
            (Term.rename (Ren.weaken ctx) rightHere)) value) := by
      simpa only [appendedTail, rename_appendEvidence] using innerSelect
    have tailAppend := JointDerives.impElim ihAt innerSelectAppend
    have raised := selectAppend_under_head (mode := .free)
      (H := Hbranch) (Term.rename (Ren.weaken ctx) aHere)
      (Term.rename (Ren.weaken ctx) selectedHere)
      (Term.rename (Ren.weaken ctx) tailHere)
      (Term.rename (Ren.weaken ctx) rightHere) value tailAppend
    exact selectAppend_replace_right (mode := .free)
      (H := Hbranch) (JointDerives.eqSymm innerResidual) raised

private theorem selectionAppendAll {V : List Kind}
    (selected : Expr V item) (right : Expr V ctx) :
    JointDerives evidenceFamily .free []
      (.all ctx (selectionAppendMotive selected right ctx)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free)
    (H := []) (selectionAppendMotive selected right)
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact selectionAppendNilCase selected right
      | contextCons => exact selectionAppendConsCase selected right
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom |
          formulaOne | formulaTensor | formulaLolli | formulaConj |
          formulaPlus | formulaTop | formulaZero | formulaBang =>
          exact selectionAppendIdentityCase selected right _
            (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch | selectHere | selectThere |
      partEmpty | partLeft | partRight =>
      exact selectionAppendIdentityCase selected right _
        (by intro equal; cases equal)

private theorem open_selectionAppendMotive {V : List Kind}
    (selected : Expr V item) (right left : Expr V ctx) :
    Form.openBinder left
        (selectionAppendMotive selected right ctx) =
      selectionAppendAt selected right left := by
  have base := instantiateUnder_selectionAppendAt (V := V) [] left
    selected right
  unfold Form.instantiateUnder at base
  have liftIdentity :
      Ren.lift ctx (fun _ entry => Var.under ([] : List Kind) entry) =
        Ren.identity (ctx :: V) := by
    funext sort entry
    cases entry <;> rfl
  rw [liftIdentity, Form.rename_identity] at base
  rw [show (fun _ entry => Var.under ([] : List Kind) entry) =
      Ren.identity V from rfl, Term.rename_identity,
    Term.rename_identity] at base
  exact base

/-- A selection in an appended context admits the exact ordered append
decomposition. The selected occurrence remains in the side that contains it,
and the residual includes the entire other side. -/
theorem selectAppendFree {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (left right residual : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H
      (select selected (appendExpr left right) residual)) :
    JointDerives evidenceFamily .free H
      (selectAppend selected left right residual) := by
  have weakened : JointDerives evidenceFamily .free H
      (.all ctx (selectionAppendMotive selected right ctx)) :=
    weakenFromEmpty (selectionAppendAll selected right)
  have atLeft := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H) (sort := ctx)
    (body := selectionAppendMotive selected right ctx)
    left weakened
  rw [open_selectionAppendMotive] at atLeft
  have atResidual := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H) (sort := ctx)
    (body := selectionAppendApplyBody selected right left)
    residual atLeft
  rw [open_selectionAppendAt] at atResidual
  exact JointDerives.impElim atResidual proof

private def evidenceSymmetricCoreAt (V : List Kind) :
    Form sig (ctx :: ctx :: V) :=
  let inner : Expr (ctx :: ctx :: V) ctx :=
    .var (.head (V := ctx :: V) ctx)
  let outer : Expr (ctx :: ctx :: V) ctx :=
    .var (.tail ctx (.head (V := V) ctx))
  .imp (perm inner outer) (perm outer inner)

private theorem subst_open_evidenceSymmetricCore {V : List Kind}
    (xs ys : Expr V ctx) :
    Form.subst (Sub.head ctx xs)
      (Form.subst (Sub.lift ctx (Sub.head ctx ys))
        (evidenceSymmetricCoreAt V)) =
      .imp (perm xs ys) (perm ys xs) := by
  unfold evidenceSymmetricCoreAt
  dsimp only
  simp only [Form.subst, subst_permEvidence, Term.subst,
    Sub.lift, Sub.head]
  rw [subst_head_rename_weaken_evidence xs ys]

private def evidenceSymmetricLawAt (V : List Kind) : Form sig V :=
  .all ctx (.all ctx (evidenceSymmetricCoreAt V))

private theorem evidenceSymmetricLawAt_nil :
    evidenceSymmetricLawAt ([] : List Kind) = symmetricPermLaw := by
  unfold evidenceSymmetricLawAt evidenceSymmetricCoreAt symmetricPermLaw field
  dsimp only
  simp only [Var.inPrefix]
  rfl

private theorem rename_evidenceSymmetricLaw {W : List Kind}
    (rho : Ren ([] : List Kind) W) :
    Form.rename rho (evidenceSymmetricLawAt []) =
      evidenceSymmetricLawAt W := by
  unfold evidenceSymmetricLawAt evidenceSymmetricCoreAt
  simp only [Form.rename, rename_perm, Term.rename, Ren.lift]

private theorem evidenceSymmetricApply {V : List Kind}
    {H : List (Form sig V)} {xs ys : Expr V ctx}
    (proof : JointDerives evidenceFamily .free H (perm xs ys)) :
    JointDerives evidenceFamily .free H (perm ys xs) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have contextBase : JointDerives contextFamily .free [] symmetricPermLaw :=
    liftOldJoint jointSymmetricPerm
  have base0 : JointDerives evidenceFamily .free [] symmetricPermLaw :=
    liftContextJoint contextBase
  have base : JointDerives evidenceFamily .free []
      (evidenceSymmetricLawAt []) := by
    rw [evidenceSymmetricLawAt_nil]
    exact base0
  have renamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (V := []) (W := V) (H := []) rho base
  rw [rename_evidenceSymmetricLaw] at renamed
  have weakened := weakenFromEmpty (H := H) renamed
  have atOuter := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H) (sort := ctx)
    (body := .all ctx (evidenceSymmetricCoreAt V)) ys weakened
  have atInner := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H) (sort := ctx)
    (body := Form.subst (Sub.lift ctx (Sub.head ctx ys))
      (evidenceSymmetricCoreAt V)) xs atOuter
  unfold Form.openBinder at atInner
  rw [subst_open_evidenceSymmetricCore] at atInner
  exact JointDerives.impElim atInner proof

private theorem memberOfPullback {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source target : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H
      (pullbackAt selected source target)) :
    JointDerives evidenceFamily .free H (member selected source) := by
  unfold pullbackAt at proof
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx) (body := pullbackAtBody selected source target)
    (goal := member selected source) proof
  rw [rename_member]
  have bodyProof : JointDerives evidenceFamily .free
      (pullbackAtBody selected source target ::
        Form.renameList (Ren.weaken ctx) H)
      (pullbackAtBody selected source target) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free)
      (List.Mem.head _)
  exact memberOfSelect (mode := .free) _ _ _
    (JointDerives.conjElimLeft bodyProof)

/-- Permutation retains membership in the backward direction, with the
selected occurrence removed and all other occurrences kept. -/
theorem memberPullbackPerm {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source target : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H (perm source target))
    (membership : JointDerives evidenceFamily .free H
      (member selected target)) :
    JointDerives evidenceFamily .free H (member selected source) := by
  have existsSelection := selectOfMember (mode := .free) selected target membership
  let residual : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  let selected' := Term.rename (Ren.weaken ctx) selected
  let source' := Term.rename (Ren.weaken ctx) source
  let target' := Term.rename (Ren.weaken ctx) target
  let selectionBody := select selected' target' residual
  change JointDerives evidenceFamily .free H
    (.ex ctx selectionBody) at existsSelection
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx) (body := selectionBody)
    (goal := member selected source) existsSelection
  rw [rename_member]
  let Hbranch := selectionBody ::
    Form.renameList (Ren.weaken ctx) H
  have selection : JointDerives evidenceFamily .free Hbranch
      (select selected' target' residual) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free)
      (H := Hbranch) (List.Mem.head _)
  have permutation' : JointDerives evidenceFamily .free Hbranch
      (perm source' target') :=
    JointDerives.weaken (extra := selectionBody)
      (by
        simpa only [rename_perm] using
          JointDerives.rename (family := evidenceFamily) (mode := .free)
            (Ren.weaken ctx) permutation)
  exact memberOfPullback selected' source' residual
    (pullbackPermFree selected' source' target' residual
      permutation' selection)

/-- Permutation retains membership in the forward direction. -/
theorem memberPermForward {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source target : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H (perm source target))
    (membership : JointDerives evidenceFamily .free H
      (member selected source)) :
    JointDerives evidenceFamily .free H (member selected target) := by
  have existsSelection := selectOfMember (mode := .free) selected source membership
  let residual : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  let selected' := Term.rename (Ren.weaken ctx) selected
  let source' := Term.rename (Ren.weaken ctx) source
  let target' := Term.rename (Ren.weaken ctx) target
  let selectionBody := select selected' source' residual
  change JointDerives evidenceFamily .free H
    (.ex ctx selectionBody) at existsSelection
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx) (body := selectionBody)
    (goal := member selected target) existsSelection
  rw [rename_member]
  let Hbranch := selectionBody ::
    Form.renameList (Ren.weaken ctx) H
  have selection : JointDerives evidenceFamily .free Hbranch
      (select selected' source' residual) :=
    JointDerives.hyp (family := evidenceFamily) (mode := .free)
      (H := Hbranch) (List.Mem.head _)
  have permutation' : JointDerives evidenceFamily .free Hbranch
      (perm source' target') :=
    JointDerives.weaken (extra := selectionBody)
      (by
        simpa only [rename_perm] using
          JointDerives.rename (family := evidenceFamily) (mode := .free)
            (Ren.weaken ctx) permutation)
  have sourcePermutation := selectionPermFree selected' source' residual selection
  have reversed := evidenceSymmetricApply sourcePermutation
  have targetPermutation : JointDerives evidenceFamily .free Hbranch
      (perm (cons selected' residual) target') :=
    JointDerives.impElim (JointDerives.impElim
      (liftContextJoint (contextTransImpAt (H := Hbranch)
        (cons selected' residual) source' target')) reversed)
      permutation'
  have headMembership : JointDerives evidenceFamily .free Hbranch
      (member selected' (cons selected' residual)) :=
    memberOfSelect (mode := .free) selected' (cons selected' residual)
      residual (selectHere (mode := .free) (H := Hbranch) selected' residual)
  exact memberPullbackPerm selected' target' (cons selected' residual)
    (evidenceSymmetricApply targetPermutation) headMembership

def selectionForwardBody {V : List Kind}
    (selected : Expr V item) (target residual : Expr V ctx) :
    Form sig (ctx :: V) :=
  .conj
    (select (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) target)
      (.var (.head (V := V) ctx)))
    (perm (Term.rename (Ren.weaken ctx) residual)
      (.var (.head (V := V) ctx)))

def selectionForward {V : List Kind}
    (selected : Expr V item) (target residual : Expr V ctx) :
    Form sig V :=
  .ex ctx (selectionForwardBody selected target residual)

theorem open_selectionForwardBody {V : List Kind}
    (selected : Expr V item) (target residual value : Expr V ctx) :
    Form.openBinder value (selectionForwardBody selected target residual) =
      .conj (select selected target value) (perm residual value) := by
  unfold selectionForwardBody Form.openBinder
  simp only [Form.subst, subst_selectFree, subst_permEvidence,
    subst_head_rename_weaken_evidence]
  rfl

theorem rename_selectionForward {V W : List Kind}
    (rho : Ren V W) (selected : Expr V item)
    (target residual : Expr V ctx) :
    Form.rename rho (selectionForward selected target residual) =
      selectionForward (Term.rename rho selected) (Term.rename rho target)
        (Term.rename rho residual) := by
  unfold selectionForward selectionForwardBody
  simp only [Form.rename, rename_select, rename_perm,
    rename_lift_weaken_evidence, Term.rename]
  rfl

/-- A selected occurrence in the source is retained by a permutation and the
remaining source context permutes to the remaining target context. -/
theorem selectPermForwardFree {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source sourceResidual target : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H (perm source target))
    (selection : JointDerives evidenceFamily .free H
      (select selected source sourceResidual)) :
    JointDerives evidenceFamily .free H
      (selectionForward selected target sourceResidual) := by
  have reversed := evidenceSymmetricApply permutation
  have pulled := pullbackPermFree selected target source sourceResidual
    reversed selection
  apply pullbackElim selected target sourceResidual pulled
    (selectionForward selected target sourceResidual)
  intro residual targetSelection residualPermutation
  rw [rename_selectionForward]
  apply JointDerives.exIntro (family := evidenceFamily) (mode := .free)
    (H := _) (sort := ctx)
    (body := selectionForwardBody
      (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) target)
      (Term.rename (Ren.weaken ctx) sourceResidual))
    (term := residual)
  rw [open_selectionForwardBody]
  exact JointDerives.conjIntro targetSelection
    (evidenceSymmetricApply residualPermutation)

private theorem evidencePermCons {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    {source target : Expr V ctx}
    (proof : JointDerives evidenceFamily .free H (perm source target)) :
    JointDerives evidenceFamily .free H
      (perm (cons head source) (cons head target)) :=
  JointDerives.impElim
    (liftContextJoint (contextKeepImpAt (H := H) head source target)) proof

private theorem evidencePermTrans {V : List Kind}
    {H : List (Form sig V)} {source middle target : Expr V ctx}
    (left : JointDerives evidenceFamily .free H (perm source middle))
    (right : JointDerives evidenceFamily .free H (perm middle target)) :
    JointDerives evidenceFamily .free H (perm source target) :=
  JointDerives.impElim (JointDerives.impElim
    (liftContextJoint (contextTransImpAt (H := H)
      source middle target)) left) right

private theorem contextNilConsFalse {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item) (tail : Expr V ctx)
    (equal : JointDerives evidenceFamily .free H
      (.eq (nil (V := V)) (cons head tail))) :
    JointDerives evidenceFamily .free H (.false (V := V)) :=
  JointDerives.constructorClash (family := evidenceFamily) (mode := .free)
    (H := H) (Node.original .contextNil) (Node.original .contextCons)
    (by intro same; cases same) rfl
    (fun index => nomatch index)
    (fun | Fin.mk 0 _ => head | Fin.mk 1 _ => tail) equal

private theorem permNilConsFalse {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item) (tail : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H
      (perm (nil (V := V)) (cons head tail))) :
    JointDerives evidenceFamily .free H (.false (V := V)) := by
  let residual : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  let selected' := Term.rename (Ren.weaken ctx) head
  let selectionBody := select selected'
    (Term.rename (Ren.weaken ctx) (nil (V := V))) residual
  have selected := selectHere (mode := .free) (H := H) head tail
  have membership := memberOfSelect (mode := .free) head
    (cons head tail) tail selected
  have nilMembership := memberPullbackPerm head (nil (V := V))
    (cons head tail) permutation membership
  have existsSelection := selectOfMember (mode := .free) head
    (nil (V := V)) nilMembership
  change JointDerives evidenceFamily .free H
    (.ex ctx selectionBody) at existsSelection
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx) (body := selectionBody)
    (goal := .false (V := V)) existsSelection
  have atNil : JointDerives evidenceFamily .free
      (selectionBody :: Form.renameList (Ren.weaken ctx) H)
      (select selected' (nil (V := ctx :: V)) residual) := by
    have raw : JointDerives evidenceFamily .free
        (selectionBody :: Form.renameList (Ren.weaken ctx) H)
        (select selected' (Term.rename (Ren.weaken ctx) (nil (V := V)))
          residual) :=
      JointDerives.hyp (family := evidenceFamily) (mode := .free)
        (List.Mem.head _)
    simpa only [rename_nilEvidence] using raw
  exact selectionNilFalse selected' residual atNil

private def permEmptyTargetMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .data .context =>
      let target : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
      .imp (perm (nil (V := ctx :: V)) target)
        (.eq target (nil (V := ctx :: V)))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem open_permEmptyTargetMotive {V : List Kind}
    (target : Expr V ctx) :
    Form.openBinder target (permEmptyTargetMotive (V := V) ctx) =
      .imp (perm (nil (V := V)) target) (.eq target (nil (V := V))) := by
  unfold permEmptyTargetMotive Form.openBinder
  simp only [Form.subst, subst_permEvidence, Term.subst, Sub.head]
  have nilOpen : Term.subst (Sub.head ctx target) (nil (V := ctx :: V)) =
      nil (V := V) := by
    unfold nil
    rw [Term.subst]
    congr 2
    funext index
    exact Fin.elim0 index
  rw [nilOpen]

private theorem permEmptyTargetMotive_rename {V W : List Kind}
    (rho : Ren V W) :
    Form.rename (Ren.lift ctx rho)
        (permEmptyTargetMotive (V := V) ctx) =
      permEmptyTargetMotive (V := W) ctx := by
  unfold permEmptyTargetMotive
  simp only [Form.rename, rename_perm, rename_nilEvidence,
    Term.rename, Ren.lift]

private theorem permEmptyTargetInstantiated {V : List Kind}
    (pre : List Kind) (target : Expr (pre ++ V) ctx) :
    Form.instantiateUnder pre target
        (permEmptyTargetMotive (V := V) ctx) =
      .imp (perm (nil (V := pre ++ V)) target)
        (.eq target (nil (V := pre ++ V))) := by
  unfold Form.instantiateUnder
  change Form.openBinder target
      (Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (permEmptyTargetMotive (V := V) ctx)) = _
  rw [permEmptyTargetMotive_rename]
  exact open_permEmptyTargetMotive target

private theorem permEmptyTargetIdentityCase {V : List Kind}
    (constructor : grammar.Constructor)
    (notContext : grammar.resultSort constructor = ctx -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (permEmptyTargetMotive (V := V)) constructor) := by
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
             permEmptyTargetMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | empty | keep | swap | trans | selectHere | selectThere |
      partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        permEmptyTargetMotive]
      exact JointDerives.eqRefl _

private theorem permEmptyTargetNilCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (permEmptyTargetMotive (V := []))
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  rw [contextNilTermEvidence]
  change JointDerives evidenceFamily .free []
    (Form.instantiateUnder [] (nil (V := []))
      (permEmptyTargetMotive (V := []) ctx))
  rw [permEmptyTargetInstantiated (V := []) [] (nil (V := []))]
  apply JointDerives.impIntro
  exact JointDerives.eqRefl (nil (V := []))

private theorem permEmptyTargetConsCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (permEmptyTargetMotive (V := []))
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  let pre : List Kind := [item, ctx]
  let head : Expr pre item :=
    .var (Var.inPrefix (V := []) pre (Fin.mk 0 (by decide)))
  let tail : Expr pre ctx :=
    .var (Var.inPrefix (V := []) pre (Fin.mk 1 (by decide)))
  let Hfields : List (Form sig pre) :=
    Form.constructorHypothesis grammar (permEmptyTargetMotive (V := []))
        (Node.original .contextCons)
        (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (permEmptyTargetMotive (V := []))
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
      Form.renameList (Ren.weaken item)
        (Form.renameList (Ren.weaken ctx) [])
  rw [contextConsTermEvidence]
  dsimp only [grammar, result, Node.original, Fn.inl] at *
  change JointDerives evidenceFamily .free Hfields
    (Form.instantiateUnder pre (cons head tail)
      (permEmptyTargetMotive (V := []) ctx))
  rw [permEmptyTargetInstantiated (V := []) pre (cons head tail)]
  apply JointDerives.impIntro
  have contradiction := permNilConsFalse head tail
    (JointDerives.hyp (family := evidenceFamily) (mode := .free)
      (H := perm (nil (V := pre)) (cons head tail) :: Hfields)
      (List.Mem.head _))
  exact JointDerives.falseElim contradiction

private theorem permEmptyTargetAll :
    JointDerives evidenceFamily .free []
      (.all ctx (permEmptyTargetMotive (V := []) ctx)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free)
    (H := []) (permEmptyTargetMotive (V := []))
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact permEmptyTargetNilCase
      | contextCons => exact permEmptyTargetConsCase
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom |
          formulaOne | formulaTensor | formulaLolli | formulaConj |
          formulaPlus | formulaTop | formulaZero | formulaBang =>
          exact permEmptyTargetIdentityCase (V := []) _
            (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch | selectHere | selectThere |
      partEmpty | partLeft | partRight =>
      exact permEmptyTargetIdentityCase (V := []) _
        (by intro equal; cases equal)

private theorem permEmptyTargetFree {V : List Kind}
    {H : List (Form sig V)} (target : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H
      (perm (nil (V := V)) target)) :
    JointDerives evidenceFamily .free H
      (.eq target (nil (V := V))) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have renamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (V := []) (W := V) (H := []) rho
    permEmptyTargetAll
  simp only [Form.rename, permEmptyTargetMotive_rename] at renamed
  have weakened := weakenFromEmpty (H := H) renamed
  have atTarget := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H) (sort := ctx)
    (body := permEmptyTargetMotive (V := V) ctx) target weakened
  rw [open_permEmptyTargetMotive] at atTarget
  exact JointDerives.impElim atTarget permutation

private theorem subst_nilEvidence {V W : List Kind} (sigma : Sub sig V W) :
    Term.subst sigma (nil (V := V)) = nil (V := W) := by
  unfold nil
  rw [Term.subst]
  congr 1
  funext index
  exact Fin.elim0 index

private def appendNilMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .data .context =>
      let left : Expr (ctx :: ctx :: V) ctx :=
        .var (.tail ctx (.head (V := V) ctx))
      let right : Expr (ctx :: ctx :: V) ctx := .var (.head (V := ctx :: V) ctx)
      .all ctx
        (.imp
          (.eq (appendExpr left right) (nil (V := ctx :: ctx :: V)))
          (.conj (.eq left (nil (V := ctx :: ctx :: V)))
            (.eq right (nil (V := ctx :: ctx :: V)))))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private def appendNilAfterLeft {V : List Kind}
    (left : Expr V ctx) : Form sig (ctx :: V) :=
  let right : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  .imp
    (.eq (appendExpr (Term.rename (Ren.weaken ctx) left) right)
      (nil (V := ctx :: V)))
    (.conj (.eq (Term.rename (Ren.weaken ctx) left) (nil (V := ctx :: V)))
      (.eq right (nil (V := ctx :: V))))

private theorem subst_lift_appendNilLeft {V : List Kind}
    (left : Expr V ctx) :
    Term.subst (Sub.lift ctx (Sub.head ctx left))
      (.var (Var.tail ctx (.head (V := V) ctx))) =
      Term.rename (Ren.weaken ctx) left := by
  rfl

private theorem subst_lift_appendNilRight {V : List Kind}
    (left : Expr V ctx) :
    Term.subst (Sub.lift ctx (Sub.head ctx left))
      (.var (.head (V := ctx :: V) ctx)) =
      (.var (.head (V := V) ctx)) := by
  rfl

private theorem subst_head_varHead {V : List Kind} (value : Expr V ctx) :
    Term.subst (Sub.head ctx value)
      (.var (.head (V := V) ctx)) = value := by
  rfl

private theorem open_appendNilOuter {V : List Kind} (left : Expr V ctx) :
    Form.openBinder left (appendNilMotive (V := V) ctx) =
      .all ctx (appendNilAfterLeft left) := by
  unfold Form.openBinder appendNilMotive appendNilAfterLeft
  simp only [Form.subst, subst_appendEvidence, subst_nilEvidence]
  simp only [subst_lift_appendNilLeft, subst_lift_appendNilRight]

private theorem open_appendNilInner {V : List Kind}
    (left right : Expr V ctx) :
    Form.openBinder right (appendNilAfterLeft left) =
      .imp
        (.eq (appendExpr left right) (nil (V := V)))
        (.conj (.eq left (nil (V := V)))
          (.eq right (nil (V := V)))) := by
  unfold appendNilAfterLeft Form.openBinder
  simp only [Form.subst, subst_appendEvidence, subst_nilEvidence,
    subst_head_rename_weaken_evidence, subst_head_varHead]

private theorem rename_appendNilMotive {V W : List Kind} (rho : Ren V W) :
    Form.rename (Ren.lift ctx rho) (appendNilMotive (V := V) ctx) =
      appendNilMotive (V := W) ctx := by
  unfold appendNilMotive
  simp only [Form.rename, rename_appendEvidence, rename_nilEvidence,
    Term.rename, Ren.lift]

private theorem appendNilInstantiated {V : List Kind}
    (pre : List Kind) (first : Expr (pre ++ V) ctx) :
    Form.instantiateUnder pre first
        (appendNilMotive (V := V) ctx) =
      .all ctx (appendNilAfterLeft first) := by
  unfold Form.instantiateUnder
  change Form.openBinder first
      (Form.rename
        (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (appendNilMotive (V := V) ctx)) = _
  rw [rename_appendNilMotive]
  exact open_appendNilOuter first

private theorem appendNilIdentityCase {V : List Kind}
    (constructor : grammar.Constructor)
    (notContext : grammar.resultSort constructor = ctx -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (appendNilMotive (V := V)) constructor) := by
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
             appendNilMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | empty | keep | swap | trans | selectHere | selectThere |
      partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        appendNilMotive]
      exact JointDerives.eqRefl _

private theorem appendNilNilCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (appendNilMotive (V := []))
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  rw [contextNilTermEvidence]
  change JointDerives evidenceFamily .free []
    (Form.instantiateUnder [] (nil (V := []))
      (appendNilMotive (V := []) ctx))
  rw [appendNilInstantiated (V := []) [] (nil (V := []))]
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  simp only [rename_nilEvidence]
  let right : Expr (ctx :: []) ctx := .var (.head (V := []) ctx)
  have appended : JointDerives evidenceFamily .free
      (.eq (appendExpr (nil (V := ctx :: [])) right)
        (nil (V := ctx :: [])) :: [])
      (.eq (appendExpr (nil (V := ctx :: [])) right) right) :=
      liftContextJoint (jointAppendNilAt (mode := .free)
        (H := [.eq (appendExpr (nil (V := ctx :: [])) right)
          (nil (V := ctx :: []))]) right)
  have equal : JointDerives evidenceFamily .free
      (.eq (appendExpr (nil (V := ctx :: [])) right)
        (nil (V := ctx :: [])) :: [])
      (.eq (appendExpr (nil (V := ctx :: [])) right)
        (nil (V := ctx :: []))) :=
    JointDerives.hyp (List.Mem.head _)
  have rightNil := JointDerives.eqTrans (JointDerives.eqSymm appended) equal
  exact JointDerives.conjIntro (JointDerives.eqRefl _) rightNil

private theorem appendNilConsCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (appendNilMotive (V := []))
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  let pre : List Kind := [item, ctx]
  let head : Expr pre item :=
    .var (Var.inPrefix (V := []) pre (Fin.mk 0 (by decide)))
  let tail : Expr pre ctx :=
    .var (Var.inPrefix (V := []) pre (Fin.mk 1 (by decide)))
  let Hfields : List (Form sig pre) :=
    Form.constructorHypothesis grammar (appendNilMotive (V := []))
        (Node.original .contextCons)
        (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (appendNilMotive (V := []))
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
      Form.renameList (Ren.weaken item)
        (Form.renameList (Ren.weaken ctx) [])
  rw [contextConsTermEvidence]
  dsimp only [grammar, result, Node.original, Fn.inl] at *
  change JointDerives evidenceFamily .free Hfields
    (Form.instantiateUnder pre (cons head tail)
      (appendNilMotive (V := []) ctx))
  rw [appendNilInstantiated (V := []) pre (cons head tail)]
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  let suffix : Expr (ctx :: pre) ctx := .var (.head (V := pre) ctx)
  let head' : Expr (ctx :: pre) item := Term.rename (Ren.weaken ctx) head
  let tail' : Expr (ctx :: pre) ctx := Term.rename (Ren.weaken ctx) tail
  rw [rename_consEvidence]
  have equal := JointDerives.hyp (family := evidenceFamily) (mode := .free)
    (H := .eq (appendExpr (cons head' tail') suffix)
      (nil (V := ctx :: pre)) ::
        Form.renameList (Ren.weaken ctx) Hfields)
    (List.Mem.head _)
  have appendCons := liftContextJoint
    (jointAppendConsAt (mode := .free)
      (H := .eq (appendExpr (cons head' tail') suffix)
        (nil (V := ctx :: pre)) ::
          Form.renameList (Ren.weaken ctx) Hfields)
      head' tail' suffix)
  have consNil := JointDerives.eqTrans (JointDerives.eqSymm appendCons) equal
  have contradiction := contextNilConsFalse head'
    (appendExpr tail' suffix) (JointDerives.eqSymm consNil)
  exact JointDerives.falseElim contradiction

private theorem appendNilAll :
    JointDerives evidenceFamily .free []
      (.all ctx (appendNilMotive (V := []) ctx)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free)
    (H := []) (appendNilMotive (V := []))
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact appendNilNilCase
      | contextCons => exact appendNilConsCase
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom |
          formulaOne | formulaTensor | formulaLolli | formulaConj |
          formulaPlus | formulaTop | formulaZero | formulaBang =>
          exact appendNilIdentityCase (V := []) _
            (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch | selectHere | selectThere |
      partEmpty | partLeft | partRight =>
      exact appendNilIdentityCase (V := []) _
        (by intro equal; cases equal)

private theorem appendNilFree {V : List Kind}
    {H : List (Form sig V)} (left right : Expr V ctx)
    (equal : JointDerives evidenceFamily .free H
      (.eq (appendExpr left right) (nil (V := V)))) :
    JointDerives evidenceFamily .free H
      (.conj (.eq left (nil (V := V)))
        (.eq right (nil (V := V)))) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have renamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (V := []) (W := V) (H := []) rho appendNilAll
  simp only [Form.rename, rename_appendNilMotive] at renamed
  have weakened := weakenFromEmpty (H := H) renamed
  have atLeft := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H) (sort := ctx)
    (body := appendNilMotive (V := V) ctx) left weakened
  rw [open_appendNilOuter] at atLeft
  have atRight := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H) (sort := ctx)
    (body := appendNilAfterLeft left) right atLeft
  rw [open_appendNilInner] at atRight
  exact JointDerives.impElim atRight equal

def splitPartBody {V : List Kind}
    (source left right : Expr V ctx) : Form sig (ctx :: ctx :: V) :=
  let first : Expr (ctx :: ctx :: V) ctx :=
    .var (.tail ctx (.head (V := V) ctx))
  let second : Expr (ctx :: ctx :: V) ctx :=
    .var (.head (V := ctx :: V) ctx)
  let source' := Term.rename (Ren.weaken ctx)
    (Term.rename (Ren.weaken ctx) source)
  let left' := Term.rename (Ren.weaken ctx)
    (Term.rename (Ren.weaken ctx) left)
  let right' := Term.rename (Ren.weaken ctx)
    (Term.rename (Ren.weaken ctx) right)
  .conj (part source' first second)
    (.conj (perm left' first) (perm right' second))

private theorem subst_partitionSourceAt {V W : List Kind}
    (sigma : Sub sig V W) (partition : Expr V .partition) :
    Term.subst sigma (partitionSourceAt partition) =
      partitionSourceAt (Term.subst sigma partition) := by
  unfold partitionSourceAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_partitionLeftAt {V W : List Kind}
    (sigma : Sub sig V W) (partition : Expr V .partition) :
    Term.subst sigma (partitionLeftAt partition) =
      partitionLeftAt (Term.subst sigma partition) := by
  unfold partitionLeftAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_partitionRightAt {V W : List Kind}
    (sigma : Sub sig V W) (partition : Expr V .partition) :
    Term.subst sigma (partitionRightAt partition) =
      partitionRightAt (Term.subst sigma partition) := by
  unfold partitionRightAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_part {V W : List Kind} (sigma : Sub sig V W)
    (source left right : Expr V ctx) :
    Form.subst sigma (part source left right) =
      part (Term.subst sigma source) (Term.subst sigma left)
        (Term.subst sigma right) := by
  unfold part partBody
  simp only [Form.subst, Term.subst_lift_weaken,
    subst_partitionSourceAt, subst_partitionLeftAt,
    subst_partitionRightAt]
  rfl

def splitPart {V : List Kind}
    (source left right : Expr V ctx) : Form sig V :=
  .ex ctx (.ex ctx (splitPartBody source left right))

private def splitPartAfterFirst {V : List Kind}
    (source left right first : Expr V ctx) : Form sig (ctx :: V) :=
  let first' := Term.rename (Ren.weaken ctx) first
  let second : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  let source' := Term.rename (Ren.weaken ctx) source
  let left' := Term.rename (Ren.weaken ctx) left
  let right' := Term.rename (Ren.weaken ctx) right
  .conj (part source' first' second)
    (.conj (perm left' first') (perm right' second))

private theorem subst_lift_partParameter {V : List Kind}
    (p first : Expr V ctx) :
    Term.subst (Sub.lift ctx (Sub.head ctx first))
      (Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) p)) =
      Term.rename (Ren.weaken ctx) p := by
  rw [Term.subst_lift_weaken, subst_head_rename_weaken_evidence]

private theorem subst_lift_partOuter {V : List Kind}
    (first : Expr V ctx) :
    Term.subst (Sub.lift ctx (Sub.head ctx first))
      (.var (Var.tail ctx (Var.head (V := V) ctx))) =
      Term.rename (Ren.weaken ctx) first := by
  rfl

private theorem subst_lift_partMiddle {V : List Kind}
    (first : Expr V ctx) :
    Term.subst (Sub.lift ctx (Sub.head ctx first))
      (.var (.head (V := ctx :: V) ctx)) =
      (.var (.head (V := V) ctx)) := by
  rfl

private theorem subst_head_partNew {V : List Kind}
    (second : Expr V ctx) :
    Term.subst (Sub.head ctx second)
      (.var (.head (V := V) ctx)) = second := by
  rfl

private theorem open_splitPartOuter {V : List Kind}
    (source left right first : Expr V ctx) :
    Form.openBinder first (.ex ctx (splitPartBody source left right)) =
      .ex ctx (splitPartAfterFirst source left right first) := by
  unfold Form.openBinder Form.subst splitPartBody splitPartAfterFirst
  simp only [Form.subst, subst_part, subst_permEvidence]
  rw [subst_lift_partParameter, subst_lift_partParameter,
    subst_lift_partParameter, subst_lift_partOuter,
    subst_lift_partMiddle]

private theorem open_splitPartInner {V : List Kind}
    (source left right first second : Expr V ctx) :
    Form.openBinder second
        (splitPartAfterFirst source left right first) =
      .conj (part source first second)
        (.conj (perm left first) (perm right second)) := by
  unfold splitPartAfterFirst Form.openBinder
  simp only [Form.subst, subst_part, subst_permEvidence,
    subst_head_rename_weaken_evidence]
  rfl

private theorem rename_splitPart {V W : List Kind}
    (rho : Ren V W) (source left right : Expr V ctx) :
    Form.rename rho (splitPart source left right) =
      splitPart (Term.rename rho source) (Term.rename rho left)
        (Term.rename rho right) := by
  unfold splitPart splitPartBody
  simp only [Form.rename, rename_part, rename_perm,
    rename_lift_weaken_evidence, Term.rename]
  rfl

theorem splitPartIntro {V : List Kind}
    {H : List (Form sig V)} (source left right first second : Expr V ctx)
    (partition : JointDerives evidenceFamily .free H
      (part source first second))
    (leftPermutation : JointDerives evidenceFamily .free H
      (perm left first))
    (rightPermutation : JointDerives evidenceFamily .free H
      (perm right second)) :
    JointDerives evidenceFamily .free H (splitPart source left right) := by
  unfold splitPart
  apply JointDerives.exIntro (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx)
    (body := .ex ctx (splitPartBody source left right)) (term := first)
  rw [open_splitPartOuter]
  apply JointDerives.exIntro (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx)
    (body := splitPartAfterFirst source left right first) (term := second)
  rw [open_splitPartInner]
  exact JointDerives.conjIntro partition
    (JointDerives.conjIntro leftPermutation rightPermutation)

private theorem subst_splitPart {V W : List Kind} (sigma : Sub sig V W)
    (source left right : Expr V ctx) :
    Form.subst sigma (splitPart source left right) =
      splitPart (Term.subst sigma source) (Term.subst sigma left)
        (Term.subst sigma right) := by
  unfold splitPart splitPartBody
  simp only [Form.subst, subst_part, subst_permEvidence,
    Term.subst_lift_weaken]
  rfl

private def permSplitCoreAt {V : List Kind} (source : Expr V ctx) :
    Form sig (ctx :: ctx :: V) :=
  let source' := Term.rename (Ren.weaken ctx)
    (Term.rename (Ren.weaken ctx) source)
  let left : Expr (ctx :: ctx :: V) ctx :=
    .var (.tail ctx (.head (V := V) ctx))
  let right : Expr (ctx :: ctx :: V) ctx :=
    .var (.head (V := ctx :: V) ctx)
  .imp (perm source' (appendExpr left right))
    (splitPart source' left right)

private def permSplitBodyAt {V : List Kind} (source : Expr V ctx) :
    Form sig V :=
  .all ctx (.all ctx (permSplitCoreAt source))

private def permSplitMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .data .context =>
      permSplitBodyAt (V := ctx :: V) (.var (.head (V := V) ctx))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem open_permSplitMotive {V : List Kind}
    (target : Expr V ctx) :
    Form.openBinder target (permSplitMotive (V := V) ctx) =
      permSplitBodyAt target := by
  unfold Form.openBinder permSplitMotive permSplitBodyAt permSplitCoreAt
  simp only [Form.subst, subst_splitPart, subst_permEvidence,
    subst_appendEvidence, Term.subst, Sub.head, Sub.lift,
    Term.subst_lift_weaken]
  rfl

private theorem rename_permSplitMotive {V W : List Kind} (rho : Ren V W) :
    Form.rename (Ren.lift ctx rho) (permSplitMotive (V := V) ctx) =
      permSplitMotive (V := W) ctx := by
  unfold permSplitMotive permSplitBodyAt permSplitCoreAt
  simp only [Form.rename, rename_splitPart, rename_perm,
    rename_appendEvidence, Term.rename, Ren.lift]
  rfl

private theorem rename_permSplitBodyAt {V W : List Kind} (rho : Ren V W)
    (source : Expr V ctx) :
    Form.rename rho (permSplitBodyAt source) =
      permSplitBodyAt (Term.rename rho source) := by
  unfold permSplitBodyAt permSplitCoreAt
  simp only [Form.rename, rename_splitPart, rename_perm,
    rename_appendEvidence, rename_lift_weaken_evidence, Term.rename]
  rfl

private def permSplitAfterLeft {V : List Kind}
    (source left : Expr V ctx) : Form sig (ctx :: V) :=
  let right : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  let source' := Term.rename (Ren.weaken ctx) source
  let left' := Term.rename (Ren.weaken ctx) left
  .imp (perm source' (appendExpr left' right))
    (splitPart source' left' right)

private theorem open_permSplitAfterLeft {V : List Kind}
    (source left : Expr V ctx) :
    Form.openBinder left (.all ctx (permSplitCoreAt source)) =
      .all ctx (permSplitAfterLeft source left) := by
  unfold Form.openBinder permSplitAfterLeft permSplitCoreAt
  simp only [Form.subst, subst_splitPart, subst_permEvidence,
    subst_appendEvidence, Term.subst, Sub.head, Sub.lift,
    Term.subst_lift_weaken, subst_head_rename_weaken_evidence]

private theorem open_permSplitAfterRight {V : List Kind}
    (source left right : Expr V ctx) :
    Form.openBinder right (permSplitAfterLeft source left) =
      .imp (perm source (appendExpr left right))
        (splitPart source left right) := by
  unfold Form.openBinder permSplitAfterLeft
  simp only [Form.subst, subst_splitPart, subst_permEvidence,
    subst_appendEvidence, subst_head_rename_weaken_evidence]
  rfl

private theorem permSplitApply {V : List Kind}
    {H : List (Form sig V)} (source left right : Expr V ctx)
    (hypothesis : JointDerives evidenceFamily .free H
      (permSplitBodyAt source))
    (permutation : JointDerives evidenceFamily .free H
      (perm source (appendExpr left right))) :
    JointDerives evidenceFamily .free H (splitPart source left right) := by
  let inner : Form sig (ctx :: V) := .all ctx (permSplitCoreAt source)
  have atLeft : JointDerives evidenceFamily .free H
      (Form.openBinder left inner) :=
    JointDerives.allElim (family := evidenceFamily) (mode := .free)
      (H := H) (sort := ctx) inner left hypothesis
  rw [open_permSplitAfterLeft] at atLeft
  have atRight : JointDerives evidenceFamily .free H
      (Form.openBinder right (permSplitAfterLeft source left)) :=
    JointDerives.allElim (family := evidenceFamily) (mode := .free)
      (H := H) (sort := ctx) (permSplitAfterLeft source left)
      right atLeft
  rw [open_permSplitAfterRight] at atRight
  exact JointDerives.impElim atRight permutation

private theorem selectAppendElim {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (left right residual : Expr V ctx)
    (goal : Form sig V)
    (proof : JointDerives evidenceFamily .free H
      (selectAppend selected left right residual))
    (leftBranch : forall leftResidual : Expr (ctx :: V) ctx,
      JointDerives evidenceFamily .free
        (selectAppendLeftBody selected left right residual ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (selectAppendLeftBody selected left right residual) :: H))
        (select (Term.rename (Ren.weaken ctx) selected)
          (Term.rename (Ren.weaken ctx) left) leftResidual) ->
      JointDerives evidenceFamily .free
        (selectAppendLeftBody selected left right residual ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (selectAppendLeftBody selected left right residual) :: H))
        (.eq (Term.rename (Ren.weaken ctx) residual)
          (appendExpr leftResidual
            (Term.rename (Ren.weaken ctx) right))) ->
      JointDerives evidenceFamily .free
        (selectAppendLeftBody selected left right residual ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (selectAppendLeftBody selected left right residual) :: H))
        (Form.rename (Ren.weaken ctx) goal))
    (rightBranch : forall rightResidual : Expr (ctx :: V) ctx,
      JointDerives evidenceFamily .free
        (selectAppendRightBody selected left right residual ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (selectAppendRightBody selected left right residual) :: H))
        (select (Term.rename (Ren.weaken ctx) selected)
          (Term.rename (Ren.weaken ctx) right) rightResidual) ->
      JointDerives evidenceFamily .free
        (selectAppendRightBody selected left right residual ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (selectAppendRightBody selected left right residual) :: H))
        (.eq (Term.rename (Ren.weaken ctx) residual)
          (appendExpr (Term.rename (Ren.weaken ctx) left)
            rightResidual)) ->
      JointDerives evidenceFamily .free
        (selectAppendRightBody selected left right residual ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (selectAppendRightBody selected left right residual) :: H))
        (Form.rename (Ren.weaken ctx) goal)) :
    JointDerives evidenceFamily .free H goal := by
  unfold selectAppend at proof
  apply JointDerives.disjElim (family := evidenceFamily) (mode := .free)
    (H := H)
    (left := .ex ctx (selectAppendLeftBody selected left right residual))
    (right := .ex ctx (selectAppendRightBody selected left right residual))
    (goal := goal) proof
  case leftProof =>
    let body := selectAppendLeftBody selected left right residual
    let existsProof : JointDerives evidenceFamily .free
        (.ex ctx (selectAppendLeftBody selected left right residual) :: H)
        (.ex ctx (selectAppendLeftBody selected left right residual)) :=
      JointDerives.hyp (List.Mem.head _)
    apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
      (H := .ex ctx body :: H) (sort := ctx) (body := body)
      (goal := goal) existsProof
    let leftResidual : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
    let Hbranch := body :: Form.renameList (Ren.weaken ctx)
      (.ex ctx body :: H)
    have bodyProof : JointDerives evidenceFamily .free Hbranch body :=
      JointDerives.hyp (List.Mem.head _)
    have selection := JointDerives.conjElimLeft bodyProof
    have equality := JointDerives.conjElimRight bodyProof
    exact leftBranch leftResidual selection equality
  case rightProof =>
    let body := selectAppendRightBody selected left right residual
    let existsProof : JointDerives evidenceFamily .free
        (.ex ctx (selectAppendRightBody selected left right residual) :: H)
        (.ex ctx (selectAppendRightBody selected left right residual)) :=
      JointDerives.hyp (List.Mem.head _)
    apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
      (H := .ex ctx body :: H) (sort := ctx) (body := body)
      (goal := goal) existsProof
    let rightResidual : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
    let Hbranch := body :: Form.renameList (Ren.weaken ctx)
      (.ex ctx body :: H)
    have bodyProof : JointDerives evidenceFamily .free Hbranch body :=
      JointDerives.hyp (List.Mem.head _)
    have selection := JointDerives.conjElimLeft bodyProof
    have equality := JointDerives.conjElimRight bodyProof
    exact rightBranch rightResidual selection equality

private theorem selectionForwardElim {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (target residual : Expr V ctx) (goal : Form sig V)
    (proof : JointDerives evidenceFamily .free H
      (selectionForward selected target residual))
    (branch : forall actual : Expr (ctx :: V) ctx,
      JointDerives evidenceFamily .free
        (selectionForwardBody selected target residual ::
          Form.renameList (Ren.weaken ctx) H)
        (select (Term.rename (Ren.weaken ctx) selected)
          (Term.rename (Ren.weaken ctx) target) actual) ->
      JointDerives evidenceFamily .free
        (selectionForwardBody selected target residual ::
          Form.renameList (Ren.weaken ctx) H)
        (perm (Term.rename (Ren.weaken ctx) residual) actual) ->
      JointDerives evidenceFamily .free
        (selectionForwardBody selected target residual ::
          Form.renameList (Ren.weaken ctx) H)
        (Form.rename (Ren.weaken ctx) goal)) :
    JointDerives evidenceFamily .free H goal := by
  unfold selectionForward at proof
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx)
    (body := selectionForwardBody selected target residual)
    (goal := goal) proof
  let actual : Expr (ctx :: V) ctx := .var (.head (V := V) ctx)
  let Hbranch := selectionForwardBody selected target residual ::
    Form.renameList (Ren.weaken ctx) H
  have bodyProof : JointDerives evidenceFamily .free Hbranch
      (selectionForwardBody selected target residual) :=
    JointDerives.hyp (List.Mem.head _)
  have selection := JointDerives.conjElimLeft bodyProof
  have permutation := JointDerives.conjElimRight bodyProof
  exact branch actual selection permutation

theorem splitPartElim {V : List Kind}
    {H : List (Form sig V)} (source left right : Expr V ctx)
    (goal : Form sig V)
    (proof : JointDerives evidenceFamily .free H
      (splitPart source left right))
    (branch : forall first second : Expr (ctx :: ctx :: V) ctx,
      JointDerives evidenceFamily .free
        (splitPartBody source left right ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (splitPartBody source left right) ::
              Form.renameList (Ren.weaken ctx) H))
        (part (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) source)) first second) ->
      JointDerives evidenceFamily .free
        (splitPartBody source left right ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (splitPartBody source left right) ::
              Form.renameList (Ren.weaken ctx) H))
        (perm (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) left)) first) ->
      JointDerives evidenceFamily .free
        (splitPartBody source left right ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (splitPartBody source left right) ::
              Form.renameList (Ren.weaken ctx) H))
        (perm (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) right)) second) ->
      JointDerives evidenceFamily .free
        (splitPartBody source left right ::
          Form.renameList (Ren.weaken ctx)
            (.ex ctx (splitPartBody source left right) ::
              Form.renameList (Ren.weaken ctx) H))
        (Form.rename (Ren.weaken ctx)
          (Form.rename (Ren.weaken ctx) goal))) :
    JointDerives evidenceFamily .free H goal := by
  unfold splitPart at proof
  let inner : Form sig (ctx :: ctx :: V) :=
    splitPartBody source left right
  let outer : Form sig (ctx :: V) := .ex ctx inner
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := ctx) (body := outer) (goal := goal) proof
  have innerExists : JointDerives evidenceFamily .free
      (outer :: Form.renameList (Ren.weaken ctx) H) (.ex ctx inner) :=
    JointDerives.hyp (List.Mem.head _)
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := outer :: Form.renameList (Ren.weaken ctx) H)
    (sort := ctx) (body := inner)
    (goal := Form.rename (Ren.weaken ctx) goal) innerExists
  let first : Expr (ctx :: ctx :: V) ctx :=
    .var (.tail ctx (.head (V := V) ctx))
  let second : Expr (ctx :: ctx :: V) ctx :=
    .var (.head (V := ctx :: V) ctx)
  let Hinner := inner :: Form.renameList (Ren.weaken ctx)
    (outer :: Form.renameList (Ren.weaken ctx) H)
  have bodyProof : JointDerives evidenceFamily .free Hinner inner :=
    JointDerives.hyp (List.Mem.head _)
  have partition := JointDerives.conjElimLeft bodyProof
  have rest := JointDerives.conjElimRight bodyProof
  have leftPermutation := JointDerives.conjElimLeft rest
  have rightPermutation := JointDerives.conjElimRight rest
  exact branch first second partition leftPermutation rightPermutation

private theorem permSplitInstantiated {V : List Kind}
    (pre : List Kind) (target : Expr (pre ++ V) ctx) :
    Form.instantiateUnder pre target (permSplitMotive (V := V) ctx) =
      permSplitBodyAt target := by
  unfold Form.instantiateUnder
  change Form.openBinder target
      (Form.rename (Ren.lift ctx (fun _ entry => Var.under pre entry))
        (permSplitMotive (V := V) ctx)) = _
  rw [rename_permSplitMotive]
  exact open_permSplitMotive target

private theorem permSplitIdentityCase {V : List Kind}
    (constructor : grammar.Constructor)
    (notContext : grammar.resultSort constructor = ctx -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (permSplitMotive (V := V)) constructor) := by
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
             permSplitMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | empty | keep | swap | trans | selectHere | selectThere |
      partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        permSplitMotive]
      exact JointDerives.eqRefl _

private theorem permSplitNilCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (permSplitMotive (V := []))
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  rw [contextNilTermEvidence]
  change JointDerives evidenceFamily .free []
    (Form.instantiateUnder [] (nil (V := []))
      (permSplitMotive (V := []) ctx))
  rw [permSplitInstantiated]
  apply JointDerives.allIntro
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  simp only [rename_nilEvidence]
  let left : Expr (ctx :: ctx :: []) ctx :=
    .var (.tail ctx (.head (V := []) ctx))
  let right : Expr (ctx :: ctx :: []) ctx :=
    .var (.head (V := ctx :: []) ctx)
  let H : List (Form sig (ctx :: ctx :: [])) :=
    [perm (nil (V := ctx :: ctx :: [])) (appendExpr left right)]
  have permutation : JointDerives evidenceFamily .free H
      (perm (nil (V := ctx :: ctx :: [])) (appendExpr left right)) :=
    JointDerives.hyp (List.Mem.head _)
  have targetNil := permEmptyTargetFree (appendExpr left right) permutation
  have decomposed := appendNilFree left right targetNil
  have leftNil := JointDerives.conjElimLeft decomposed
  have rightNil := JointDerives.conjElimRight decomposed
  have base : JointDerives evidenceFamily .free H
      (perm (nil (V := ctx :: ctx :: []))
        (nil (V := ctx :: ctx :: []))) :=
    liftContextJoint (contextReflexiveAt (H := H)
      (nil (V := ctx :: ctx :: [])))
  have leftPerm := perm_replace_left (family := evidenceFamily)
    (JointDerives.eqSymm leftNil) base
  have rightPerm := perm_replace_left (family := evidenceFamily)
    (JointDerives.eqSymm rightNil) base
  exact splitPartIntro (nil (V := ctx :: ctx :: [])) left right
    (nil (V := ctx :: ctx :: [])) (nil (V := ctx :: ctx :: []))
    (partEmpty (mode := .free) (H := H))
    leftPerm rightPerm

private theorem permSplitConsCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (permSplitMotive (V := []))
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  let pre : List Kind := [item, ctx]
  let head : Expr pre item :=
    .var (Var.inPrefix (V := []) pre (Fin.mk 0 (by decide)))
  let tail : Expr pre ctx :=
    .var (Var.inPrefix (V := []) pre (Fin.mk 1 (by decide)))
  let Hfields : List (Form sig pre) :=
    Form.constructorHypothesis grammar (permSplitMotive (V := []))
        (Node.original .contextCons)
        (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (permSplitMotive (V := []))
        (Node.original .contextCons)
        (Fin.mk 0 (by simp [fields])) ::
      Form.renameList (Ren.weaken item)
        (Form.renameList (Ren.weaken ctx) [])
  have ih0 : JointDerives evidenceFamily .free Hfields
      (Form.instantiateUnder pre tail (permSplitMotive (V := []) ctx)) :=
    JointDerives.hyp (List.Mem.head _)
  rw [permSplitInstantiated] at ih0
  rw [contextConsTermEvidence]
  dsimp only [grammar, result, Node.original, Fn.inl] at *
  change JointDerives evidenceFamily .free Hfields
    (Form.instantiateUnder pre (cons head tail)
      (permSplitMotive (V := []) ctx))
  rw [permSplitInstantiated]
  apply JointDerives.allIntro
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  rw [rename_consEvidence, rename_consEvidence]
  let liftedHead : Expr (ctx :: ctx :: pre) item :=
    Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) head)
  let liftedTail : Expr (ctx :: ctx :: pre) ctx :=
    Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) tail)
  let left : Expr (ctx :: ctx :: pre) ctx :=
    .var (.tail ctx (.head (V := pre) ctx))
  let right : Expr (ctx :: ctx :: pre) ctx :=
    .var (.head (V := ctx :: pre) ctx)
  let H0 : List (Form sig (ctx :: ctx :: pre)) :=
    perm (cons liftedHead liftedTail) (appendExpr left right) ::
      Form.renameList (Ren.weaken ctx)
        (Form.renameList (Ren.weaken ctx) Hfields)
  have permutation : JointDerives evidenceFamily .free H0
      (perm (cons liftedHead liftedTail) (appendExpr left right)) :=
    JointDerives.hyp (List.Mem.head _)
  have here := selectHere (mode := .free) (H := H0) liftedHead liftedTail
  have slid := selectPermForwardFree (H := H0) liftedHead
    (cons liftedHead liftedTail) liftedTail (appendExpr left right)
    permutation here
  apply selectionForwardElim (H := H0) liftedHead (appendExpr left right)
    liftedTail (splitPart (cons liftedHead liftedTail) left right) slid
  intro residual targetSelection residualPermutation
  rw [rename_splitPart, rename_consEvidence]
  let head3 : Expr (ctx :: ctx :: ctx :: pre) item :=
    Term.rename (Ren.weaken ctx) liftedHead
  let tail3 : Expr (ctx :: ctx :: ctx :: pre) ctx :=
    Term.rename (Ren.weaken ctx) liftedTail
  let left3 : Expr (ctx :: ctx :: ctx :: pre) ctx :=
    Term.rename (Ren.weaken ctx) left
  let right3 : Expr (ctx :: ctx :: ctx :: pre) ctx :=
    Term.rename (Ren.weaken ctx) right
  let H1 : List (Form sig (ctx :: ctx :: ctx :: pre)) :=
    selectionForwardBody liftedHead (appendExpr left right) liftedTail ::
      Form.renameList (Ren.weaken ctx) H0
  let goal3 : Form sig (ctx :: ctx :: ctx :: pre) :=
    splitPart (cons head3 tail3) left3 right3
  have targetAtAppend : JointDerives evidenceFamily .free H1
      (select head3 (appendExpr left3 right3) residual) := by
    simpa only [head3, left3, right3, rename_select,
      rename_appendEvidence] using targetSelection
  have appendSelection := selectAppendFree (H := H1) head3 left3 right3
    residual targetAtAppend
  apply selectAppendElim (H := H1) head3 left3 right3 residual goal3
    appendSelection
  case leftBranch =>
    intro leftResidual leftSelection residualEq
    let head4 : Expr (ctx :: ctx :: ctx :: ctx :: pre) item :=
      Term.rename (Ren.weaken ctx) head3
    let tail4 : Expr (ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx) tail3
    let left4 : Expr (ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx) left3
    let right4 : Expr (ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx) right3
    let Hleft : List (Form sig (ctx :: ctx :: ctx :: ctx :: pre)) :=
      selectAppendLeftBody head3 left3 right3 residual ::
        Form.renameList (Ren.weaken ctx)
          (.ex ctx (selectAppendLeftBody head3 left3 right3 residual) :: H1)
    rw [rename_splitPart, rename_consEvidence]
    have ih1 : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx) Hfields)
        (permSplitBodyAt (Term.rename (Ren.weaken ctx) tail)) := by
      simpa only [rename_permSplitBodyAt] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) ih0)
    have ih2 : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx)
          (Form.renameList (Ren.weaken ctx) Hfields))
        (permSplitBodyAt (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) tail))) := by
      simpa only [rename_permSplitBodyAt] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) ih1)
    have ih3 : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx)
          (Form.renameList (Ren.weaken ctx)
            (Form.renameList (Ren.weaken ctx) Hfields)))
        (permSplitBodyAt (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx)
            (Term.rename (Ren.weaken ctx) tail)))) := by
      simpa only [rename_permSplitBodyAt] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) ih2)
    have ih4 : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx)
          (Form.renameList (Ren.weaken ctx)
            (Form.renameList (Ren.weaken ctx)
              (Form.renameList (Ren.weaken ctx) Hfields))))
        (permSplitBodyAt tail4) := by
      simpa only [rename_permSplitBodyAt, tail4, tail3, liftedTail] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) ih3)
    have ihLifted : JointDerives evidenceFamily .free Hleft
        (permSplitBodyAt tail4) :=
      ih4.transport (fun {_} member =>
        List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ member))))
    have residualPermutationRaw : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx) H1)
        (perm tail4 (Term.rename (Ren.weaken ctx) residual)) := by
      simpa only [rename_perm, tail4, tail3, liftedTail] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) residualPermutation)
    have residualPermutationLifted : JointDerives evidenceFamily .free Hleft
        (perm tail4 (Term.rename (Ren.weaken ctx) residual)) :=
      residualPermutationRaw.transport (fun {_} member =>
        List.Mem.tail _ (List.Mem.tail _ member))
    have remainingPermutation := perm_replace_right
      (family := evidenceFamily) residualEq residualPermutationLifted
    have recursive := permSplitApply tail4 leftResidual right4
      ihLifted remainingPermutation
    let goal4 : Form sig (ctx :: ctx :: ctx :: ctx :: pre) :=
      splitPart (cons head4 tail4) left4 right4
    apply splitPartElim (H := Hleft) tail4 leftResidual right4 goal4 recursive
    intro first second partition leftResidualPerm rightResidualPerm
    let head6 : Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) item :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) head4)
    let tail6 : Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) tail4)
    let left6 : Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) left4)
    let right6 : Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) right4)
    let leftResidual6 :
        Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) leftResidual)
    dsimp only [goal4]
    simp only [rename_splitPart, rename_consEvidence]
    have leftSelectionRaw : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx)
          (Form.renameList (Ren.weaken ctx) Hleft))
        (select head6 left6 leftResidual6) := by
      simpa only [rename_select, head6, left6, leftResidual6, head4, left4]
        using (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx)
          (JointDerives.rename (family := evidenceFamily) (mode := .free)
            (Ren.weaken ctx) leftSelection))
    let Hrec : List (Form sig (ctx :: ctx ::
        ctx :: ctx :: ctx :: ctx :: pre)) :=
      splitPartBody tail4 leftResidual right4 ::
        Form.renameList (Ren.weaken ctx)
          (.ex ctx (splitPartBody tail4 leftResidual right4) ::
            Form.renameList (Ren.weaken ctx) Hleft)
    have leftSelectionLifted : JointDerives evidenceFamily .free Hrec
        (select head6 left6 leftResidual6) :=
      leftSelectionRaw.transport (K := Hrec) (fun {_} member =>
        List.Mem.tail _ (List.Mem.tail _ member))
    have selectedLeft := selectionPermFree head6 left6 leftResidual6
      leftSelectionLifted
    have keptHead := evidencePermCons head6 leftResidualPerm
    have leftPermutation := evidencePermTrans selectedLeft keptHead
    exact splitPartIntro (cons head6 tail6) left6 right6
      (cons head6 first) second
      (partLeft head6 tail6 first second partition)
      leftPermutation rightResidualPerm
  case rightBranch =>
    intro rightResidual rightSelection residualEq
    let head4 : Expr (ctx :: ctx :: ctx :: ctx :: pre) item :=
      Term.rename (Ren.weaken ctx) head3
    let tail4 : Expr (ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx) tail3
    let left4 : Expr (ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx) left3
    let right4 : Expr (ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx) right3
    let Hright : List (Form sig (ctx :: ctx :: ctx :: ctx :: pre)) :=
      selectAppendRightBody head3 left3 right3 residual ::
        Form.renameList (Ren.weaken ctx)
          (.ex ctx (selectAppendRightBody head3 left3 right3 residual) :: H1)
    rw [rename_splitPart, rename_consEvidence]
    have ih1 : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx) Hfields)
        (permSplitBodyAt (Term.rename (Ren.weaken ctx) tail)) := by
      simpa only [rename_permSplitBodyAt] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) ih0)
    have ih2 : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx)
          (Form.renameList (Ren.weaken ctx) Hfields))
        (permSplitBodyAt (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) tail))) := by
      simpa only [rename_permSplitBodyAt] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) ih1)
    have ih3 : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx)
          (Form.renameList (Ren.weaken ctx)
            (Form.renameList (Ren.weaken ctx) Hfields)))
        (permSplitBodyAt (Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx)
            (Term.rename (Ren.weaken ctx) tail)))) := by
      simpa only [rename_permSplitBodyAt] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) ih2)
    have ih4 : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx)
          (Form.renameList (Ren.weaken ctx)
            (Form.renameList (Ren.weaken ctx)
              (Form.renameList (Ren.weaken ctx) Hfields))))
        (permSplitBodyAt tail4) := by
      simpa only [rename_permSplitBodyAt, tail4, tail3, liftedTail] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) ih3)
    have ihLifted : JointDerives evidenceFamily .free Hright
        (permSplitBodyAt tail4) :=
      ih4.transport (fun {_} member =>
        List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ member))))
    have residualPermutationRaw : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx) H1)
        (perm tail4 (Term.rename (Ren.weaken ctx) residual)) := by
      simpa only [rename_perm, tail4, tail3, liftedTail] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx) residualPermutation)
    have residualPermutationLifted : JointDerives evidenceFamily .free Hright
        (perm tail4 (Term.rename (Ren.weaken ctx) residual)) :=
      residualPermutationRaw.transport (fun {_} member =>
        List.Mem.tail _ (List.Mem.tail _ member))
    have remainingPermutation := perm_replace_right
      (family := evidenceFamily) residualEq residualPermutationLifted
    have recursive := permSplitApply tail4 left4 rightResidual
      ihLifted remainingPermutation
    let goal4 : Form sig (ctx :: ctx :: ctx :: ctx :: pre) :=
      splitPart (cons head4 tail4) left4 right4
    apply splitPartElim (H := Hright) tail4 left4 rightResidual goal4 recursive
    intro first second partition leftResidualPerm rightResidualPerm
    let head6 : Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) item :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) head4)
    let tail6 : Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) tail4)
    let left6 : Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) left4)
    let right6 : Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) right4)
    let selectedRightResidual6 :
        Expr (ctx :: ctx :: ctx :: ctx :: ctx :: ctx :: pre) ctx :=
      Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) rightResidual)
    dsimp only [goal4]
    simp only [rename_splitPart, rename_consEvidence]
    have rightSelectionRaw : JointDerives evidenceFamily .free
        (Form.renameList (Ren.weaken ctx)
          (Form.renameList (Ren.weaken ctx) Hright))
        (select head6 right6 selectedRightResidual6) := by
      simpa only [rename_select, head6, right6, selectedRightResidual6,
        head4, right4] using
        (JointDerives.rename (family := evidenceFamily) (mode := .free)
          (Ren.weaken ctx)
          (JointDerives.rename (family := evidenceFamily) (mode := .free)
            (Ren.weaken ctx) rightSelection))
    let Hrec : List (Form sig (ctx :: ctx ::
        ctx :: ctx :: ctx :: ctx :: pre)) :=
      splitPartBody tail4 left4 rightResidual ::
        Form.renameList (Ren.weaken ctx)
          (.ex ctx (splitPartBody tail4 left4 rightResidual) ::
            Form.renameList (Ren.weaken ctx) Hright)
    have rightSelectionLifted : JointDerives evidenceFamily .free Hrec
        (select head6 right6 selectedRightResidual6) :=
      rightSelectionRaw.transport (K := Hrec) (fun {_} member =>
        List.Mem.tail _ (List.Mem.tail _ member))
    have selectedRight := selectionPermFree head6 right6
      selectedRightResidual6 rightSelectionLifted
    have keptHead := evidencePermCons head6 rightResidualPerm
    have rightPermutation := evidencePermTrans selectedRight keptHead
    exact splitPartIntro (cons head6 tail6) left6 right6
      first (cons head6 second)
      (partRight head6 tail6 first second partition)
      leftResidualPerm rightPermutation

private theorem permSplitAll :
    JointDerives evidenceFamily .free []
      (.all ctx (permSplitMotive (V := []) ctx)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free)
    (H := []) (permSplitMotive (V := []))
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact permSplitNilCase
      | contextCons => exact permSplitConsCase
      | modeFull | modeFree | labelZero | labelSucc | formulaAtom |
          formulaOne | formulaTensor | formulaLolli | formulaConj |
          formulaPlus | formulaTop | formulaZero | formulaBang =>
          exact permSplitIdentityCase (V := []) _
            (by intro equal; cases equal)
  | empty | keep | swap | trans | leaf | branch | selectHere | selectThere |
      partEmpty | partLeft | partRight =>
      exact permSplitIdentityCase (V := []) _
        (by intro equal; cases equal)

/-- Recover an ordered two-way partition from any permutation of an append.
The witnesses and both output permutations remain explicit. -/
theorem permSplitPartFree {V : List Kind}
    {H : List (Form sig V)} (source left right : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H
      (perm source (appendExpr left right))) :
    JointDerives evidenceFamily .free H (splitPart source left right) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have renamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (V := []) (W := V) (H := []) rho permSplitAll
  simp only [Form.rename, rename_permSplitMotive] at renamed
  have atSource := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H) (sort := ctx)
    (body := permSplitMotive (V := V) ctx) source
    (weakenFromEmpty (H := H) renamed)
  rw [open_permSplitMotive] at atSource
  exact permSplitApply source left right atSource permutation

end Logic.Reasoning.Specification.Propositional.PermutationTheory
