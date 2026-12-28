import Logic.Reasoning.Specification.Propositional.EvidenceFormulas

/-! Relations and laws for exact occurrence selection and ordered
partitioning inside the joint reasoning judgment. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

private theorem subst_head_rename_weaken {V : List Kind} {sort result : Kind}
    (value : Term sig V sort) (term : Term sig V result) :
    Term.subst (Sub.head sort value) (Term.rename (Ren.weaken sort) term) = term :=
  Term.open_weaken sort value term

private theorem open_selectionSelected {V : List Kind}
    (witness : Expr V .selection) :
    Term.subst (Sub.head .selection witness)
      (selectionSelectedAt (.var (.head (V := V) .selection))) =
      selectionSelectedAt witness := by
  unfold selectionSelectedAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem open_selectionSource {V : List Kind}
    (witness : Expr V .selection) :
    Term.subst (Sub.head .selection witness)
      (selectionSourceAt (.var (.head (V := V) .selection))) =
      selectionSourceAt witness := by
  unfold selectionSourceAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem open_selectionResidual {V : List Kind}
    (witness : Expr V .selection) :
    Term.subst (Sub.head .selection witness)
      (selectionResidualAt (.var (.head (V := V) .selection))) =
      selectionResidualAt witness := by
  unfold selectionResidualAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem open_partitionSource {V : List Kind}
    (witness : Expr V .partition) :
    Term.subst (Sub.head .partition witness)
      (partitionSourceAt (.var (.head (V := V) .partition))) =
      partitionSourceAt witness := by
  unfold partitionSourceAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem open_partitionLeft {V : List Kind}
    (witness : Expr V .partition) :
    Term.subst (Sub.head .partition witness)
      (partitionLeftAt (.var (.head (V := V) .partition))) =
      partitionLeftAt witness := by
  unfold partitionLeftAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem open_partitionRight {V : List Kind}
    (witness : Expr V .partition) :
    Term.subst (Sub.head .partition witness)
      (partitionRightAt (.var (.head (V := V) .partition))) =
      partitionRightAt witness := by
  unfold partitionRightAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

theorem open_selectBody_head {V : List Kind} (witness : Expr V .selection)
    (selected : Expr V item) (source residual : Expr V ctx) :
    Form.openBinder witness (selectBody selected source residual) =
      .conj (.eq (selectionSelectedAt witness) selected)
        (.conj (.eq (selectionSourceAt witness) source)
          (.eq (selectionResidualAt witness) residual)) := by
  unfold Form.openBinder selectBody
  simp only [Form.subst, subst_head_rename_weaken,
    open_selectionSelected, open_selectionSource, open_selectionResidual]

theorem open_partBody_head {V : List Kind} (witness : Expr V .partition)
    (source left right : Expr V ctx) :
    Form.openBinder witness (partBody source left right) =
      .conj (.eq (partitionSourceAt witness) source)
        (.conj (.eq (partitionLeftAt witness) left)
          (.eq (partitionRightAt witness) right)) := by
  unfold Form.openBinder partBody
  simp only [Form.subst, subst_head_rename_weaken,
    open_partitionSource, open_partitionLeft, open_partitionRight]

private theorem rename_selectionSelected {V W : List Kind} (rho : Ren V W)
    (selection : Expr V .selection) :
    Term.rename rho (selectionSelectedAt selection) =
      selectionSelectedAt (Term.rename rho selection) := by
  unfold selectionSelectedAt
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_selectionSource {V W : List Kind} (rho : Ren V W)
    (selection : Expr V .selection) :
    Term.rename rho (selectionSourceAt selection) =
      selectionSourceAt (Term.rename rho selection) := by
  unfold selectionSourceAt
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_selectionResidual {V W : List Kind} (rho : Ren V W)
    (selection : Expr V .selection) :
    Term.rename rho (selectionResidualAt selection) =
      selectionResidualAt (Term.rename rho selection) := by
  unfold selectionResidualAt
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_partitionSource {V W : List Kind} (rho : Ren V W)
    (partition : Expr V .partition) :
    Term.rename rho (partitionSourceAt partition) =
      partitionSourceAt (Term.rename rho partition) := by
  unfold partitionSourceAt
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_partitionLeft {V W : List Kind} (rho : Ren V W)
    (partition : Expr V .partition) :
    Term.rename rho (partitionLeftAt partition) =
      partitionLeftAt (Term.rename rho partition) := by
  unfold partitionLeftAt
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_partitionRight {V W : List Kind} (rho : Ren V W)
    (partition : Expr V .partition) :
    Term.rename rho (partitionRightAt partition) =
      partitionRightAt (Term.rename rho partition) := by
  unfold partitionRightAt
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_lift_weaken {V W : List Kind} (rho : Ren V W)
    {sort result : Kind} (term : Term sig V result) :
    Term.rename (Ren.lift sort rho) (Term.rename (Ren.weaken sort) term) =
      Term.rename (Ren.weaken sort) (Term.rename rho term) := by
  rw [Term.rename_comp, Term.rename_comp]
  apply Term.rename_congr
  intro current entry
  rfl

private theorem rename_lift_head {V W : List Kind} (rho : Ren V W)
    (sort : Kind) :
    Term.rename (signature := sig) (Ren.lift sort rho)
        (Term.var (signature := sig) (.head (V := V) sort)) =
      Term.var (signature := sig) (.head (V := W) sort) := rfl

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

private theorem rename_appendExpr_evidence {V W : List Kind} (rho : Ren V W)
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

theorem rename_select {V W : List Kind} (rho : Ren V W)
    (selected : Expr V item) (source residual : Expr V ctx) :
    Form.rename rho (select selected source residual) =
      select (Term.rename rho selected) (Term.rename rho source)
        (Term.rename rho residual) := by
  unfold select
  simp only [selectBody, Form.rename, rename_selectionSelected,
    rename_selectionSource, rename_selectionResidual,
    rename_lift_weaken, rename_lift_head]

theorem rename_part {V W : List Kind} (rho : Ren V W)
    (source left right : Expr V ctx) :
    Form.rename rho (part source left right) =
      part (Term.rename rho source) (Term.rename rho left)
        (Term.rename rho right) := by
  unfold part
  simp only [partBody, Form.rename, rename_partitionSource,
    rename_partitionLeft, rename_partitionRight, rename_lift_weaken,
    rename_lift_head]

private theorem eqCons {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    {left right : Expr V ctx}
    (same : JointDerives evidenceFamily mode H (.eq left right)) :
    JointDerives evidenceFamily mode H (.eq (cons head left) (cons head right)) := by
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
        exact subst_head_rename_weaken tail head
    | Fin.mk 1 _ => rfl
  simpa [opened left, opened right] using transported

private theorem eqConsHead {mode : RMode} {V : List Kind}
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
        exact subst_head_rename_weaken head tail
  simpa [opened left, opened right] using transported

private theorem eqLength {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {left right : Expr V ctx}
    (same : JointDerives evidenceFamily mode H (.eq left right)) :
    JointDerives evidenceFamily mode H
      (.eq (lengthCall left) (lengthCall right)) := by
  let context : Term sig (ctx :: V) (Kind.data .label) :=
    lengthCall (.var (.head (V := V) ctx))
  have transported := JointDerives.eqCongr
    (family := evidenceFamily) (mode := mode) context same
  have opened : forall value : Expr V ctx,
      Term.openBinder value context = lengthCall value := by
    intro value
    unfold context lengthCall Term.openBinder
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
  simpa only [opened left, opened right] using transported

private theorem eqAppendLeft {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (suffix : Expr V ctx)
    {left right : Expr V ctx}
    (same : JointDerives evidenceFamily mode H (.eq left right)) :
    JointDerives evidenceFamily mode H
      (.eq (appendExpr left suffix) (appendExpr right suffix)) := by
  let context : Term sig (ctx :: V) ctx :=
    appendExpr (.var (.head (V := V) ctx))
      (Term.rename (Ren.weaken ctx) suffix)
  have transported := JointDerives.eqCongr
    (family := evidenceFamily) (mode := mode) context same
  have opened : forall value : Expr V ctx,
      Term.openBinder value context = appendExpr value suffix := by
    intro value
    unfold context appendExpr Term.openBinder
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ =>
        change Term.subst (Sub.head ctx value)
          (Term.rename (Ren.weaken ctx) suffix) = suffix
        exact subst_head_rename_weaken value suffix
  simpa only [opened left, opened right] using transported

private theorem eqAppendRight {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (before : Expr V ctx)
    {left right : Expr V ctx}
    (same : JointDerives evidenceFamily mode H (.eq left right)) :
    JointDerives evidenceFamily mode H
      (.eq (appendExpr before left) (appendExpr before right)) := by
  let context : Term sig (ctx :: V) ctx :=
    appendExpr (Term.rename (Ren.weaken ctx) before)
      (.var (.head (V := V) ctx))
  have transported := JointDerives.eqCongr
    (family := evidenceFamily) (mode := mode) context same
  have opened : forall value : Expr V ctx,
      Term.openBinder value context = appendExpr before value := by
    intro value
    unfold context appendExpr Term.openBinder
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        change Term.subst (Sub.head ctx value)
          (Term.rename (Ren.weaken ctx) before) = before
        exact subst_head_rename_weaken value before
    | Fin.mk 1 _ => rfl
  simpa only [opened left, opened right] using transported

private theorem contextConsHead_eq {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {left right : Expr V item}
    {leftTail rightTail : Expr V ctx}
    (same : JointDerives evidenceFamily mode H
      (.eq (cons left leftTail) (cons right rightTail))) :
    JointDerives evidenceFamily mode H (.eq left right) :=
  JointDerives.constructorInject
    (family := evidenceFamily) (mode := mode) (H := H)
    (sort := ctx) contextConsNode
    (Fin.mk 0 (by decide))
    (fun | Fin.mk 0 _ => left | Fin.mk 1 _ => leftTail)
    (fun | Fin.mk 0 _ => right | Fin.mk 1 _ => rightTail)
    same

private theorem contextConsTail_eq {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {left right : Expr V item}
    {leftTail rightTail : Expr V ctx}
    (same : JointDerives evidenceFamily mode H
      (.eq (cons left leftTail) (cons right rightTail))) :
    JointDerives evidenceFamily mode H (.eq leftTail rightTail) :=
  JointDerives.constructorInject
    (family := evidenceFamily) (mode := mode) (H := H)
    (sort := ctx) contextConsNode
    (Fin.mk 1 (by decide))
    (fun | Fin.mk 0 _ => left | Fin.mk 1 _ => leftTail)
    (fun | Fin.mk 0 _ => right | Fin.mk 1 _ => rightTail)
    same

private theorem contextNil_ne_cons {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item) (tail : Expr V ctx)
    (same : JointDerives evidenceFamily mode H
      (.eq (nil (V := V)) (cons head tail))) :
    JointDerives evidenceFamily mode H (.false (V := V)) :=
  JointDerives.constructorClash
    (family := evidenceFamily) (mode := mode) (H := H)
    (Node.original .contextNil) (Node.original .contextCons)
    (by intro equal; cases equal) rfl
    (fun index => nomatch index)
    (fun | Fin.mk 0 _ => head | Fin.mk 1 _ => tail)
    same

private theorem eqLabelSucc {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {left right : Expr V (Kind.data .label)}
    (same : JointDerives evidenceFamily mode H (.eq left right)) :
    JointDerives evidenceFamily mode H
      (.eq (labelSuccTerm left) (labelSuccTerm right)) := by
  let context : Term sig (Kind.data .label :: V) (Kind.data .label) :=
    labelSuccTerm (.var (.head (V := V) (Kind.data .label)))
  have transported := JointDerives.eqCongr
    (family := evidenceFamily) (mode := mode) context same
  have opened : forall value : Expr V (Kind.data .label),
      Term.openBinder value context = labelSuccTerm value := by
    intro value
    unfold context labelSuccTerm Term.openBinder
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
  simpa only [opened left, opened right] using transported

private theorem evidenceReflexive {V : List Kind} {H : List (Form sig V)}
    (context : Expr V ctx) :
    JointDerives evidenceFamily .free H (perm context context) :=
  liftContextJoint (contextReflexiveAt (H := H) context)

private theorem evidenceKeepApply {V : List Kind} {H : List (Form sig V)}
    (head : Expr V item) (source target : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H (perm source target)) :
    JointDerives evidenceFamily .free H
      (perm (cons head source) (cons head target)) :=
  JointDerives.impElim
    (liftContextJoint (contextKeepImpAt (H := H) head source target)) proof

private theorem evidenceSwapApply {V : List Kind} {H : List (Form sig V)}
    (first second : Expr V item) (source target : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H (perm source target)) :
    JointDerives evidenceFamily .free H
      (perm (cons first (cons second source))
        (cons second (cons first target))) :=
  JointDerives.impElim
    (liftContextJoint (contextSwapImpAt (H := H)
      first second source target)) proof

private theorem evidenceTransApply {V : List Kind} {H : List (Form sig V)}
    {source middle target : Expr V ctx}
    (left : JointDerives evidenceFamily .free H (perm source middle))
    (right : JointDerives evidenceFamily .free H (perm middle target)) :
    JointDerives evidenceFamily .free H (perm source target) :=
  JointDerives.impElim (JointDerives.impElim
    (liftContextJoint (contextTransImpAt (H := H)
      source middle target)) left) right

theorem selectHere {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (residual : Expr V ctx) :
    JointDerives evidenceFamily mode H
      (select selected (cons selected residual) residual) := by
  unfold select
  apply JointDerives.exIntro (family := evidenceFamily) (mode := mode) (H := H)
    (sort := .selection)
    (body := selectBody selected (cons selected residual) residual)
    (term := selectHereTerm selected residual)
  rw [open_selectBody_head]
  exact JointDerives.conjIntro
    (selectionHereSelected_equation (mode := mode) (H := H)
      selected residual)
    (JointDerives.conjIntro
      (selectionHereSource_equation (mode := mode) (H := H)
        selected residual)
      (selectionHereResidual_equation (mode := mode) (H := H)
        selected residual))

theorem selectThere {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (head : Expr V item)
    (tail residual : Expr V ctx)
    (selection : JointDerives evidenceFamily mode H
      (select selected tail residual)) :
    JointDerives evidenceFamily mode H
      (select selected (cons head tail) (cons head residual)) :=
  JointDerives.exElim (family := evidenceFamily) (mode := mode) (H := H)
    (sort := Kind.selection) (body := selectBody selected tail residual)
    (goal := select selected (cons head tail) (cons head residual))
    selection (by
      rw [rename_select, rename_cons, rename_cons]
      let body := selectBody selected tail residual
      let witness : Expr (Kind.selection :: V) Kind.selection :=
        .var (.head (V := V) Kind.selection)
      let head' := Term.rename (Ren.weaken Kind.selection) head
      have old : JointDerives evidenceFamily mode
          (body :: Form.renameList (Ren.weaken Kind.selection) H) body :=
        .hyp (List.Mem.head _)
      have oldSelected := JointDerives.conjElimLeft old
      have oldSource := JointDerives.conjElimLeft
        (JointDerives.conjElimRight old)
      have oldResidual := JointDerives.conjElimRight
        (JointDerives.conjElimRight old)
      unfold select
      apply JointDerives.exIntro (family := evidenceFamily)
        (mode := mode)
        (H := body :: Form.renameList (Ren.weaken Kind.selection) H)
        (sort := Kind.selection)
        (body := selectBody
          (Term.rename (Ren.weaken Kind.selection) selected)
          (cons head'
            (Term.rename (Ren.weaken Kind.selection) tail))
          (cons head'
            (Term.rename (Ren.weaken Kind.selection) residual)))
        (term := selectThereTerm head' witness)
      rw [open_selectBody_head]
      have selectedEq := JointDerives.eqTrans
        (selectionThereSelected_equation (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.selection) H)
          head' witness) oldSelected
      have sourceStep := selectionThereSource_equation (mode := mode)
        (H := body :: Form.renameList (Ren.weaken Kind.selection) H)
        head' witness
      have sourceEq := JointDerives.eqTrans sourceStep
        (eqCons (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.selection) H)
          head' oldSource)
      have residualStep := selectionThereResidual_equation (mode := mode)
        (H := body :: Form.renameList (Ren.weaken Kind.selection) H)
        head' witness
      have residualEq := JointDerives.eqTrans residualStep
        (eqCons (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.selection) H)
          head' oldResidual)
      exact JointDerives.conjIntro selectedEq
        (JointDerives.conjIntro sourceEq residualEq))

theorem partEmpty {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} :
    JointDerives evidenceFamily mode H
      (part (nil (V := V)) (nil (V := V)) (nil (V := V))) := by
  unfold part
  apply JointDerives.exIntro (family := evidenceFamily) (mode := mode) (H := H)
    (sort := Kind.partition)
    (body := partBody (nil (V := V)) (nil (V := V)) (nil (V := V)))
    (term := partEmptyTerm (V := V))
  rw [open_partBody_head]
  exact JointDerives.conjIntro
    (partitionEmptySource_equation (mode := mode) (H := H))
    (JointDerives.conjIntro
      (partitionEmptyLeft_equation (mode := mode) (H := H))
      (partitionEmptyRight_equation (mode := mode) (H := H)))

theorem partLeft {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (source left right : Expr V ctx)
    (partition : JointDerives evidenceFamily mode H
      (part source left right)) :
    JointDerives evidenceFamily mode H
      (part (cons head source) (cons head left) right) :=
  JointDerives.exElim (family := evidenceFamily) (mode := mode) (H := H)
    (sort := Kind.partition) (body := partBody source left right)
    (goal := part (cons head source) (cons head left) right)
    partition (by
      rw [rename_part, rename_cons, rename_cons]
      let body := partBody source left right
      let witness : Expr (Kind.partition :: V) Kind.partition :=
        .var (.head (V := V) Kind.partition)
      let head' := Term.rename (Ren.weaken Kind.partition) head
      let source' := Term.rename (Ren.weaken Kind.partition) source
      let left' := Term.rename (Ren.weaken Kind.partition) left
      let right' := Term.rename (Ren.weaken Kind.partition) right
      have old : JointDerives evidenceFamily mode
          (body :: Form.renameList (Ren.weaken Kind.partition) H) body :=
        .hyp (List.Mem.head _)
      have oldSource := JointDerives.conjElimLeft old
      have oldLeft := JointDerives.conjElimLeft
        (JointDerives.conjElimRight old)
      have oldRight := JointDerives.conjElimRight
        (JointDerives.conjElimRight old)
      unfold part
      apply JointDerives.exIntro (family := evidenceFamily)
        (mode := mode)
        (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
        (sort := Kind.partition)
        (body := partBody (cons head' source') (cons head' left') right')
        (term := partLeftTerm head' witness)
      rw [open_partBody_head]
      have sourceEq := JointDerives.eqTrans
        (partitionLeftSource_equation (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' witness)
        (eqCons (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' oldSource)
      have leftEq := JointDerives.eqTrans
        (partitionLeftLeft_equation (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' witness)
        (eqCons (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' oldLeft)
      have rightEq := JointDerives.eqTrans
        (partitionLeftRight_equation (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' witness) oldRight
      exact JointDerives.conjIntro sourceEq
        (JointDerives.conjIntro leftEq rightEq))

theorem partRight {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (source left right : Expr V ctx)
    (partition : JointDerives evidenceFamily mode H
      (part source left right)) :
    JointDerives evidenceFamily mode H
      (part (cons head source) left (cons head right)) :=
  JointDerives.exElim (family := evidenceFamily) (mode := mode) (H := H)
    (sort := Kind.partition) (body := partBody source left right)
    (goal := part (cons head source) left (cons head right))
    partition (by
      rw [rename_part, rename_cons, rename_cons]
      let body := partBody source left right
      let witness : Expr (Kind.partition :: V) Kind.partition :=
        .var (.head (V := V) Kind.partition)
      let head' := Term.rename (Ren.weaken Kind.partition) head
      let source' := Term.rename (Ren.weaken Kind.partition) source
      let left' := Term.rename (Ren.weaken Kind.partition) left
      let right' := Term.rename (Ren.weaken Kind.partition) right
      have old : JointDerives evidenceFamily mode
          (body :: Form.renameList (Ren.weaken Kind.partition) H) body :=
        .hyp (List.Mem.head _)
      have oldSource := JointDerives.conjElimLeft old
      have oldLeft := JointDerives.conjElimLeft
        (JointDerives.conjElimRight old)
      have oldRight := JointDerives.conjElimRight
        (JointDerives.conjElimRight old)
      unfold part
      apply JointDerives.exIntro (family := evidenceFamily)
        (mode := mode)
        (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
        (sort := Kind.partition)
        (body := partBody (cons head' source') left' (cons head' right'))
        (term := partRightTerm head' witness)
      rw [open_partBody_head]
      have sourceEq := JointDerives.eqTrans
        (partitionRightSource_equation (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' witness)
        (eqCons (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' oldSource)
      have leftEq := JointDerives.eqTrans
        (partitionRightLeft_equation (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' witness) oldLeft
      have rightEq := JointDerives.eqTrans
        (partitionRightRight_equation (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' witness)
        (eqCons (mode := mode)
          (H := body :: Form.renameList (Ren.weaken Kind.partition) H)
          head' oldRight)
      exact JointDerives.conjIntro sourceEq
        (JointDerives.conjIntro leftEq rightEq))

private theorem evidenceAppendNilAt {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (suffix : Expr V ctx) :
    JointDerives evidenceFamily mode H
      (.eq (appendExpr (nil (V := V)) suffix) suffix) :=
  liftContextJoint
    (jointAppendNilAt (mode := mode)
      (H := H) (V := V) suffix)

private theorem evidenceAppendConsAt {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (tail suffix : Expr V ctx) :
    JointDerives evidenceFamily mode H
      (.eq (appendExpr (cons head tail) suffix)
        (cons head (appendExpr tail suffix))) :=
  liftContextJoint
    (jointAppendConsAt (mode := mode)
      (H := H) (V := V) head tail suffix)

private theorem evidenceRotateHeadAt {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (suffix left : Expr V ctx) :
    JointDerives evidenceFamily .free H
      (perm (appendExpr left (cons head suffix))
        (cons head (appendExpr left suffix))) := by
  have base := liftContextJoint (rotateHead (V := V) head suffix left)
  induction H with
  | nil => exact base
  | cons formula rest induction => exact induction.weaken

private theorem evidenceSwapAppendHeadAt {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (suffix left : Expr V ctx) :
    JointDerives evidenceFamily .free H
      (perm (cons head (appendExpr left suffix))
        (appendExpr left (cons head suffix))) :=
  by
    have base := liftContextJoint
      (contextSymmetricApply (H := []) (V := V)
        (rotateHead (V := V) head suffix left))
    induction H with
    | nil => exact base
    | cons formula rest induction => exact induction.weaken

private theorem open_partitionAppend {V : List Kind}
    (witness : Expr V .partition) :
    Term.subst (Sub.head .partition witness)
      (appendExpr
        (partitionLeftAt (.var (.head (V := V) .partition)))
        (partitionRightAt (.var (.head (V := V) .partition)))) =
      appendExpr (partitionLeftAt witness) (partitionRightAt witness) := by
  unfold appendExpr
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => exact open_partitionLeft witness
  | Fin.mk 1 _ => exact open_partitionRight witness

private def partitionPermMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .partition =>
      let witness : Expr (Kind.partition :: V) .partition :=
        .var (.head (V := V) Kind.partition)
      perm (partitionSourceAt witness)
        (appendExpr (partitionLeftAt witness) (partitionRightAt witness))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem rename_partitionPermMotive {V W : List Kind}
    (rho : Ren V W) :
    Form.rename (Ren.lift .partition rho)
      (partitionPermMotive (V := V) .partition) =
      partitionPermMotive (V := W) .partition := by
  unfold partitionPermMotive
  rw [rename_perm, rename_appendExpr_evidence]
  change perm
    (Term.rename (Ren.lift .partition rho)
      (partitionSourceAt (.var (.head (V := V) .partition))))
    (appendExpr
      (Term.rename (Ren.lift .partition rho)
        (partitionLeftAt (.var (.head (V := V) .partition))))
      (Term.rename (Ren.lift .partition rho)
        (partitionRightAt (.var (.head (V := V) .partition))))) =
    perm
      (partitionSourceAt (.var (.head (V := W) .partition)))
      (appendExpr
        (partitionLeftAt (.var (.head (V := W) .partition)))
        (partitionRightAt (.var (.head (V := W) .partition))))
  rw [rename_partitionSource, rename_partitionLeft, rename_partitionRight]
  rfl

private theorem open_partitionPerm {V : List Kind}
    (witness : Expr V .partition) :
    Form.openBinder witness (partitionPermMotive (V := V) .partition) =
      perm (partitionSourceAt witness)
        (appendExpr (partitionLeftAt witness) (partitionRightAt witness)) := by
  unfold partitionPermMotive Form.openBinder perm valid
  simp only [Form.subst, subst_call, Term.subst_lift_weaken,
    open_partitionSource, open_partitionAppend]
  congr

private theorem partitionEmptyConstructorTerm :
    Form.constructorTerm (V := []) grammar Node.partEmpty =
      partEmptyTerm (V := []) := by
  dsimp only [Form.constructorTerm, partEmptyTerm]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem partitionLeftConstructorTerm :
    Form.constructorTerm (V := []) grammar Node.partLeft =
      partLeftTerm
        (.var (.head (V := [Kind.partition]) item))
        (.var (.tail item (.head (V := []) Kind.partition))) := by
  dsimp only [Form.constructorTerm, partLeftTerm]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem partitionRightConstructorTerm :
    Form.constructorTerm (V := []) grammar Node.partRight =
      partRightTerm
        (.var (.head (V := [Kind.partition]) item))
        (.var (.tail item (.head (V := []) Kind.partition))) := by
  dsimp only [Form.constructorTerm, partRightTerm]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem partitionEmptyInstantiated :
    Form.instantiateUnder ([] : List Kind)
      (Form.constructorTerm (V := []) grammar Node.partEmpty)
      (partitionPermMotive (V := []) .partition) =
    perm (partitionSourceAt (partEmptyTerm (V := [])))
      (appendExpr (partitionLeftAt (partEmptyTerm (V := [])))
        (partitionRightAt (partEmptyTerm (V := [])))) := by
  unfold Form.instantiateUnder
  rw [rename_partitionPermMotive, open_partitionPerm,
    partitionEmptyConstructorTerm]

private theorem partitionLeftInstantiated :
    Form.instantiateUnder [item, Kind.partition]
      (Form.constructorTerm (V := []) grammar Node.partLeft)
      (partitionPermMotive (V := []) .partition) =
    perm
      (partitionSourceAt
        (partLeftTerm
          (.var (.head (V := [Kind.partition]) item))
          (.var (.tail item (.head (V := []) Kind.partition)))))
      (appendExpr
        (partitionLeftAt
          (partLeftTerm
            (.var (.head (V := [Kind.partition]) item))
            (.var (.tail item (.head (V := []) Kind.partition)))))
        (partitionRightAt
          (partLeftTerm
            (.var (.head (V := [Kind.partition]) item))
            (.var (.tail item (.head (V := []) Kind.partition)))))) := by
  unfold Form.instantiateUnder
  rw [rename_partitionPermMotive, open_partitionPerm,
    partitionLeftConstructorTerm]

private theorem partitionRightInstantiated :
    Form.instantiateUnder [item, Kind.partition]
      (Form.constructorTerm (V := []) grammar Node.partRight)
      (partitionPermMotive (V := []) .partition) =
    perm
      (partitionSourceAt
        (partRightTerm
          (.var (.head (V := [Kind.partition]) item))
          (.var (.tail item (.head (V := []) Kind.partition)))))
      (appendExpr
        (partitionLeftAt
          (partRightTerm
            (.var (.head (V := [Kind.partition]) item))
            (.var (.tail item (.head (V := []) Kind.partition)))))
        (partitionRightAt
          (partRightTerm
            (.var (.head (V := [Kind.partition]) item))
            (.var (.tail item (.head (V := []) Kind.partition)))))) := by
  unfold Form.instantiateUnder
  rw [rename_partitionPermMotive, open_partitionPerm,
    partitionRightConstructorTerm]

private theorem partitionLeftHypothesis :
    Form.constructorHypothesis grammar (partitionPermMotive (V := []))
        Node.partLeft (Fin.mk 1 (by simp [fields])) =
      perm
        (partitionSourceAt
          (.var (.tail item (.head (V := []) Kind.partition))))
        (appendExpr
          (partitionLeftAt
            (.var (.tail item (.head (V := []) Kind.partition))))
          (partitionRightAt
            (.var (.tail item (.head (V := []) Kind.partition))))) := by
  unfold Form.constructorHypothesis Form.instantiateUnder
  dsimp only [fields]
  change Form.openBinder
    (.var (.tail item (.head (V := []) Kind.partition)))
    (Form.rename
      (Ren.lift .partition
        (fun _ entry => Var.under [item, Kind.partition] entry))
      (partitionPermMotive (V := []) .partition)) = _
  rw [rename_partitionPermMotive, open_partitionPerm]

private theorem partitionRightHypothesis :
    Form.constructorHypothesis grammar (partitionPermMotive (V := []))
        Node.partRight (Fin.mk 1 (by simp [fields])) =
      perm
        (partitionSourceAt
          (.var (.tail item (.head (V := []) Kind.partition))))
        (appendExpr
          (partitionLeftAt
            (.var (.tail item (.head (V := []) Kind.partition))))
          (partitionRightAt
            (.var (.tail item (.head (V := []) Kind.partition))))) := by
  unfold Form.constructorHypothesis Form.instantiateUnder
  dsimp only [fields]
  change Form.openBinder
    (.var (.tail item (.head (V := []) Kind.partition)))
    (Form.rename
      (Ren.lift .partition
        (fun _ entry => Var.under [item, Kind.partition] entry))
      (partitionPermMotive (V := []) .partition)) = _
  rw [rename_partitionPermMotive, open_partitionPerm]

private theorem partitionIdentityCase (constructor : grammar.Constructor)
    (notPartition : grammar.resultSort constructor = Kind.partition -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (partitionPermMotive (V := [])) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notPartition rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             partitionPermMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | empty | keep | swap | trans | selectHere | selectThere =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        partitionPermMotive]
      exact JointDerives.eqRefl _
  | partEmpty | partLeft | partRight =>
      exact False.elim (notPartition rfl)

private theorem partitionEmptyCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (partitionPermMotive (V := []))
        Node.partEmpty) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder []
      (Form.constructorTerm (V := []) grammar Node.partEmpty)
      (partitionPermMotive (V := []) .partition))
  rw [partitionEmptyInstantiated]
  let witness := partEmptyTerm (V := [])
  have sourceEq := partitionEmptySource_equation (mode := .free) (H := [])
    (V := [])
  have leftEq := partitionEmptyLeft_equation (mode := .free) (H := [])
    (V := [])
  have rightEq := partitionEmptyRight_equation (mode := .free) (H := [])
    (V := [])
  have nilAppend := evidenceAppendNilAt (mode := .free) (H := [])
    (V := []) (nil (V := []))
  have base := perm_replace_right (family := evidenceFamily)
    (JointDerives.eqSymm nilAppend)
    (evidenceReflexive (H := []) (nil (V := [])))
  have leftStep := eqAppendLeft (mode := .free) (H := [])
    (suffix := nil (V := [])) (JointDerives.eqSymm leftEq)
  have rightStep := eqAppendRight (mode := .free) (H := [])
    (before := partitionLeftAt witness) (JointDerives.eqSymm rightEq)
  have targetEq := JointDerives.eqTrans leftStep rightStep
  have atTarget := perm_replace_right (family := evidenceFamily)
    targetEq base
  exact perm_replace_left (family := evidenceFamily)
    (JointDerives.eqSymm sourceEq) atTarget

private theorem partitionLeftPermAt {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .partition)
    (restPerm : JointDerives evidenceFamily .free H
      (perm (partitionSourceAt rest)
        (appendExpr (partitionLeftAt rest) (partitionRightAt rest)))) :
    JointDerives evidenceFamily .free H
      (perm (partitionSourceAt (partLeftTerm head rest))
        (appendExpr (partitionLeftAt (partLeftTerm head rest))
          (partitionRightAt (partLeftTerm head rest)))) := by
  let witness := partLeftTerm head rest
  have kept := evidenceKeepApply (H := H) head
    (partitionSourceAt rest)
    (appendExpr (partitionLeftAt rest) (partitionRightAt rest)) restPerm
  have appended := evidenceAppendConsAt (mode := .free) (H := H)
    head (partitionLeftAt rest) (partitionRightAt rest)
  have atAppend := perm_replace_right (family := evidenceFamily)
    (JointDerives.eqSymm appended) kept
  have sourceEq := partitionLeftSource_equation (mode := .free) (H := H)
    head rest
  have leftEq := partitionLeftLeft_equation (mode := .free) (H := H)
    head rest
  have rightEq := partitionLeftRight_equation (mode := .free) (H := H)
    head rest
  have targetLeft := eqAppendLeft (mode := .free) (H := H)
    (suffix := partitionRightAt rest) (JointDerives.eqSymm leftEq)
  have targetRight := eqAppendRight (mode := .free) (H := H)
    (before := partitionLeftAt witness) (JointDerives.eqSymm rightEq)
  have targetEq := JointDerives.eqTrans targetLeft targetRight
  have atTarget := perm_replace_right (family := evidenceFamily)
    targetEq atAppend
  exact perm_replace_left (family := evidenceFamily)
    (JointDerives.eqSymm sourceEq) atTarget

private theorem partitionRightPermAt {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .partition)
    (restPerm : JointDerives evidenceFamily .free H
      (perm (partitionSourceAt rest)
        (appendExpr (partitionLeftAt rest) (partitionRightAt rest)))) :
    JointDerives evidenceFamily .free H
      (perm (partitionSourceAt (partRightTerm head rest))
        (appendExpr (partitionLeftAt (partRightTerm head rest))
          (partitionRightAt (partRightTerm head rest)))) := by
  let witness := partRightTerm head rest
  have kept := evidenceKeepApply (H := H) head
    (partitionSourceAt rest)
    (appendExpr (partitionLeftAt rest) (partitionRightAt rest)) restPerm
  have moved := evidenceSwapAppendHeadAt (H := H) head
    (partitionRightAt rest) (partitionLeftAt rest)
  have permuted := evidenceTransApply (H := H) kept moved
  have sourceEq := partitionRightSource_equation (mode := .free) (H := H)
    head rest
  have leftEq := partitionRightLeft_equation (mode := .free) (H := H)
    head rest
  have rightEq := partitionRightRight_equation (mode := .free) (H := H)
    head rest
  have targetLeft := eqAppendLeft (mode := .free) (H := H)
    (suffix := cons head (partitionRightAt rest))
    (JointDerives.eqSymm leftEq)
  have targetRight := eqAppendRight (mode := .free) (H := H)
    (before := partitionLeftAt witness) (JointDerives.eqSymm rightEq)
  have targetEq := JointDerives.eqTrans targetLeft targetRight
  have atTarget := perm_replace_right (family := evidenceFamily)
    targetEq permuted
  exact perm_replace_left (family := evidenceFamily)
    (JointDerives.eqSymm sourceEq) atTarget

private theorem partitionLeftCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (partitionPermMotive (V := []))
        Node.partLeft) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder [item, Kind.partition]
      (Form.constructorTerm (V := []) grammar Node.partLeft)
      (partitionPermMotive (V := []) .partition))
  rw [partitionLeftInstantiated]
  let head : Expr [item, Kind.partition] item :=
    .var (.head (V := [Kind.partition]) item)
  let rest : Expr [item, Kind.partition] Kind.partition :=
    .var (.tail item (.head (V := []) Kind.partition))
  let H : List (Form sig [item, Kind.partition]) :=
    Form.constructorHypothesis grammar (partitionPermMotive (V := []))
        Node.partLeft (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (partitionPermMotive (V := []))
        Node.partLeft (Fin.mk 0 (by simp [fields])) :: []
  have restRaw : JointDerives evidenceFamily .free H
      (Form.constructorHypothesis grammar (partitionPermMotive (V := []))
        Node.partLeft (Fin.mk 1 (by simp [fields]))) :=
    JointDerives.hyp (List.Mem.head _)
  rw [partitionLeftHypothesis] at restRaw
  exact partitionLeftPermAt head rest restRaw

private theorem partitionRightCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (partitionPermMotive (V := []))
        Node.partRight) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder [item, Kind.partition]
      (Form.constructorTerm (V := []) grammar Node.partRight)
      (partitionPermMotive (V := []) .partition))
  rw [partitionRightInstantiated]
  let head : Expr [item, Kind.partition] item :=
    .var (.head (V := [Kind.partition]) item)
  let rest : Expr [item, Kind.partition] Kind.partition :=
    .var (.tail item (.head (V := []) Kind.partition))
  let H : List (Form sig [item, Kind.partition]) :=
    Form.constructorHypothesis grammar (partitionPermMotive (V := []))
        Node.partRight (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (partitionPermMotive (V := []))
        Node.partRight (Fin.mk 0 (by simp [fields])) :: []
  have restRaw : JointDerives evidenceFamily .free H
      (Form.constructorHypothesis grammar (partitionPermMotive (V := []))
        Node.partRight (Fin.mk 1 (by simp [fields]))) :=
    JointDerives.hyp (List.Mem.head _)
  rw [partitionRightHypothesis] at restRaw
  exact partitionRightPermAt head rest restRaw

private theorem partitionPermAll :
    JointDerives evidenceFamily .free []
      (.all Kind.partition (partitionPermMotive (V := []) Kind.partition)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free)
    (H := []) (partitionPermMotive (V := []))
  intro constructor
  cases constructor with
  | partEmpty => exact partitionEmptyCase
  | partLeft => exact partitionLeftCase
  | partRight => exact partitionRightCase
  | original symbol =>
      exact partitionIdentityCase (Node.original symbol) (by
        intro equal
        cases equal)
  | leaf | branch | empty | keep | swap | trans | selectHere | selectThere =>
      exact partitionIdentityCase _ (by intro equal; cases equal)

private theorem partitionPermAt {V : List Kind}
    {H : List (Form sig V)} (witness : Expr V .partition) :
    JointDerives evidenceFamily .free H
      (perm (partitionSourceAt witness)
        (appendExpr (partitionLeftAt witness) (partitionRightAt witness))) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have renamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) rho partitionPermAll
  simp only [Form.renameList, Form.rename, rename_partitionPermMotive] at renamed
  have weakened : JointDerives evidenceFamily .free H
      (.all Kind.partition
        (partitionPermMotive (V := V) Kind.partition)) := by
    induction H with
    | nil => exact renamed
    | cons formula rest induction => exact induction.weaken
  have opened := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H)
    (body := partitionPermMotive (V := V) Kind.partition) witness weakened
  rw [open_partitionPerm] at opened
  exact opened

theorem partPermFree {V : List Kind}
    {H : List (Form sig V)} (source left right : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H (part source left right)) :
    JointDerives evidenceFamily .free H
      (perm source (appendExpr left right)) := by
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := Kind.partition)
    (body := partBody source left right)
    (goal := perm source (appendExpr left right)) proof
  rw [rename_perm, rename_appendExpr_evidence]
  let witness : Expr (Kind.partition :: V) Kind.partition :=
    .var (.head (V := V) Kind.partition)
  let source' := Term.rename (Ren.weaken Kind.partition) source
  let left' := Term.rename (Ren.weaken Kind.partition) left
  let right' := Term.rename (Ren.weaken Kind.partition) right
  let body := partBody source left right
  let H' := Form.renameList (Ren.weaken Kind.partition) H
  have bodyProof : JointDerives evidenceFamily .free (body :: H') body :=
    JointDerives.hyp (List.Mem.head _)
  have sourceEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (partitionSourceAt witness) source') :=
    JointDerives.conjElimLeft bodyProof
  have leftEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (partitionLeftAt witness) left') :=
    JointDerives.conjElimLeft (JointDerives.conjElimRight bodyProof)
  have rightEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (partitionRightAt witness) right') :=
    JointDerives.conjElimRight (JointDerives.conjElimRight bodyProof)
  have leftStep := eqAppendLeft (mode := .free) (H := body :: H')
    (suffix := partitionRightAt witness) leftEq
  have rightStep := eqAppendRight (mode := .free) (H := body :: H')
    (before := left') rightEq
  have targetEq := JointDerives.eqTrans leftStep rightStep
  have atTarget := perm_replace_right (family := evidenceFamily)
    targetEq (partitionPermAt (H := body :: H') witness)
  exact perm_replace_left (family := evidenceFamily) sourceEq atTarget

private theorem selectionHerePermAt {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (residual : Expr V ctx) :
    JointDerives evidenceFamily .free H
      (perm (selectionSourceAt (selectHereTerm selected residual))
        (cons (selectionSelectedAt (selectHereTerm selected residual))
          (selectionResidualAt (selectHereTerm selected residual)))) := by
  let witness := selectHereTerm selected residual
  have sourceEq := selectionHereSource_equation (mode := .free) (H := H)
    selected residual
  have selectedEq := selectionHereSelected_equation (mode := .free) (H := H)
    selected residual
  have residualEq := selectionHereResidual_equation (mode := .free) (H := H)
    selected residual
  have base := evidenceReflexive (H := H) (cons selected residual)
  have atSource := perm_replace_left (family := evidenceFamily)
    (JointDerives.eqSymm sourceEq) base
  have headEq := eqConsHead (mode := .free) (H := H) residual
    (JointDerives.eqSymm selectedEq)
  have tailEq := eqCons (mode := .free) (H := H)
    (selectionSelectedAt witness) (JointDerives.eqSymm residualEq)
  have targetEq := JointDerives.eqTrans headEq tailEq
  exact perm_replace_right (family := evidenceFamily) targetEq atSource

private theorem selectionTherePermAt {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .selection)
    (restPerm : JointDerives evidenceFamily .free H
      (perm (selectionSourceAt rest)
        (cons (selectionSelectedAt rest) (selectionResidualAt rest)))) :
    JointDerives evidenceFamily .free H
      (perm (selectionSourceAt (selectThereTerm head rest))
        (cons (selectionSelectedAt (selectThereTerm head rest))
          (selectionResidualAt (selectThereTerm head rest)))) := by
  let sourceRest := selectionSourceAt rest
  let selectedRest := selectionSelectedAt rest
  let residualRest := selectionResidualAt rest
  have kept := evidenceKeepApply (H := H)
    head sourceRest (cons selectedRest residualRest) restPerm
  have exchanged := evidenceSwapApply (H := H)
    head selectedRest residualRest residualRest
    (evidenceReflexive residualRest)
  have permuted := evidenceTransApply kept exchanged
  have sourceEq := selectionThereSource_equation (mode := .free) (H := H)
    head rest
  have selectedEq := selectionThereSelected_equation (mode := .free) (H := H)
    head rest
  have residualEq := selectionThereResidual_equation (mode := .free) (H := H)
    head rest
  have atSource := perm_replace_left (family := evidenceFamily)
    (JointDerives.eqSymm sourceEq) permuted
  have tailEq := eqCons (mode := .free) (H := H) selectedRest
    (JointDerives.eqSymm residualEq)
  have headEq := eqConsHead (mode := .free) (H := H)
    (selectionResidualAt (selectThereTerm head rest))
    (JointDerives.eqSymm selectedEq)
  exact perm_replace_right (family := evidenceFamily)
    (JointDerives.eqTrans tailEq headEq) atSource

private def selectionPermMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .selection =>
      let witness : Expr (Kind.selection :: V) .selection :=
        .var (.head (V := V) Kind.selection)
      perm (selectionSourceAt witness)
        (cons (selectionSelectedAt witness)
          (selectionResidualAt witness))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem rename_selectionPermMotive {V W : List Kind}
    (rho : Ren V W) :
    Form.rename (Ren.lift .selection rho)
      (selectionPermMotive (V := V) .selection) =
      selectionPermMotive (V := W) .selection := by
  unfold selectionPermMotive
  rw [rename_perm, rename_cons]
  change perm
    (Term.rename (Ren.lift .selection rho)
      (selectionSourceAt (.var (.head (V := V) .selection))))
    (cons (Term.rename (Ren.lift .selection rho)
      (selectionSelectedAt (.var (.head (V := V) .selection))))
      (Term.rename (Ren.lift .selection rho)
        (selectionResidualAt (.var (.head (V := V) .selection))))) =
    perm
      (selectionSourceAt (.var (.head (V := W) .selection)))
      (cons (selectionSelectedAt (.var (.head (V := W) .selection)))
        (selectionResidualAt (.var (.head (V := W) .selection))))
  rw [rename_selectionSource, rename_selectionSelected,
    rename_selectionResidual]
  rfl

private theorem open_selectionCons {V : List Kind}
    (witness : Expr V .selection) :
    Term.subst (Sub.head .selection witness)
      (cons (selectionSelectedAt (.var (.head (V := V) .selection)))
        (selectionResidualAt (.var (.head (V := V) .selection)))) =
      cons (selectionSelectedAt witness) (selectionResidualAt witness) := by
  unfold cons
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => exact open_selectionSelected witness
  | Fin.mk 1 _ => exact open_selectionResidual witness

private theorem open_selectionPerm {V : List Kind}
    (witness : Expr V .selection) :
    Form.openBinder witness (selectionPermMotive (V := V) .selection) =
      perm (selectionSourceAt witness)
        (cons (selectionSelectedAt witness) (selectionResidualAt witness)) := by
  unfold selectionPermMotive Form.openBinder perm valid
  simp only [Form.subst, subst_call, Term.subst_lift_weaken,
    open_selectionSource, open_selectionCons]
  congr

private theorem selectionHereConstructorTerm :
    Form.constructorTerm (V := []) grammar Node.selectHere =
      selectHereTerm
        (.var (.head (V := [ctx]) item))
        (.var (.tail item (.head (V := []) ctx))) := by
  dsimp only [Form.constructorTerm, selectHereTerm]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem selectionThereConstructorTerm :
    Form.constructorTerm (V := []) grammar Node.selectThere =
      selectThereTerm
        (.var (.head (V := [Kind.selection]) item))
        (.var (.tail item (.head (V := []) Kind.selection))) := by
  dsimp only [Form.constructorTerm, selectThereTerm]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem selectionHereInstantiated :
    Form.instantiateUnder [item, ctx]
      (Form.constructorTerm (V := []) grammar Node.selectHere)
      (selectionPermMotive (V := []) .selection) =
    perm
      (selectionSourceAt
        (selectHereTerm
          (.var (.head (V := [ctx]) item))
          (.var (.tail item (.head (V := []) ctx)))))
      (cons
        (selectionSelectedAt
          (selectHereTerm
            (.var (.head (V := [ctx]) item))
            (.var (.tail item (.head (V := []) ctx)))))
        (selectionResidualAt
          (selectHereTerm
            (.var (.head (V := [ctx]) item))
            (.var (.tail item (.head (V := []) ctx)))))) := by
  unfold Form.instantiateUnder
  rw [rename_selectionPermMotive, open_selectionPerm,
    selectionHereConstructorTerm]

private theorem selectionThereInstantiated :
    Form.instantiateUnder [item, Kind.selection]
      (Form.constructorTerm (V := []) grammar Node.selectThere)
      (selectionPermMotive (V := []) .selection) =
    perm
      (selectionSourceAt
        (selectThereTerm
          (.var (.head (V := [Kind.selection]) item))
          (.var (.tail item (.head (V := []) Kind.selection)))))
      (cons
        (selectionSelectedAt
          (selectThereTerm
            (.var (.head (V := [Kind.selection]) item))
            (.var (.tail item (.head (V := []) Kind.selection)))))
        (selectionResidualAt
          (selectThereTerm
            (.var (.head (V := [Kind.selection]) item))
            (.var (.tail item (.head (V := []) Kind.selection)))))) := by
  unfold Form.instantiateUnder
  rw [rename_selectionPermMotive, open_selectionPerm,
    selectionThereConstructorTerm]

private theorem selectionThereHypothesis :
    Form.constructorHypothesis grammar (selectionPermMotive (V := []))
        Node.selectThere (Fin.mk 1 (by simp [fields])) =
      perm
        (selectionSourceAt
          (.var (.tail item (.head (V := []) Kind.selection))))
        (cons
          (selectionSelectedAt
            (.var (.tail item (.head (V := []) Kind.selection))))
          (selectionResidualAt
            (.var (.tail item (.head (V := []) Kind.selection))))) := by
  unfold Form.constructorHypothesis Form.instantiateUnder
  dsimp only [fields]
  change Form.openBinder
    (.var (.tail item (.head (V := []) Kind.selection)))
    (Form.rename
      (Ren.lift .selection
        (fun _ entry => Var.under [item, Kind.selection] entry))
      (selectionPermMotive (V := []) .selection)) = _
  rw [rename_selectionPermMotive, open_selectionPerm]

private theorem selectionIdentityCase (constructor : grammar.Constructor)
    (notSelection : grammar.resultSort constructor = Kind.selection -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (selectionPermMotive (V := [])) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notSelection rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             selectionPermMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | empty | keep | swap | trans | partEmpty | partLeft |
      partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        selectionPermMotive]
      exact JointDerives.eqRefl _
  | selectHere | selectThere =>
      exact False.elim (notSelection rfl)

private theorem selectionHereCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (selectionPermMotive (V := []))
        Node.selectHere) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder [item, ctx]
      (Form.constructorTerm (V := []) grammar Node.selectHere)
      (selectionPermMotive (V := []) .selection))
  rw [selectionHereInstantiated]
  let selected : Expr [item, ctx] item :=
    .var (.head (V := [ctx]) item)
  let residual : Expr [item, ctx] ctx :=
    .var (.tail item (.head (V := []) ctx))
  exact selectionHerePermAt selected residual

private theorem selectionThereCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (selectionPermMotive (V := []))
        Node.selectThere) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder [item, Kind.selection]
      (Form.constructorTerm (V := []) grammar Node.selectThere)
      (selectionPermMotive (V := []) .selection))
  rw [selectionThereInstantiated]
  let head : Expr [item, Kind.selection] item :=
    .var (.head (V := [Kind.selection]) item)
  let rest : Expr [item, Kind.selection] Kind.selection :=
    .var (.tail item (.head (V := []) Kind.selection))
  let H : List (Form sig [item, Kind.selection]) :=
    Form.constructorHypothesis grammar (selectionPermMotive (V := []))
        Node.selectThere (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (selectionPermMotive (V := []))
        Node.selectThere (Fin.mk 0 (by simp [fields])) :: []
  have restRaw : JointDerives evidenceFamily .free H
      (Form.constructorHypothesis grammar (selectionPermMotive (V := []))
        Node.selectThere (Fin.mk 1 (by simp [fields]))) :=
    JointDerives.hyp (List.Mem.head _)
  rw [selectionThereHypothesis] at restRaw
  exact selectionTherePermAt head rest restRaw

private theorem selectionPermAll :
    JointDerives evidenceFamily .free []
      (.all Kind.selection (selectionPermMotive (V := []) Kind.selection)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free)
    (H := []) (selectionPermMotive (V := []))
  intro constructor
  cases constructor with
  | selectHere => exact selectionHereCase
  | selectThere => exact selectionThereCase
  | original symbol =>
      exact selectionIdentityCase (Node.original symbol) (by
        intro equal
        cases equal)
  | leaf | branch | empty | keep | swap | trans | partEmpty | partLeft |
      partRight =>
      exact selectionIdentityCase _ (by intro equal; cases equal)

private theorem selectionPermAt {V : List Kind}
    {H : List (Form sig V)} (witness : Expr V .selection) :
    JointDerives evidenceFamily .free H
      (perm (selectionSourceAt witness)
        (cons (selectionSelectedAt witness) (selectionResidualAt witness))) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have renamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) rho selectionPermAll
  simp only [Form.renameList, Form.rename, rename_selectionPermMotive] at renamed
  have weakened : JointDerives evidenceFamily .free H
      (.all Kind.selection (selectionPermMotive (V := V) Kind.selection)) := by
    induction H with
    | nil => exact renamed
    | cons formula rest induction => exact induction.weaken
  have opened := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H)
    (body := selectionPermMotive (V := V) Kind.selection) witness weakened
  rw [open_selectionPerm] at opened
  exact opened

theorem selectionPermFree {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source residual : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H
      (select selected source residual)) :
    JointDerives evidenceFamily .free H
      (perm source (cons selected residual)) := by
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := Kind.selection)
    (body := selectBody selected source residual)
    (goal := perm source (cons selected residual)) proof
  rw [rename_perm, rename_cons]
  let witness : Expr (Kind.selection :: V) Kind.selection :=
    .var (.head (V := V) Kind.selection)
  let selected' := Term.rename (Ren.weaken .selection) selected
  let source' := Term.rename (Ren.weaken .selection) source
  let residual' := Term.rename (Ren.weaken .selection) residual
  let body := selectBody selected source residual
  let H' := Form.renameList (Ren.weaken .selection) H
  have bodyProof : JointDerives evidenceFamily .free (body :: H') body :=
    JointDerives.hyp (List.Mem.head _)
  have selectedEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (selectionSelectedAt witness) selected') :=
    JointDerives.conjElimLeft bodyProof
  have sourceEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (selectionSourceAt witness) source') :=
    JointDerives.conjElimLeft (JointDerives.conjElimRight bodyProof)
  have residualEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (selectionResidualAt witness) residual') :=
    JointDerives.conjElimRight (JointDerives.conjElimRight bodyProof)
  have headEq := eqConsHead (mode := .free) (H := body :: H')
    (selectionResidualAt witness) selectedEq
  have tailEq := eqCons (mode := .free) (H := body :: H')
    selected' residualEq
  have atTarget := perm_replace_right (family := evidenceFamily)
    (JointDerives.eqTrans headEq tailEq)
    (selectionPermAt (H := body :: H') witness)
  exact perm_replace_left (family := evidenceFamily) sourceEq atTarget

private def lengthNoParameters {V : List Kind} :
    (parameter : Fin 0) -> Term sig V ([] : List Kind)[parameter] :=
  fun parameter => nomatch parameter

private def lengthConsFields {V : List Kind}
    (head : Expr V item) (tail : Expr V ctx) :
    (field : Fin (grammar.grammar.fields contextConsNode).length) ->
      Term sig V (grammar.grammar.fields contextConsNode)[field] :=
  fun | Fin.mk 0 _ => head | Fin.mk 1 _ => tail

private theorem lengthPlan_call {V : List Kind} (context : Expr V ctx) :
    lengthPlan.callTerm context (fun parameter => nomatch parameter) =
      lengthCall context := by
  unfold lengthPlan lengthCall ArgumentPlan.callTerm ArgumentPlan.callArgument
  simp
  congr 1
  funext index
  cases index using Fin.cases with
  | zero => rfl
  | succ older => nomatch older

theorem jointLengthNil {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} :
    JointDerives evidenceFamily mode H
      (.eq (lengthCall (nil (V := V))) (labelZeroTerm (V := V))) := by
  let fields : (field : Fin (grammar.grammar.fields contextNilNode).length) ->
      Term sig V (grammar.grammar.fields contextNilNode)[field] :=
    fun field => nomatch field
  let parameters := lengthNoParameters (V := V)
  let sigma := lengthDefinition.instanceSub contextNilNode fields parameters
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (V := V) (H := H)
    (contextIndexToEvidence contextLengthIndex) contextNilNode
    fields parameters
  change JointDerives evidenceFamily mode H
    (lengthDefinition.equationInstance contextNilNode
      fields parameters) at raw
  rw [FunctionDefinition.equationInstance_eq] at raw
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (lengthDefinition.equationLeft contextNilNode))
      (Term.subst sigma
        (lengthDefinition.equation contextNilNode).right)) at raw
  have recursiveTerm : Term.subst sigma
      (lengthDefinition.recursiveArgumentTerm contextNilNode) =
      nil (V := V) := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm nil
    simp only [Term.subst]
    congr 1
    funext field
    exact Fin.elim0 field
  have leftTerm : Term.subst sigma
      (lengthDefinition.equationLeft contextNilNode) =
      lengthCall (nil (V := V)) := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change lengthPlan.callTerm
      (Term.subst sigma
        (lengthDefinition.recursiveArgumentTerm contextNilNode))
      (fun parameter => Term.subst sigma
        (lengthDefinition.parameterTerm contextNilNode parameter)) = _
    rw [recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (lengthDefinition.parameterTerm contextNilNode parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact lengthPlan_call _
  have rightTerm : Term.subst sigma
      (lengthDefinition.equation contextNilNode).right =
      labelZeroTerm (V := V) := by
    change Term.subst sigma (labelZeroTerm (V := [])) = _
    unfold labelZeroTerm
    rw [Term.subst]
    congr 1
    funext index
    exact Fin.elim0 index
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem jointLengthCons {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item) (tail : Expr V ctx) :
    JointDerives evidenceFamily mode H
      (.eq (lengthCall (cons head tail))
        (labelSuccTerm (lengthCall tail))) := by
  let fields := lengthConsFields (V := V) head tail
  let parameters := lengthNoParameters (V := V)
  let sigma := lengthDefinition.instanceSub contextConsNode fields parameters
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (V := V) (H := H)
    (contextIndexToEvidence contextLengthIndex) contextConsNode
    fields parameters
  change JointDerives evidenceFamily mode H
    (lengthDefinition.equationInstance contextConsNode
      fields parameters) at raw
  rw [FunctionDefinition.equationInstance_eq] at raw
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (lengthDefinition.equationLeft contextConsNode))
      (Term.subst sigma
        (lengthDefinition.equation contextConsNode).right)) at raw
  have recursiveTerm : Term.subst sigma
      (lengthDefinition.recursiveArgumentTerm contextConsNode) =
      cons head tail := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm cons
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields contextConsNode ++ [])
      (Sub.appendTerms (grammar.grammar.fields contextConsNode) []
        fields parameters)
      (grammar.grammar.fields contextConsNode)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields contextConsNode) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (lengthDefinition.equationLeft contextConsNode) =
      lengthCall (cons head tail) := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change lengthPlan.callTerm
      (Term.subst sigma
        (lengthDefinition.recursiveArgumentTerm contextConsNode))
      (fun parameter => Term.subst sigma
        (lengthDefinition.parameterTerm contextConsNode parameter)) = _
    rw [recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (lengthDefinition.parameterTerm contextConsNode parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact lengthPlan_call _
  have rightTerm : Term.subst sigma
      (lengthDefinition.equation contextConsNode).right =
      labelSuccTerm (lengthCall tail) := by
    change Term.subst sigma (lengthConsEquation.right) = _
    unfold lengthConsEquation lengthConsSelf labelSuccTerm lengthCall
    simp only [Term.subst]
    congr 1
    funext outer
    cases outer using Fin.cases with
    | zero =>
        change Term.subst sigma
          (lengthCall (.var (Var.inPrefix (V := []) [item, ctx]
            (Fin.mk 1 (by decide) : Fin
              (grammar.grammar.fields contextConsNode).length)))) =
          lengthCall tail
        unfold lengthCall
        rw [Term.subst]
        congr 1
        funext inner
        cases inner using Fin.cases with
        | zero =>
            change Sub.ofScope
              (grammar.grammar.fields contextConsNode ++ [])
              (Sub.appendTerms (grammar.grammar.fields contextConsNode) []
                fields parameters)
              ctx (Var.inPrefix (V := [])
                (grammar.grammar.fields contextConsNode)
                (Fin.mk 1 (by decide) : Fin
                  (grammar.grammar.fields contextConsNode).length)) = tail
            exact Sub.ofScope_appendTerms_inPrefix
              (grammar.grammar.fields contextConsNode) [] fields parameters
              (Fin.mk 1 (by decide) : Fin
                (grammar.grammar.fields contextConsNode).length)
        | succ impossible => nomatch impossible
    | succ impossible => nomatch impossible
  rw [leftTerm, rightTerm] at raw
  exact raw

private def memberBody {V : List Kind} (selected : Expr V item)
    (source : Expr V ctx) : Form sig (.selection :: V) :=
  let witness : Expr (.selection :: V) .selection :=
    .var (.head (V := V) Kind.selection)
  .conj
    (.eq (selectionSelectedAt witness)
      (Term.rename (Ren.weaken Kind.selection) selected))
    (.eq (selectionSourceAt witness)
      (Term.rename (Ren.weaken Kind.selection) source))

/-- Membership is the existence of an occurrence witness, independent of the
chosen residual context. -/
def member {V : List Kind} (selected : Expr V item)
    (source : Expr V ctx) : Form sig V :=
  .ex Kind.selection (memberBody selected source)

private def selectionExistsBody {V : List Kind} (selected : Expr V item)
    (source : Expr V ctx) : Form sig (ctx :: V) :=
  select
    (Term.rename (Ren.weaken ctx) selected)
    (Term.rename (Ren.weaken ctx) source)
    (.var (.head (V := V) ctx))

/-- `exists R. Select(a,X,R)` as an explicit R formula. -/
def selectionExists {V : List Kind} (selected : Expr V item)
    (source : Expr V ctx) : Form sig V :=
  .ex ctx (selectionExistsBody selected source)

private theorem open_memberBody_head {V : List Kind}
    (witness : Expr V .selection) (selected : Expr V item)
    (source : Expr V ctx) :
    Form.openBinder witness (memberBody selected source) =
      .conj (.eq (selectionSelectedAt witness) selected)
        (.eq (selectionSourceAt witness) source) := by
  unfold Form.openBinder memberBody
  simp only [Form.subst, subst_head_rename_weaken,
    open_selectionSelected, open_selectionSource]

private theorem rename_memberBody {V W : List Kind} (rho : Ren V W)
    (selected : Expr V item) (source : Expr V ctx) :
    Form.rename (Ren.lift Kind.selection rho) (memberBody selected source) =
      memberBody (Term.rename rho selected) (Term.rename rho source) := by
  unfold memberBody
  simp only [Form.rename, rename_selectionSelected, rename_selectionSource,
    rename_lift_weaken, rename_lift_head]

theorem rename_member {V W : List Kind} (rho : Ren V W)
    (selected : Expr V item) (source : Expr V ctx) :
    Form.rename rho (member selected source) =
      member (Term.rename rho selected) (Term.rename rho source) := by
  unfold member
  simp only [Form.rename, rename_memberBody]

private theorem open_selectionExists {V : List Kind}
    (selected : Expr V item) (source residual : Expr V ctx) :
    Form.openBinder residual (selectionExistsBody selected source) =
      select selected source residual := by
  unfold Form.openBinder selectionExistsBody
  unfold select
  simp only [Form.subst, selectBody]
  have sourceLift : Term.subst
      (Sub.lift Kind.selection (Sub.head ctx residual))
      (selectionSourceAt (.var (.head (V := ctx :: V) Kind.selection))) =
      selectionSourceAt (.var (.head (V := V) Kind.selection)) := by
    unfold selectionSourceAt
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
  have selectedLift : Term.subst
      (Sub.lift Kind.selection (Sub.head ctx residual))
      (selectionSelectedAt (.var (.head (V := ctx :: V) Kind.selection))) =
      selectionSelectedAt (.var (.head (V := V) Kind.selection)) := by
    unfold selectionSelectedAt
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
  have residualLift : Term.subst
      (Sub.lift Kind.selection (Sub.head ctx residual))
      (selectionResidualAt (.var (.head (V := ctx :: V) Kind.selection))) =
      selectionResidualAt (.var (.head (V := V) Kind.selection)) := by
    unfold selectionResidualAt
    rw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => rfl
  have weakSelection {sort : Kind} (term : Expr V sort) :
      Term.subst (Sub.lift Kind.selection (Sub.head ctx residual))
        (Term.rename (Ren.weaken Kind.selection)
          (Term.rename (Ren.weaken ctx) term)) =
        Term.rename (Ren.weaken Kind.selection) term := by
    rw [Term.subst_lift_weaken]
    congr 1
    exact Term.open_weaken ctx residual term
  simp only [sourceLift, selectedLift, residualLift,
    weakSelection, Term.rename, Term.subst, Sub.lift, Sub.head,
    Ren.weaken, Var.weaken]

private theorem rename_selectionExistsBody {V W : List Kind}
    (rho : Ren V W) (selected : Expr V item)
    (source : Expr V ctx) :
    Form.rename (Ren.lift ctx rho) (selectionExistsBody selected source) =
      selectionExistsBody (Term.rename rho selected)
        (Term.rename rho source) := by
  unfold selectionExistsBody
  rw [rename_select]
  simp only [rename_lift_weaken, Term.rename, Ren.lift]

private theorem rename_selectionExists {V W : List Kind}
    (rho : Ren V W) (selected : Expr V item)
    (source : Expr V ctx) :
    Form.rename rho (selectionExists selected source) =
      selectionExists (Term.rename rho selected)
        (Term.rename rho source) := by
  unfold selectionExists
  simp only [Form.rename, rename_selectionExistsBody]

theorem memberOfSelect {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source residual : Expr V ctx)
    (proof : JointDerives evidenceFamily mode H
      (select selected source residual)) :
    JointDerives evidenceFamily mode H (member selected source) := by
  unfold select at proof
  unfold member
  apply JointDerives.exElim (family := evidenceFamily) (mode := mode)
    (H := H) (sort := Kind.selection)
    (body := selectBody selected source residual)
    (goal := member selected source) proof
  rw [rename_member]
  let witness : Expr (Kind.selection :: V) Kind.selection :=
    .var (.head (V := V) Kind.selection)
  let selected' := Term.rename (Ren.weaken Kind.selection) selected
  let source' := Term.rename (Ren.weaken Kind.selection) source
  let body := selectBody selected source residual
  let H' := Form.renameList (Ren.weaken Kind.selection) H
  have bodyProof : JointDerives evidenceFamily mode (body :: H') body :=
    JointDerives.hyp (List.Mem.head _)
  have selectedEq : JointDerives evidenceFamily mode (body :: H')
      (.eq (selectionSelectedAt witness) selected') :=
    JointDerives.conjElimLeft bodyProof
  have sourceEq : JointDerives evidenceFamily mode (body :: H')
      (.eq (selectionSourceAt witness) source') :=
    JointDerives.conjElimLeft (JointDerives.conjElimRight bodyProof)
  unfold member
  apply JointDerives.exIntro (family := evidenceFamily) (mode := mode)
    (H := body :: H') (sort := Kind.selection)
    (body := memberBody selected' source') (term := witness)
  rw [open_memberBody_head]
  exact JointDerives.conjIntro selectedEq sourceEq

theorem selectOfMember {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source : Expr V ctx)
    (proof : JointDerives evidenceFamily mode H
      (member selected source)) :
    JointDerives evidenceFamily mode H (selectionExists selected source) := by
  unfold member at proof
  unfold selectionExists
  apply JointDerives.exElim (family := evidenceFamily) (mode := mode)
    (H := H) (sort := Kind.selection)
    (body := memberBody selected source)
    (goal := selectionExists selected source) proof
  rw [rename_selectionExists]
  unfold selectionExists
  let witness : Expr (Kind.selection :: V) Kind.selection :=
    .var (.head (V := V) Kind.selection)
  let selected' := Term.rename (Ren.weaken Kind.selection) selected
  let source' := Term.rename (Ren.weaken Kind.selection) source
  let body := memberBody selected source
  let H' := Form.renameList (Ren.weaken Kind.selection) H
  have bodyProof : JointDerives evidenceFamily mode (body :: H') body :=
    JointDerives.hyp (List.Mem.head _)
  have selectedEq : JointDerives evidenceFamily mode (body :: H')
      (.eq (selectionSelectedAt witness) selected') :=
    JointDerives.conjElimLeft bodyProof
  have sourceEq : JointDerives evidenceFamily mode (body :: H')
      (.eq (selectionSourceAt witness) source') :=
    JointDerives.conjElimRight bodyProof
  let residual := selectionResidualAt witness
  apply JointDerives.exIntro (family := evidenceFamily) (mode := mode)
    (H := body :: H') (sort := ctx)
    (body := selectionExistsBody selected' source') (term := residual)
  rw [open_selectionExists]
  unfold select
  apply JointDerives.exIntro (family := evidenceFamily) (mode := mode)
    (H := body :: H') (sort := Kind.selection)
    (body := selectBody selected' source' residual) (term := witness)
  rw [open_selectBody_head]
  exact JointDerives.conjIntro selectedEq
    (JointDerives.conjIntro sourceEq (JointDerives.eqRefl residual))

theorem selectIffMemberFree {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source : Expr V ctx) :
    And
      (JointDerives evidenceFamily .free H
        (.imp (selectionExists selected source) (member selected source)))
      (JointDerives evidenceFamily .free H
        (.imp (member selected source) (selectionExists selected source))) := by
  constructor
  case left =>
    apply JointDerives.impIntro
    apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
      (H := selectionExists selected source :: H) (sort := ctx)
      (body := selectionExistsBody selected source)
      (goal := member selected source) (JointDerives.hyp (List.Mem.head _))
    rw [rename_member]
    refine memberOfSelect
      (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) source)
      (.var (.head (V := V) ctx)) ?_
    exact JointDerives.hyp (List.Mem.head _)
  case right =>
    apply JointDerives.impIntro
    exact selectOfMember selected source (JointDerives.hyp (List.Mem.head _))

private def selectionLengthMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .selection =>
      let witness : Expr (Kind.selection :: V) .selection :=
        .var (.head (V := V) Kind.selection)
      .eq (lengthCall (selectionSourceAt witness))
        (labelSuccTerm (lengthCall (selectionResidualAt witness)))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem rename_lengthCall {V W : List Kind} (rho : Ren V W)
    (context : Expr V ctx) :
    Term.rename rho (lengthCall context) =
      lengthCall (Term.rename rho context) := by
  unfold lengthCall
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_labelSucc {V W : List Kind} (rho : Ren V W)
    (value : Expr V (Kind.data .label)) :
    Term.rename rho (labelSuccTerm value) =
      labelSuccTerm (Term.rename rho value) := by
  unfold labelSuccTerm
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_selectionLengthMotive {V W : List Kind}
    (rho : Ren V W) :
    Form.rename (Ren.lift .selection rho)
      (selectionLengthMotive (V := V) .selection) =
      selectionLengthMotive (V := W) .selection := by
  unfold selectionLengthMotive
  simp only [Form.rename, rename_lengthCall, rename_labelSucc,
    rename_selectionSource, rename_selectionResidual, Term.rename, Ren.lift]

private theorem open_selectionLength {V : List Kind}
    (witness : Expr V .selection) :
    Form.openBinder witness (selectionLengthMotive (V := V) .selection) =
      .eq (lengthCall (selectionSourceAt witness))
        (labelSuccTerm (lengthCall (selectionResidualAt witness))) := by
  unfold selectionLengthMotive Form.openBinder
  simp only [Form.subst]
  have sourcePart : Term.subst (Sub.head Kind.selection witness)
      (lengthCall
        (selectionSourceAt (.var (.head (V := V) Kind.selection)))) =
      lengthCall (selectionSourceAt witness) := by
    unfold lengthCall
    simp only [Term.subst]
    congr 1
    funext index
    cases index using Fin.cases with
    | zero => exact open_selectionSource witness
    | succ impossible => nomatch impossible
  have residualPart : Term.subst (Sub.head Kind.selection witness)
      (labelSuccTerm
        (lengthCall
          (selectionResidualAt (.var (.head (V := V) Kind.selection))))) =
      labelSuccTerm (lengthCall (selectionResidualAt witness)) := by
    unfold labelSuccTerm lengthCall
    simp only [Term.subst]
    congr 1
    funext outer
    cases outer using Fin.cases with
    | zero =>
        change Term.subst (Sub.head Kind.selection witness)
          (lengthCall
            (selectionResidualAt (.var (.head (V := V) Kind.selection)))) =
          lengthCall (selectionResidualAt witness)
        unfold lengthCall
        simp only [Term.subst]
        congr 1
        funext inner
        cases inner using Fin.cases with
        | zero => exact open_selectionResidual witness
        | succ impossible => nomatch impossible
    | succ impossible => nomatch impossible
  rw [sourcePart, residualPart]

private theorem selectionLengthHereInstantiated :
    Form.instantiateUnder [item, ctx]
      (Form.constructorTerm (V := []) grammar Node.selectHere)
      (selectionLengthMotive (V := []) .selection) =
    .eq
      (lengthCall
        (selectionSourceAt
          (selectHereTerm
            (.var (.head (V := [ctx]) item))
            (.var (.tail item (.head (V := []) ctx))))))
      (labelSuccTerm
        (lengthCall
          (selectionResidualAt
            (selectHereTerm
              (.var (.head (V := [ctx]) item))
              (.var (.tail item (.head (V := []) ctx))))))) := by
  unfold Form.instantiateUnder
  rw [rename_selectionLengthMotive, open_selectionLength,
    selectionHereConstructorTerm]

private theorem selectionLengthThereInstantiated :
    Form.instantiateUnder [item, Kind.selection]
      (Form.constructorTerm (V := []) grammar Node.selectThere)
      (selectionLengthMotive (V := []) .selection) =
    .eq
      (lengthCall
        (selectionSourceAt
          (selectThereTerm
            (.var (.head (V := [Kind.selection]) item))
            (.var (.tail item (.head (V := []) Kind.selection))))))
      (labelSuccTerm
        (lengthCall
          (selectionResidualAt
            (selectThereTerm
              (.var (.head (V := [Kind.selection]) item))
              (.var (.tail item (.head (V := []) Kind.selection))))))) := by
  unfold Form.instantiateUnder
  rw [rename_selectionLengthMotive, open_selectionLength,
    selectionThereConstructorTerm]

private theorem selectionLengthHypothesis :
    Form.constructorHypothesis grammar (selectionLengthMotive (V := []))
        Node.selectThere (Fin.mk 1 (by simp [fields])) =
      .eq
        (lengthCall
          (selectionSourceAt
            (.var (.tail item (.head (V := []) Kind.selection)))))
        (labelSuccTerm
          (lengthCall
            (selectionResidualAt
              (.var (.tail item (.head (V := []) Kind.selection)))))) := by
  unfold Form.constructorHypothesis Form.instantiateUnder
  dsimp only [fields]
  change Form.openBinder
    (.var (.tail item (.head (V := []) Kind.selection)))
    (Form.rename
      (Ren.lift .selection
        (fun _ entry => Var.under [item, Kind.selection] entry))
      (selectionLengthMotive (V := []) .selection)) = _
  rw [rename_selectionLengthMotive, open_selectionLength]

private theorem selectionLengthIdentityCase (constructor : grammar.Constructor)
    (notSelection : grammar.resultSort constructor = Kind.selection -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (selectionLengthMotive (V := [])) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notSelection rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             selectionLengthMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | empty | keep | swap | trans | partEmpty | partLeft |
      partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        selectionLengthMotive]
      exact JointDerives.eqRefl _
  | selectHere | selectThere =>
      exact False.elim (notSelection rfl)

private theorem selectionLengthHereCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (selectionLengthMotive (V := []))
        Node.selectHere) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder [item, ctx]
      (Form.constructorTerm (V := []) grammar Node.selectHere)
      (selectionLengthMotive (V := []) .selection))
  rw [selectionLengthHereInstantiated]
  let selected : Expr [item, ctx] item :=
    .var (.head (V := [ctx]) item)
  let residual : Expr [item, ctx] ctx :=
    .var (.tail item (.head (V := []) ctx))
  let witness := selectHereTerm selected residual
  let H : List (Form sig [item, ctx]) :=
    Form.constructorHypothesis grammar (selectionLengthMotive (V := []))
        Node.selectHere (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (selectionLengthMotive (V := []))
        Node.selectHere (Fin.mk 0 (by simp [fields])) :: []
  have sourceEq := selectionHereSource_equation (mode := .free) (H := H)
    selected residual
  have residualEq := selectionHereResidual_equation (mode := .free) (H := H)
    selected residual
  have leftStep := eqLength (H := H) sourceEq
  have middleStep := jointLengthCons (mode := .free) (H := H)
    selected residual
  have rightStep := eqLabelSucc (H := H)
    (JointDerives.eqSymm (eqLength (H := H) residualEq))
  exact JointDerives.eqTrans (JointDerives.eqTrans leftStep middleStep)
    rightStep

private theorem selectionLengthThereCase :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar (selectionLengthMotive (V := []))
        Node.selectThere) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  repeat' apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder [item, Kind.selection]
      (Form.constructorTerm (V := []) grammar Node.selectThere)
      (selectionLengthMotive (V := []) .selection))
  rw [selectionLengthThereInstantiated]
  let head : Expr [item, Kind.selection] item :=
    .var (.head (V := [Kind.selection]) item)
  let rest : Expr [item, Kind.selection] Kind.selection :=
    .var (.tail item (.head (V := []) Kind.selection))
  let H : List (Form sig [item, Kind.selection]) :=
    Form.constructorHypothesis grammar (selectionLengthMotive (V := []))
        Node.selectThere (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar (selectionLengthMotive (V := []))
        Node.selectThere (Fin.mk 0 (by simp [fields])) :: []
  have restRaw : JointDerives evidenceFamily .free H
      (Form.constructorHypothesis grammar (selectionLengthMotive (V := []))
        Node.selectThere (Fin.mk 1 (by simp [fields]))) :=
    JointDerives.hyp (List.Mem.head _)
  rw [selectionLengthHypothesis] at restRaw
  let witness := selectThereTerm head rest
  have sourceEq := selectionThereSource_equation (mode := .free) (H := H)
    head rest
  have residualEq := selectionThereResidual_equation (mode := .free) (H := H)
    head rest
  have leftStep := JointDerives.eqTrans (eqLength sourceEq)
    (jointLengthCons head (selectionSourceAt rest))
  have leftResult := JointDerives.eqTrans leftStep
    (eqLabelSucc restRaw)
  have rightStep := eqLabelSucc (JointDerives.eqTrans (eqLength residualEq)
    (jointLengthCons head (selectionResidualAt rest)))
  exact JointDerives.eqTrans leftResult (JointDerives.eqSymm rightStep)

private theorem selectionLengthAll :
    JointDerives evidenceFamily .free []
      (.all Kind.selection (selectionLengthMotive (V := []) Kind.selection)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free)
    (H := []) (selectionLengthMotive (V := []))
  intro constructor
  cases constructor with
  | selectHere => exact selectionLengthHereCase
  | selectThere => exact selectionLengthThereCase
  | original symbol =>
      exact selectionLengthIdentityCase (Node.original symbol) (by
        intro equal
        cases equal)
  | leaf | branch | empty | keep | swap | trans | partEmpty | partLeft |
      partRight =>
      exact selectionLengthIdentityCase _ (by intro equal; cases equal)

private theorem selectionLengthAt {V : List Kind}
    {H : List (Form sig V)} (witness : Expr V .selection) :
    JointDerives evidenceFamily .free H
      (.eq (lengthCall (selectionSourceAt witness))
        (labelSuccTerm (lengthCall (selectionResidualAt witness)))) := by
  let rho : Ren ([] : List Kind) V :=
    fun sort entry => False.elim (Var.empty sort entry)
  have renamed := JointDerives.rename (family := evidenceFamily)
    (mode := .free) rho selectionLengthAll
  simp only [Form.renameList, Form.rename, rename_selectionLengthMotive] at renamed
  have weakened : JointDerives evidenceFamily .free H
      (.all Kind.selection (selectionLengthMotive (V := V) Kind.selection)) := by
    induction H with
    | nil => exact renamed
    | cons formula rest induction => exact induction.weaken
  have opened := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H)
    (body := selectionLengthMotive (V := V) Kind.selection) witness weakened
  rw [open_selectionLength] at opened
  exact opened

theorem selectionLengthFree {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source residual : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H
      (select selected source residual)) :
    JointDerives evidenceFamily .free H
      (.eq (lengthCall source)
        (labelSuccTerm (lengthCall residual))) := by
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := Kind.selection)
    (body := selectBody selected source residual)
    (goal := .eq (lengthCall source) (labelSuccTerm (lengthCall residual))) proof
  simp only [Form.rename, rename_lengthCall, rename_labelSucc]
  let witness : Expr (Kind.selection :: V) Kind.selection :=
    .var (.head (V := V) Kind.selection)
  let body := selectBody selected source residual
  let H' := Form.renameList (Ren.weaken Kind.selection) H
  have bodyProof : JointDerives evidenceFamily .free (body :: H') body :=
    JointDerives.hyp (List.Mem.head _)
  have sourceEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (selectionSourceAt witness)
        (Term.rename (Ren.weaken Kind.selection) source)) :=
    JointDerives.conjElimLeft (JointDerives.conjElimRight bodyProof)
  have residualEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (selectionResidualAt witness)
        (Term.rename (Ren.weaken Kind.selection) residual)) :=
    JointDerives.conjElimRight (JointDerives.conjElimRight bodyProof)
  have atWitness := selectionLengthAt (H := body :: H') witness
  have leftStep := JointDerives.eqTrans
    (JointDerives.eqSymm (eqLength sourceEq)) atWitness
  have rightStep := eqLabelSucc (eqLength residualEq)
  exact JointDerives.eqTrans leftStep rightStep

def selectionConsTailBody {V : List Kind}
    (selected head : Expr V item) (tail residual : Expr V ctx) :
    Form sig (ctx :: V) :=
  .conj
    (select
      (Term.rename (Ren.weaken ctx) selected)
      (Term.rename (Ren.weaken ctx) tail)
      (.var (.head (V := V) ctx)))
    (.eq
      (Term.rename (Ren.weaken ctx) residual)
      (cons (Term.rename (Ren.weaken ctx) head)
        (.var (.head (V := V) ctx))))

def selectionConsTail {V : List Kind}
    (selected head : Expr V item) (tail residual : Expr V ctx) : Form sig V :=
  .ex ctx (selectionConsTailBody selected head tail residual)

private theorem subst_selectionSourceAt {V W : List Kind}
    (sigma : Sub sig V W) (selection : Expr V .selection) :
    Term.subst sigma (selectionSourceAt selection) =
      selectionSourceAt (Term.subst sigma selection) := by
  unfold selectionSourceAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_selectionSelectedAt {V W : List Kind}
    (sigma : Sub sig V W) (selection : Expr V .selection) :
    Term.subst sigma (selectionSelectedAt selection) =
      selectionSelectedAt (Term.subst sigma selection) := by
  unfold selectionSelectedAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_selectionResidualAt {V W : List Kind}
    (sigma : Sub sig V W) (selection : Expr V .selection) :
    Term.subst sigma (selectionResidualAt selection) =
      selectionResidualAt (Term.subst sigma selection) := by
  unfold selectionResidualAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

theorem subst_selectFree {V W : List Kind} (sigma : Sub sig V W)
    (selected : Expr V item) (source residual : Expr V ctx) :
    Form.subst sigma (select selected source residual) =
      select (Term.subst sigma selected) (Term.subst sigma source)
        (Term.subst sigma residual) := by
  unfold select selectBody
  simp only [Form.subst, Term.subst_lift_weaken,
    subst_selectionSelectedAt, subst_selectionSourceAt,
    subst_selectionResidualAt]
  rfl

private theorem subst_selectBodyFree {V W : List Kind} (sigma : Sub sig V W)
    (selected : Expr V item) (source residual : Expr V ctx) :
    Form.subst (Sub.lift Kind.selection sigma)
        (selectBody selected source residual) =
      selectBody (Term.subst sigma selected) (Term.subst sigma source)
        (Term.subst sigma residual) := by
  unfold selectBody
  simp only [Form.subst, Term.subst_lift_weaken,
    subst_selectionSelectedAt, subst_selectionSourceAt,
    subst_selectionResidualAt]
  rfl

private theorem subst_consFree {V W : List Kind} (sigma : Sub sig V W)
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

/-- The generated selection witness either selects the first entry or keeps
the first entry and selects in the tail. The second alternative includes a
new `Select` judgement for the tail. -/
private def selectionConsMotive {V : List Kind}
    (head : Expr V item) (tail : Expr V ctx) :
    forall sort : Kind, Form sig (sort :: V)
  | .selection =>
      let witness : Expr (Kind.selection :: V) .selection :=
        .var (.head (V := V) Kind.selection)
      let head' := Term.rename (Ren.weaken Kind.selection) head
      let tail' := Term.rename (Ren.weaken Kind.selection) tail
      .imp
        (.eq (selectionSourceAt witness) (cons head' tail'))
        (.disj
          (.conj (.eq (selectionSelectedAt witness) head')
            (.eq (selectionResidualAt witness) tail'))
          (selectionConsTail (selectionSelectedAt witness) head'
            tail' (selectionResidualAt witness)))
  | sort =>
      .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem subst_selectionConsTailBody {V W : List Kind}
    (sigma : Sub sig V W) (selected head : Expr V item)
    (tail residual : Expr V ctx) :
    Form.subst (Sub.lift ctx sigma)
        (selectionConsTailBody selected head tail residual) =
      selectionConsTailBody (Term.subst sigma selected)
        (Term.subst sigma head) (Term.subst sigma tail)
        (Term.subst sigma residual) := by
  unfold selectionConsTailBody
  simp only [Form.subst, subst_selectFree, subst_consFree,
    Term.subst_lift_weaken]
  rfl

private theorem rename_selectionConsTailBody {V W : List Kind} (rho : Ren V W)
    (selected head : Expr V item) (tail residual : Expr V ctx) :
    Form.rename (Ren.lift ctx rho)
        (selectionConsTailBody selected head tail residual) =
      selectionConsTailBody (Term.rename rho selected)
        (Term.rename rho head) (Term.rename rho tail)
        (Term.rename rho residual) := by
  unfold selectionConsTailBody
  simp only [Form.rename, rename_select, rename_cons,
    rename_lift_weaken]
  rfl

private theorem subst_selectionConsTail {V W : List Kind}
    (sigma : Sub sig V W) (selected head : Expr V item)
    (tail residual : Expr V ctx) :
    Form.subst sigma (selectionConsTail selected head tail residual) =
      selectionConsTail (Term.subst sigma selected)
        (Term.subst sigma head) (Term.subst sigma tail)
        (Term.subst sigma residual) := by
  unfold selectionConsTail
  change Form.ex ctx
      (Form.subst (Sub.lift ctx sigma)
        (selectionConsTailBody selected head tail residual)) =
    Form.ex ctx
      (selectionConsTailBody (Term.subst sigma selected)
        (Term.subst sigma head) (Term.subst sigma tail)
        (Term.subst sigma residual))
  rw [subst_selectionConsTailBody]

private theorem rename_selectionConsTail {V W : List Kind} (rho : Ren V W)
    (selected head : Expr V item) (tail residual : Expr V ctx) :
    Form.rename rho (selectionConsTail selected head tail residual) =
      selectionConsTail (Term.rename rho selected)
        (Term.rename rho head) (Term.rename rho tail)
        (Term.rename rho residual) := by
  unfold selectionConsTail
  change Form.ex ctx
      (Form.rename (Ren.lift ctx rho)
        (selectionConsTailBody selected head tail residual)) =
    Form.ex ctx
      (selectionConsTailBody (Term.rename rho selected)
        (Term.rename rho head) (Term.rename rho tail)
        (Term.rename rho residual))
  rw [rename_selectionConsTailBody]

private theorem open_selectionConsCase {V : List Kind}
    (witness : Expr V .selection) (head : Expr V item)
    (tail : Expr V ctx) :
    Form.openBinder witness (selectionConsMotive (V := V) head tail .selection) =
      .imp
        (.eq (selectionSourceAt witness) (cons head tail))
        (.disj
          (.conj (.eq (selectionSelectedAt witness) head)
            (.eq (selectionResidualAt witness) tail))
          (selectionConsTail (selectionSelectedAt witness) head tail
            (selectionResidualAt witness))) := by
  unfold selectionConsMotive Form.openBinder
  simp only [Form.subst, subst_head_rename_weaken,
    open_selectionSelected, open_selectionSource, open_selectionResidual,
    subst_selectionConsTail, subst_consFree]

private theorem rename_selectionConsMotive {V W : List Kind}
    (rho : Ren V W) (head : Expr V item) (tail : Expr V ctx) :
    Form.rename (Ren.lift Kind.selection rho)
        (selectionConsMotive (V := V) head tail .selection) =
      selectionConsMotive (V := W)
        (Term.rename rho head) (Term.rename rho tail) .selection := by
  unfold selectionConsMotive
  simp only [Form.rename, rename_selectionSelected,
    rename_selectionSource, rename_selectionResidual,
    rename_cons, rename_selectionConsTail, Term.rename,
    rename_lift_weaken]
  rfl

theorem open_selectionConsTailBody {V : List Kind}
    (selected head : Expr V item) (tail residual value : Expr V ctx) :
    Form.openBinder value (selectionConsTailBody selected head tail residual) =
      .conj
        (select selected tail value)
        (.eq residual (cons head value)) := by
  unfold selectionConsTailBody Form.openBinder
  simp only [Form.subst, subst_selectFree, subst_head_rename_weaken,
    subst_consFree]
  rfl

private theorem selectionHereConstructorAt {V : List Kind} :
    Form.constructorTerm (V := V) grammar Node.selectHere =
      selectHereTerm
        (.var (Var.inPrefix (V := V) [item, ctx]
          (Fin.mk 0 (by decide))))
        (.var (Var.inPrefix (V := V) [item, ctx]
          (Fin.mk 1 (by decide)))) := by
  dsimp only [Form.constructorTerm, selectHereTerm]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem selectionThereConstructorAt {V : List Kind} :
    Form.constructorTerm (V := V) grammar Node.selectThere =
      selectThereTerm
        (.var (Var.inPrefix (V := V) [item, Kind.selection]
          (Fin.mk 0 (by decide))))
        (.var (Var.inPrefix (V := V) [item, Kind.selection]
          (Fin.mk 1 (by decide)))) := by
  dsimp only [Form.constructorTerm, selectThereTerm]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem selectOfWitness {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (witness : Expr V .selection) :
    JointDerives evidenceFamily mode H
      (select (selectionSelectedAt witness) (selectionSourceAt witness)
        (selectionResidualAt witness)) := by
  unfold select
  apply JointDerives.exIntro (family := evidenceFamily) (mode := mode)
    (H := H) (sort := Kind.selection)
    (body := selectBody (selectionSelectedAt witness)
      (selectionSourceAt witness) (selectionResidualAt witness))
    (term := witness)
  rw [open_selectBody_head]
  exact JointDerives.conjIntro (JointDerives.eqRefl _)
    (JointDerives.conjIntro (JointDerives.eqRefl _)
      (JointDerives.eqRefl _))

theorem open_select_source {V : List Kind}
    (selected : Expr V item) (value residual : Expr V ctx) :
    Form.openBinder value
        (select (Term.rename (Ren.weaken ctx) selected)
          (.var (.head (V := V) ctx))
          (Term.rename (Ren.weaken ctx) residual)) =
      select selected value residual := by
  unfold select Form.openBinder
  simp only [Form.subst, subst_selectBodyFree,
    subst_head_rename_weaken]
  rfl

theorem open_select_selected {V : List Kind}
    (value : Expr V item) (source residual : Expr V ctx) :
    Form.openBinder value
        (select (.var (.head (V := V) item))
          (Term.rename (Ren.weaken item) source)
          (Term.rename (Ren.weaken item) residual)) =
      select value source residual := by
  unfold select Form.openBinder
  simp only [Form.subst, subst_selectBodyFree,
    subst_head_rename_weaken]
  rfl

theorem open_select_residual {V : List Kind}
    (selected : Expr V item) (source value : Expr V ctx) :
    Form.openBinder value
        (select (Term.rename (Ren.weaken ctx) selected)
          (Term.rename (Ren.weaken ctx) source)
          (.var (.head (V := V) ctx))) =
      select selected source value := by
  unfold select Form.openBinder
  simp only [Form.subst, subst_selectBodyFree,
    subst_head_rename_weaken]
  rfl

theorem select_replace_source {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {selected : Expr V item}
    {source target residual : Expr V ctx}
    (equal : JointDerives evidenceFamily mode H (.eq source target))
    (proof : JointDerives evidenceFamily mode H
      (select selected source residual)) :
    JointDerives evidenceFamily mode H (select selected target residual) := by
  let slot : Form sig (ctx :: V) :=
    select (Term.rename (Ren.weaken ctx) selected)
      (.var (.head (V := V) ctx))
      (Term.rename (Ren.weaken ctx) residual)
  have atSource : JointDerives evidenceFamily mode H
      (Form.openBinder (V := V) (sort := ctx) source slot) := by
    change JointDerives evidenceFamily mode H
      (Form.openBinder source
        (select (Term.rename (Ren.weaken ctx) selected)
          (.var (.head (V := V) ctx))
          (Term.rename (Ren.weaken ctx) residual)))
    rw [open_select_source]
    exact proof
  have replaced := JointDerives.eqReplace equal slot atSource
  change JointDerives evidenceFamily mode H
    (Form.openBinder (V := V) (sort := ctx) target slot) at replaced
  rwa [open_select_source] at replaced

theorem select_replace_selected {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {source residual : Expr V ctx}
    {selected target : Expr V item}
    (equal : JointDerives evidenceFamily mode H (.eq selected target))
    (proof : JointDerives evidenceFamily mode H
      (select selected source residual)) :
    JointDerives evidenceFamily mode H (select target source residual) := by
  let slot : Form sig (item :: V) :=
    select (.var (.head (V := V) item))
      (Term.rename (Ren.weaken item) source)
      (Term.rename (Ren.weaken item) residual)
  have atSelected : JointDerives evidenceFamily mode H
      (Form.openBinder (V := V) (sort := item) selected slot) := by
    change JointDerives evidenceFamily mode H
      (Form.openBinder selected
        (select (.var (.head (V := V) item))
          (Term.rename (Ren.weaken item) source)
          (Term.rename (Ren.weaken item) residual)))
    rw [open_select_selected]
    exact proof
  have replaced := JointDerives.eqReplace equal slot atSelected
  change JointDerives evidenceFamily mode H
    (Form.openBinder (V := V) (sort := item) target slot) at replaced
  rwa [open_select_selected] at replaced

private theorem selectionConsHereCaseAt {V : List Kind}
    (head : Expr V item) (tail : Expr V ctx) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (selectionConsMotive (V := V) head tail) Node.selectHere) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder [item, ctx]
      (Form.constructorTerm (V := V) grammar Node.selectHere)
      (selectionConsMotive (V := V) head tail .selection))
  unfold Form.instantiateUnder
  rw [selectionHereConstructorAt,
    rename_selectionConsMotive (V := V) (W := [item, ctx] ++ V)
      (fun _ entry => Var.under [item, ctx] entry) head tail]
  rw [open_selectionConsCase]
  apply JointDerives.impIntro
  let selected : Expr ([item, ctx] ++ V) item :=
    .var (Var.inPrefix (V := V) [item, ctx] (Fin.mk 0 (by decide)))
  let residual : Expr ([item, ctx] ++ V) ctx :=
    .var (Var.inPrefix (V := V) [item, ctx] (Fin.mk 1 (by decide)))
  let headHere : Expr ([item, ctx] ++ V) item :=
    Term.rename (fun _ entry => Var.under [item, ctx] entry) head
  let tailHere : Expr ([item, ctx] ++ V) ctx :=
    Term.rename (fun _ entry => Var.under [item, ctx] entry) tail
  let equation : Form sig ([item, ctx] ++ V) :=
    .eq (selectionSourceAt (selectHereTerm selected residual))
      (cons headHere tailHere)
  let Hcase : List (Form sig ([item, ctx] ++ V)) :=
    equation ::
      Form.constructorHypothesis grammar
          (selectionConsMotive (V := V) head tail) Node.selectHere
          (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar
          (selectionConsMotive (V := V) head tail) Node.selectHere
          (Fin.mk 0 (by simp [fields])) :: []
  have sourceEq : JointDerives evidenceFamily .free Hcase equation :=
    JointDerives.hyp (List.Mem.head _)
  have sourceStep := selectionHereSource_equation (mode := .free)
    (H := Hcase) selected residual
  have consEq := JointDerives.eqTrans
    (JointDerives.eqSymm sourceStep) sourceEq
  have projectedHead := contextConsHead_eq
    (mode := .free) (H := Hcase) consEq
  have projectedTail := contextConsTail_eq
    (mode := .free) (H := Hcase) consEq
  have selectedProjection := selectionHereSelected_equation
    (mode := .free) (H := Hcase) selected residual
  have residualProjection := selectionHereResidual_equation
    (mode := .free) (H := Hcase) selected residual
  apply JointDerives.disjIntroLeft
  exact JointDerives.conjIntro
    (JointDerives.eqTrans selectedProjection projectedHead)
    (JointDerives.eqTrans residualProjection projectedTail)

private theorem selectionConsThereCaseAt {V : List Kind}
    (head : Expr V item) (tail : Expr V ctx) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (selectionConsMotive (V := V) head tail) Node.selectThere) := by
  rw [Form.inductionCase_eq]
  simp [fields]
  repeat' apply JointDerives.allIntro
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  change JointDerives evidenceFamily .free _
    (Form.instantiateUnder [item, Kind.selection]
      (Form.constructorTerm (V := V) grammar Node.selectThere)
      (selectionConsMotive (V := V) head tail .selection))
  unfold Form.instantiateUnder
  rw [selectionThereConstructorAt,
    rename_selectionConsMotive (V := V) (W := [item, Kind.selection] ++ V)
      (fun _ entry => Var.under [item, Kind.selection] entry) head tail]
  rw [open_selectionConsCase]
  apply JointDerives.impIntro
  let head0 : Expr ([item, Kind.selection] ++ V) item :=
    .var (Var.inPrefix (V := V) [item, Kind.selection]
      (Fin.mk 0 (by decide)))
  let rest : Expr ([item, Kind.selection] ++ V) Kind.selection :=
    .var (Var.inPrefix (V := V) [item, Kind.selection]
      (Fin.mk 1 (by decide)))
  let headHere : Expr ([item, Kind.selection] ++ V) item :=
    Term.rename (fun _ entry => Var.under [item, Kind.selection] entry) head
  let tailHere : Expr ([item, Kind.selection] ++ V) ctx :=
    Term.rename (fun _ entry => Var.under [item, Kind.selection] entry) tail
  let witness := selectThereTerm head0 rest
  let equation : Form sig ([item, Kind.selection] ++ V) :=
    .eq (selectionSourceAt witness) (cons headHere tailHere)
  let Hcase : List (Form sig ([item, Kind.selection] ++ V)) :=
    equation ::
      Form.constructorHypothesis grammar
          (selectionConsMotive (V := V) head tail) Node.selectThere
          (Fin.mk 1 (by simp [fields])) ::
      Form.constructorHypothesis grammar
          (selectionConsMotive (V := V) head tail) Node.selectThere
          (Fin.mk 0 (by simp [fields])) :: []
  have sourceEq : JointDerives evidenceFamily .free Hcase equation :=
    JointDerives.hyp (List.Mem.head _)
  have sourceStep := selectionThereSource_equation (mode := .free)
    (H := Hcase) head0 rest
  have consEq := JointDerives.eqTrans
    (JointDerives.eqSymm sourceStep) sourceEq
  have headEq := contextConsHead_eq
    (mode := .free) (H := Hcase) consEq
  have sourceRestEq := contextConsTail_eq
    (mode := .free) (H := Hcase) consEq
  let residualRest := selectionResidualAt rest
  apply JointDerives.disjIntroRight
  unfold selectionConsTail
  apply JointDerives.exIntro (family := evidenceFamily) (mode := .free)
    (H := Hcase) (sort := ctx)
    (body := selectionConsTailBody
      (selectionSelectedAt witness) headHere tailHere
      (selectionResidualAt witness))
    (term := residualRest)
  rw [open_selectionConsTailBody]
  have atTail := select_replace_source (mode := .free) (H := Hcase)
    sourceRestEq (selectOfWitness (mode := .free) (H := Hcase) rest)
  have selectedStep := selectionThereSelected_equation (mode := .free)
    (H := Hcase) head0 rest
  have atSelected := select_replace_selected (mode := .free) (H := Hcase)
    (JointDerives.eqSymm selectedStep) atTail
  have residualStep := selectionThereResidual_equation (mode := .free)
    (H := Hcase) head0 rest
  have residualLift := eqConsHead (mode := .free) (H := Hcase)
    residualRest headEq
  exact JointDerives.conjIntro atSelected
    (JointDerives.eqTrans residualStep residualLift)

private theorem selectionConsIdentityCaseAt {V : List Kind}
    (head : Expr V item) (tail : Expr V ctx)
    (constructor : grammar.Constructor)
    (notSelection : grammar.resultSort constructor = Kind.selection -> False) :
    JointDerives evidenceFamily .free []
      (Form.inductionCase grammar
        (selectionConsMotive (V := V) head tail) constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol <;> first
        | exact False.elim (notSelection rfl)
        | (rw [Form.inductionCase_eq]
           simp [fields]
           repeat' apply JointDerives.allIntro
           repeat' apply JointDerives.impIntro
           unfold Form.instantiateUnder Form.openBinder
           simp only [Form.subst, Form.rename, Term.subst, Term.rename,
             selectionConsMotive]
           exact JointDerives.eqRefl _)
  | leaf | branch | empty | keep | swap | trans | partEmpty | partLeft |
      partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename,
        selectionConsMotive]
      exact JointDerives.eqRefl _
  | selectHere | selectThere =>
      exact False.elim (notSelection rfl)

private theorem selectionConsAll {V : List Kind}
    (head : Expr V item) (tail : Expr V ctx) :
    JointDerives evidenceFamily .free []
      (.all Kind.selection (selectionConsMotive (V := V) head tail .selection)) := by
  apply JointDerives.induct (family := evidenceFamily) (mode := .free) (H := [])
    (selectionConsMotive (V := V) head tail)
  intro constructor
  cases constructor with
  | selectHere => exact selectionConsHereCaseAt head tail
  | selectThere => exact selectionConsThereCaseAt head tail
  | original symbol =>
      exact selectionConsIdentityCaseAt head tail
        (Node.original symbol) (by
          intro equal
          cases equal)
  | leaf | branch | empty | keep | swap | trans | partEmpty | partLeft |
      partRight =>
      exact selectionConsIdentityCaseAt head tail _ (by
        intro equal
        cases equal)

private theorem selectionConsAt {V : List Kind}
    {H : List (Form sig V)} (witness : Expr V .selection)
    (head : Expr V item) (tail : Expr V ctx) :
    JointDerives evidenceFamily .free H
      (.imp (.eq (selectionSourceAt witness) (cons head tail))
        (.disj
          (.conj (.eq (selectionSelectedAt witness) head)
            (.eq (selectionResidualAt witness) tail))
          (selectionConsTail (selectionSelectedAt witness) head tail
            (selectionResidualAt witness)))) := by
  have weakened : JointDerives evidenceFamily .free H
      (.all Kind.selection
        (selectionConsMotive (V := V) head tail .selection)) := by
    induction H with
    | nil => exact selectionConsAll head tail
    | cons formula rest induction => exact induction.weaken
  have opened := JointDerives.allElim (family := evidenceFamily)
    (mode := .free) (H := H)
    (body := selectionConsMotive (V := V) head tail .selection)
    witness weakened
  rw [open_selectionConsCase] at opened
  exact opened

/-- A selection from a nonempty context either selects its head or keeps
that head and selects from the tail. The tail residual remains an explicit
object-level existential witness. -/
theorem selectionConsFree {V : List Kind}
    {H : List (Form sig V)} (selected : Expr V item)
    (source residual : Expr V ctx) (head : Expr V item) (tail : Expr V ctx)
    (proof : JointDerives evidenceFamily .free H
      (select selected source residual))
    (sourceEq : JointDerives evidenceFamily .free H
      (.eq source (cons head tail))) :
    JointDerives evidenceFamily .free H
      (.disj
        (.conj (.eq selected head) (.eq residual tail))
        (selectionConsTail selected head tail residual)) := by
  unfold select at proof
  apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
    (H := H) (sort := Kind.selection)
    (body := selectBody selected source residual)
    (goal := .disj
      (.conj (.eq selected head) (.eq residual tail))
      (selectionConsTail selected head tail residual)) proof
  simp only [Form.rename,
    rename_selectionConsTail]
  let witness : Expr (Kind.selection :: V) Kind.selection :=
    .var (.head (V := V) Kind.selection)
  let selected' := Term.rename (Ren.weaken Kind.selection) selected
  let residual' := Term.rename (Ren.weaken Kind.selection) residual
  let head' := Term.rename (Ren.weaken Kind.selection) head
  let tail' := Term.rename (Ren.weaken Kind.selection) tail
  let body := selectBody selected source residual
  let H' := Form.renameList (Ren.weaken Kind.selection) H
  have bodyProof : JointDerives evidenceFamily .free (body :: H') body :=
    JointDerives.hyp (List.Mem.head _)
  have selectedEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (selectionSelectedAt witness) selected') :=
    JointDerives.conjElimLeft bodyProof
  have source'Eq : JointDerives evidenceFamily .free (body :: H')
      (.eq (selectionSourceAt witness)
        (Term.rename (Ren.weaken Kind.selection) source)) :=
    JointDerives.conjElimLeft (JointDerives.conjElimRight bodyProof)
  have residualEq : JointDerives evidenceFamily .free (body :: H')
      (.eq (selectionResidualAt witness) residual') :=
    JointDerives.conjElimRight (JointDerives.conjElimRight bodyProof)
  have renamedSource := JointDerives.rename (family := evidenceFamily)
    (mode := .free) (Ren.weaken Kind.selection) sourceEq
  simp only [Form.rename, rename_cons] at renamedSource
  have renamedSourceAtBody := JointDerives.weaken
    (extra := body) renamedSource
  have sourceAtCons := JointDerives.eqTrans source'Eq renamedSourceAtBody
  have classified := JointDerives.impElim
    (selectionConsAt (H := body :: H') witness head' tail') sourceAtCons
  apply JointDerives.disjElim (family := evidenceFamily) (mode := .free)
    (H := body :: H') classified
  next =>
    let leftFormula : Form sig (Kind.selection :: V) :=
      .conj
        (.eq (selectionSelectedAt witness) head')
        (.eq (selectionResidualAt witness) tail')
    let Hleft : List (Form sig (Kind.selection :: V)) :=
      leftFormula :: body :: H'
    have leftProof : JointDerives evidenceFamily .free Hleft leftFormula :=
      JointDerives.hyp (List.Mem.head _)
    have selectedHead := JointDerives.conjElimLeft leftProof
    have residualTail := JointDerives.conjElimRight leftProof
    have branchSelected := JointDerives.weaken (extra := leftFormula)
      selectedEq
    have branchResidual := JointDerives.weaken (extra := leftFormula)
      residualEq
    apply JointDerives.disjIntroLeft
    exact JointDerives.conjIntro
      (JointDerives.eqTrans (JointDerives.eqSymm branchSelected)
        selectedHead)
      (JointDerives.eqTrans (JointDerives.eqSymm branchResidual)
        residualTail)
  next =>
    let rightFormula : Form sig (Kind.selection :: V) :=
      selectionConsTail
        (selectionSelectedAt witness) head' tail'
        (selectionResidualAt witness)
    let Hright : List (Form sig (Kind.selection :: V)) :=
      rightFormula :: body :: H'
    apply JointDerives.disjIntroRight
    apply JointDerives.exElim (family := evidenceFamily) (mode := .free)
      (H := Hright) (sort := ctx)
      (body := selectionConsTailBody
        (selectionSelectedAt witness) head' tail'
        (selectionResidualAt witness))
      (goal := selectionConsTail selected' head' tail' residual')
      (JointDerives.hyp (H := Hright) (List.Mem.head _))
    rw [rename_selectionConsTail]
    let value : Expr (ctx :: Kind.selection :: V) ctx :=
      .var (.head (V := Kind.selection :: V) ctx)
    apply JointDerives.exIntro (family := evidenceFamily) (mode := .free)
      (H := _) (sort := ctx)
      (body := selectionConsTailBody
        (Term.rename (Ren.weaken ctx) selected')
        (Term.rename (Ren.weaken ctx) head')
        (Term.rename (Ren.weaken ctx) tail')
        (Term.rename (Ren.weaken ctx) residual'))
      (term := value)
    rw [open_selectionConsTailBody]
    let innerBody : Form sig (ctx :: Kind.selection :: V) :=
      selectionConsTailBody
        (selectionSelectedAt witness) head' tail'
        (selectionResidualAt witness)
    let Hinner : List (Form sig (ctx :: Kind.selection :: V)) :=
      innerBody :: Form.renameList (Ren.weaken ctx) Hright
    have innerRaw : JointDerives evidenceFamily .free Hinner innerBody :=
      JointDerives.hyp (List.Mem.head _)
    have innerSelect := JointDerives.conjElimLeft innerRaw
    have innerResidual := JointDerives.conjElimRight innerRaw
    have rightSelected := JointDerives.weaken (extra := rightFormula)
      selectedEq
    have rightResidual := JointDerives.weaken (extra := rightFormula)
      residualEq
    have shiftedSelected := JointDerives.weaken (extra := innerBody)
      (JointDerives.rename (family := evidenceFamily) (mode := .free)
        (Ren.weaken ctx) rightSelected)
    have shiftedResidual := JointDerives.weaken (extra := innerBody)
      (JointDerives.rename (family := evidenceFamily) (mode := .free)
        (Ren.weaken ctx) rightResidual)
    have selectedRenamed := select_replace_selected
      (mode := .free) (H := _) shiftedSelected innerSelect
    exact JointDerives.conjIntro selectedRenamed
      (JointDerives.eqTrans (JointDerives.eqSymm shiftedResidual)
        innerResidual)

end Logic.Reasoning.Specification.Propositional.PermutationTheory
