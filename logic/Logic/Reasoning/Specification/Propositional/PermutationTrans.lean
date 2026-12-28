import Logic.Reasoning.Specification.Propositional.PermutationSwap

/-! Transitive composition of checked permutation witnesses. The stored
middle context is kept in the comparison tree, so agreeing outer endpoints
cannot hide an incompatible intermediate context. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

variable {V : List Kind} {m : RMode} {H : List (Form sig V)}

def transClause (p : Pass) : Clause where
  pass := p
  node := { val := .trans, property := rfl }

def transClauses : List Clause :=
  [transClause .source, transClause .target, transClause .actual, transClause .expected]

def trans (middle : Expr V ctx) (left right : Expr V .witness) : Expr V .witness :=
  Term.apply (signature := sig) (.inl .trans)
    (fun | Fin.mk 0 _ => middle | Fin.mk 1 _ => left | Fin.mk 2 _ => right)

def transResult (middle : Expr V ctx) (left right : Expr V .witness) :
    (p : Pass) -> Expr V p.result
  | .source => call .source left
  | .target => call .target right
  | .actual => branch (call .target left) (call .source right)
      (call .actual left) (call .actual right)
  | .expected => branch middle middle (call .expected left) (call .expected right)

private theorem transEach {P : Fin 3 -> Prop} (zero : P 0) (one : P 1) (two : P 2) :
    forall i, P i
  | Fin.mk 0 _ => zero
  | Fin.mk 1 _ => one
  | Fin.mk 2 _ => two

private theorem transOne {P : Fin 1 -> Prop} (zero : P 0) : forall i, P i
  | Fin.mk 0 _ => zero

private theorem transFour {P : Fin 4 -> Prop}
    (zero : P 0) (one : P 1) (two : P 2) (three : P 3) : forall i, P i
  | Fin.mk 0 _ => zero
  | Fin.mk 1 _ => one
  | Fin.mk 2 _ => two
  | Fin.mk 3 _ => three

private theorem subst_branch {W : List Kind} (sigma : Sub sig V W)
    (s t : Expr V ctx) (a b : Expr V .joins) :
    Term.subst sigma (branch s t a b) =
      branch (Term.subst sigma s) (Term.subst sigma t)
        (Term.subst sigma a) (Term.subst sigma b) := by
  unfold branch
  rw [Term.subst]
  congr 1
  apply funext
  apply transFour <;> rfl

theorem trans_equation (p : Pass) (middle : Expr V ctx)
    (left right : Expr V .witness) (h : Available m H (transClause p)) :
    Derives sig m H (.eq (call p (trans middle left right))
      (transResult middle left right p)) := by
  let c := (transClause p).node
  let sigma : Sub sig [ctx, .witness, .witness] V :=
    Sub.ofScope [ctx, .witness, .witness]
      (fun | Fin.mk 0 _ => middle | Fin.mk 1 _ => left | Fin.mk 2 _ => right)
  have d := Derives.openQuantifiedEquation sigma ((declaration p).equationBody c) h
  have lhs : Term.subst sigma ((declaration p).equationLeft c) =
      call p (trans middle left right) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
    erw [Term.subst]
    congr 1
    apply funext
    apply transOne
    erw [Term.subst]
    congr 1
    apply funext
    apply transEach <;> rfl
  have rhs : Term.subst sigma (((declaration p).equation c).right) =
      transResult middle left right p := by
    change Term.subst sigma (transResult (field [ctx, .witness, .witness] 0)
      (field [ctx, .witness, .witness] 1)
      (field [ctx, .witness, .witness] 2) p) = _
    cases p
    case source | target => simp only [transResult, subst_call] <;> rfl
    case actual =>
      simp only [transResult]
      rw [subst_branch]
      simp only [subst_call]
      rfl
    case expected =>
      simp only [transResult]
      rw [subst_branch]
      simp only [subst_call]
      rfl
  rw [<- lhs, <- rhs]
  exact d

private def branchFirst (second : Expr V ctx) (left right : Expr V .joins) :
    Term sig (ctx :: V) .joins :=
  Term.apply (signature := sig) (.inl .branch)
    (fun | Fin.mk 0 _ => .var (.head _)
         | Fin.mk 1 _ => Term.rename (Ren.weaken ctx) second
         | Fin.mk 2 _ => Term.rename (Ren.weaken ctx) left
         | Fin.mk 3 _ => Term.rename (Ren.weaken ctx) right)

private def branchSecond (first : Expr V ctx) (left right : Expr V .joins) :
    Term sig (ctx :: V) .joins :=
  Term.apply (signature := sig) (.inl .branch)
    (fun | Fin.mk 0 _ => Term.rename (Ren.weaken ctx) first
         | Fin.mk 1 _ => .var (.head _)
         | Fin.mk 2 _ => Term.rename (Ren.weaken ctx) left
         | Fin.mk 3 _ => Term.rename (Ren.weaken ctx) right)

private def branchThird (first second : Expr V ctx) (right : Expr V .joins) :
    Term sig (.joins :: V) .joins :=
  Term.apply (signature := sig) (.inl .branch)
    (fun | Fin.mk 0 _ => Term.rename (Ren.weaken .joins) first
         | Fin.mk 1 _ => Term.rename (Ren.weaken .joins) second
         | Fin.mk 2 _ => .var (.head _)
         | Fin.mk 3 _ => Term.rename (Ren.weaken .joins) right)

private def branchFourth (first second : Expr V ctx) (left : Expr V .joins) :
    Term sig (.joins :: V) .joins :=
  Term.apply (signature := sig) (.inl .branch)
    (fun | Fin.mk 0 _ => Term.rename (Ren.weaken .joins) first
         | Fin.mk 1 _ => Term.rename (Ren.weaken .joins) second
         | Fin.mk 2 _ => Term.rename (Ren.weaken .joins) left
         | Fin.mk 3 _ => .var (.head _))

private theorem branchFirst_open (a b : Expr V ctx) (x y : Expr V .joins) :
    Term.openBinder a (branchFirst b x y) = branch a b x y := by
  have shape : branchFirst b x y =
      branch (.var (.head (V := V) ctx)) (Term.rename (Ren.weaken ctx) b)
        (Term.rename (Ren.weaken ctx) x) (Term.rename (Ren.weaken ctx) y) := rfl
  rw [shape]
  unfold Term.openBinder
  rw [subst_branch]
  have ha : Term.subst (Sub.head ctx a) (.var (.head (V := V) ctx)) = a := rfl
  have hb : Term.subst (Sub.head ctx a) (Term.rename (Ren.weaken ctx) b) = b :=
    Term.open_weaken ctx a b
  have hx : Term.subst (Sub.head ctx a) (Term.rename (Ren.weaken ctx) x) = x :=
    Term.open_weaken ctx a x
  have hy : Term.subst (Sub.head ctx a) (Term.rename (Ren.weaken ctx) y) = y :=
    Term.open_weaken ctx a y
  simp only [ha, hb, hx, hy]

private theorem branchSecond_open (a b : Expr V ctx) (x y : Expr V .joins) :
    Term.openBinder b (branchSecond a x y) = branch a b x y := by
  have shape : branchSecond a x y =
      branch (Term.rename (Ren.weaken ctx) a) (.var (.head (V := V) ctx))
        (Term.rename (Ren.weaken ctx) x) (Term.rename (Ren.weaken ctx) y) := rfl
  rw [shape]
  unfold Term.openBinder
  rw [subst_branch]
  have ha : Term.subst (Sub.head ctx b) (Term.rename (Ren.weaken ctx) a) = a :=
    Term.open_weaken ctx b a
  have hb : Term.subst (Sub.head ctx b) (.var (.head (V := V) ctx)) = b := rfl
  have hx : Term.subst (Sub.head ctx b) (Term.rename (Ren.weaken ctx) x) = x :=
    Term.open_weaken ctx b x
  have hy : Term.subst (Sub.head ctx b) (Term.rename (Ren.weaken ctx) y) = y :=
    Term.open_weaken ctx b y
  simp only [ha, hb, hx, hy]

private theorem branchThird_open (a b : Expr V ctx) (x y : Expr V .joins) :
    Term.openBinder x (branchThird a b y) = branch a b x y := by
  have shape : branchThird a b y =
      branch (Term.rename (Ren.weaken .joins) a)
        (Term.rename (Ren.weaken .joins) b) (.var (.head (V := V) .joins))
        (Term.rename (Ren.weaken .joins) y) := rfl
  rw [shape]
  unfold Term.openBinder
  rw [subst_branch]
  have ha : Term.subst (Sub.head .joins x)
      (Term.rename (Ren.weaken .joins) a) = a :=
    by simpa only [Term.openBinder] using Term.open_weaken .joins x a
  have hb : Term.subst (Sub.head .joins x)
      (Term.rename (Ren.weaken .joins) b) = b :=
    by simpa only [Term.openBinder] using Term.open_weaken .joins x b
  have hx : Term.subst (Sub.head .joins x)
      (.var (.head (V := V) .joins)) = x := rfl
  have hy : Term.subst (Sub.head .joins x)
      (Term.rename (Ren.weaken .joins) y) = y :=
    by simpa only [Term.openBinder] using Term.open_weaken .joins x y
  simp only [ha, hb, hx, hy]

private theorem branchFourth_open (a b : Expr V ctx) (x y : Expr V .joins) :
    Term.openBinder y (branchFourth a b x) = branch a b x y := by
  have shape : branchFourth a b x =
      branch (Term.rename (Ren.weaken .joins) a)
        (Term.rename (Ren.weaken .joins) b)
        (Term.rename (Ren.weaken .joins) x) (.var (.head (V := V) .joins)) := rfl
  rw [shape]
  unfold Term.openBinder
  rw [subst_branch]
  have ha : Term.subst (Sub.head .joins y)
      (Term.rename (Ren.weaken .joins) a) = a :=
    by simpa only [Term.openBinder] using Term.open_weaken .joins y a
  have hb : Term.subst (Sub.head .joins y)
      (Term.rename (Ren.weaken .joins) b) = b :=
    by simpa only [Term.openBinder] using Term.open_weaken .joins y b
  have hx : Term.subst (Sub.head .joins y)
      (Term.rename (Ren.weaken .joins) x) = x :=
    by simpa only [Term.openBinder] using Term.open_weaken .joins y x
  have hy : Term.subst (Sub.head .joins y)
      (.var (.head (V := V) .joins)) = y := rfl
  simp only [ha, hb, hx, hy]

theorem branch_congruence {s s' t t' : Expr V ctx} {a a' b b' : Expr V .joins}
    (hs : Derives sig m H (.eq s s')) (ht : Derives sig m H (.eq t t'))
    (ha : Derives sig m H (.eq a a')) (hb : Derives sig m H (.eq b b')) :
    Derives sig m H (.eq (branch s t a b) (branch s' t' a' b')) := by
  have first := Derives.congruence (branchFirst t a b) hs
  rw [branchFirst_open, branchFirst_open] at first
  have second := Derives.congruence (branchSecond s' a b) ht
  rw [branchSecond_open, branchSecond_open] at second
  have third := Derives.congruence (branchThird s' t' b) ha
  rw [branchThird_open, branchThird_open] at third
  have fourth := Derives.congruence (branchFourth s' t' a') hb
  rw [branchFourth_open, branchFourth_open] at fourth
  exact Derives.equality_trans first
    (Derives.equality_trans second (Derives.equality_trans third fourth))

theorem valid_trans (clauses : forall p, Available m H (transClause p))
    (middle : Expr V ctx) (left right : Expr V .witness) {xs ys : Expr V ctx}
    (leftValid : Derives sig m H (valid left xs middle))
    (rightValid : Derives sig m H (valid right middle ys)) :
    Derives sig m H (valid (trans middle left right) xs ys) := by
  have d (p : Pass) := trans_equation p middle left right (clauses p)
  have source : Derives sig m H (.eq (call .source (trans middle left right)) xs) :=
    Derives.equality_trans (d .source) leftValid.conjElimLeft
  have target : Derives sig m H (.eq (call .target (trans middle left right)) ys) :=
    Derives.equality_trans (d .target)
      rightValid.conjElimRight.conjElimLeft
  have joins : Derives sig m H
      (.eq (branch (call .target left) (call .source right)
          (call .actual left) (call .actual right))
        (branch middle middle
          (call .expected left) (call .expected right))) :=
    branch_congruence leftValid.conjElimRight.conjElimLeft
      rightValid.conjElimLeft
      leftValid.conjElimRight.conjElimRight
      rightValid.conjElimRight.conjElimRight
  have actual : Derives sig m H
      (.eq (call .actual (trans middle left right))
        (call .expected (trans middle left right))) :=
    Derives.equality_trans (d .actual)
      (Derives.equality_trans joins (Derives.equality_symm (d .expected)))
  exact .conjIntro source (.conjIntro target actual)

def transLaw : Form sig [] :=
  let left := field [.witness, .witness, ctx, ctx, ctx] 0
  let right := field [.witness, .witness, ctx, ctx, ctx] 1
  let middle := field [.witness, .witness, ctx, ctx, ctx] 2
  let xs := field [.witness, .witness, ctx, ctx, ctx] 3
  let ys := field [.witness, .witness, ctx, ctx, ctx] 4
  .all ctx (.all ctx (.all ctx (.all .witness (.all .witness
    (.imp (valid left xs middle)
      (.imp (valid right middle ys) (valid (trans middle left right) xs ys)))))))

/-- Transitive composition binds both witnesses, the stored middle context
and both endpoints in R. It keeps every cited defining equation visible. -/
theorem trans_law : Consumer .free transClauses transLaw := by
  have clauses (p : Pass) : Available .free
      (transClauses.map Clause.statement) (transClause p) :=
    Available.of_mem (by
      cases p <;> repeat' first | exact List.Mem.head _ | apply List.Mem.tail)
  unfold transLaw
  refine .allIntro _ _ (.allIntro _ _ (.allIntro _ _ (.allIntro _ _
    (.allIntro _ _ (.impIntro (.impIntro ?_))))))
  apply valid_trans _ _ _ _ (.hyp (.tail _ (.head _))) (.hyp (.head _))
  intro p
  exact Available.withPremise _ (Available.withPremise _
    (Available.lift .witness (Available.lift .witness
      (Available.lift ctx (Available.lift ctx
        (Available.lift ctx (clauses p)))))))

end Logic.Reasoning.Specification.Propositional.PermutationTheory
