import Logic.Reasoning.Specification.Propositional.PermutationReplay
import Logic.Reasoning.Declarations.EquationOpening

/-! Non-nullary equation use. In the theorem at the bottom the element,
witness and two contexts are bound in R. Only checked equations remain
in the hypothesis list. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

variable {V : List Kind} {m : RMode} {H : List (Form sig V)}

private def emptyMap (scope : List Kind) : Sub sig [] scope := fun _ x => nomatch x

def Available (m : RMode) (H : List (Form sig V)) (c : Clause) : Prop :=
  Derives sig m H (Form.subst (emptyMap V) c.statement)

theorem Available.derives {c : Clause} (h : Available m H c) :
    Derives sig m H (Form.subst (emptyMap V) c.statement) := h

theorem Available.withPremise {c : Clause} (extra : Form sig V)
    (h : Available m H c) :
    Derives sig m (extra :: H) (Form.subst (emptyMap V) c.statement) :=
  Derives.weaken (Available.derives h)

theorem Available.of_mem {cs : List Clause} {c : Clause} (h : List.Mem c cs) :
    Available m (cs.map Clause.statement) c := by
  have d : Derives sig m (cs.map Clause.statement) c.statement :=
    .hyp (List.mem_map.mpr (Exists.intro c (And.intro h rfl)))
  unfold Available
  rw [Form.subst_congr _ (Sub.identity sig []) (by intro s x; cases x), Form.subst_identity]
  exact d

theorem Available.lift (sort : Kind) {c : Clause} (h : Available m H c) :
    Available m (Form.renameList (Ren.weaken sort) H) c := by
  have d := Derives.rename (Ren.weaken sort) h
  rw [Form.rename_subst] at d
  unfold Available
  rw [Form.subst_congr _ (emptyMap (sort :: V)) (by intro s x; cases x)] at d
  exact d

def keepClause (p : Pass) : Clause where
  pass := p
  node := { val := .keep, property := rfl }

def keepClauses : List Clause :=
  [keepClause .source, keepClause .target, keepClause .actual, keepClause .expected]

def keep (a : Expr V item) (w : Expr V .witness) : Expr V .witness :=
  Term.apply (signature := sig) (.inl .keep) (fun | Fin.mk 0 _ => a | Fin.mk 1 _ => w)

def keepResult (a : Expr V item) (w : Expr V .witness) : (p : Pass) -> Expr V p.result
  | .source => cons a (call .source w)
  | .target => cons a (call .target w)
  | .actual => call .actual w
  | .expected => call .expected w

private theorem eachOne {P : Fin 1 -> Prop} (zero : P 0) : forall i, P i
  | Fin.mk 0 _ => zero

private theorem eachTwo {P : Fin 2 -> Prop} (zero : P 0) (one : P 1) : forall i, P i
  | Fin.mk 0 _ => zero
  | Fin.mk 1 _ => one

theorem subst_call {W : List Kind} (sigma : Sub sig V W) (p : Pass) (w : Expr V .witness) :
    Term.subst sigma (call p w) = call p (Term.subst sigma w) := by
  unfold call
  rw [Term.subst]
  congr 1
  apply funext
  apply eachOne
  rfl

theorem subst_cons {W : List Kind} (sigma : Sub sig V W) (a : Expr V item) (t : Expr V ctx) :
    Term.subst sigma (cons a t) = cons (Term.subst sigma a) (Term.subst sigma t) := by
  unfold cons
  rw [Term.subst]
  congr 1
  apply funext
  apply eachTwo <;> rfl

theorem keep_equation (p : Pass) (a : Expr V item) (w : Expr V .witness)
    (h : Available m H (keepClause p)) :
    Derives sig m H (.eq (call p (keep a w)) (keepResult a w p)) := by
  let c := (keepClause p).node
  let sigma : Sub sig [item, .witness] V :=
    Sub.ofScope [item, .witness] (fun | Fin.mk 0 _ => a | Fin.mk 1 _ => w)
  have d := Derives.openQuantifiedEquation sigma ((declaration p).equationBody c) h
  have left : Term.subst sigma ((declaration p).equationLeft c) = call p (keep a w) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
    erw [Term.subst]
    congr 1
    apply funext
    apply eachOne
    erw [Term.subst]
    congr 1
    apply funext
    apply eachTwo <;> rfl
  have right : Term.subst sigma (((declaration p).equation c).right) = keepResult a w p := by
    change Term.subst sigma (keepResult (field [item, .witness] 0)
      (field [item, .witness] 1) p) = _
    cases p <;> simp only [keepResult, subst_cons, subst_call] <;> rfl
  rw [<- left, <- right]
  exact d

theorem rewrite_tail {left xs ys : Expr V ctx} (a : Expr V item)
    (eq : Derives sig m H (.eq xs ys)) (d : Derives sig m H (.eq left (cons a xs))) :
    Derives sig m H (.eq left (cons a ys)) := by
  let slot : Form sig (ctx :: V) := .eq (Term.rename (Ren.weaken ctx) left)
    (cons (Term.rename (Ren.weaken ctx) a) (.var (.head _)))
  have opened (t : Expr V ctx) : Form.openBinder t slot = .eq left (cons a t) := by
    unfold Form.openBinder slot
    rw [Form.subst, subst_cons]
    change Form.eq (Term.openBinder t (Term.rename (Ren.weaken ctx) left))
      (cons (Term.openBinder t (Term.rename (Ren.weaken ctx) a)) t) = _
    rw [Term.open_weaken, Term.open_weaken]
  rw [<- opened ys]
  apply Derives.eqReplace eq slot
  rw [opened xs]
  exact d

theorem valid_keep (clauses : forall p, Available m H (keepClause p))
    (a : Expr V item) {w : Expr V .witness} {xs ys : Expr V ctx}
    (v : Derives sig m H (valid w xs ys)) :
    Derives sig m H (valid (keep a w) (cons a xs) (cons a ys)) := by
  have d (p : Pass) := keep_equation p a w (clauses p)
  exact .conjIntro (rewrite_tail a v.conjElimLeft (d .source)) (.conjIntro
    (rewrite_tail a v.conjElimRight.conjElimLeft (d .target))
    (Derives.equality_trans (d .actual)
      (Derives.equality_trans v.conjElimRight.conjElimRight
        (Derives.equality_symm (d .expected)))))

def keepLaw : Form sig [] :=
  let a := field [item, .witness, ctx, ctx] 0
  let w := field [item, .witness, ctx, ctx] 1
  let xs := field [item, .witness, ctx, ctx] 2
  let ys := field [item, .witness, ctx, ctx] 3
  .all ctx (.all ctx (.all .witness (.all item
    (.imp (valid w xs ys) (valid (keep a w) (cons a xs) (cons a ys))))))

/-- The common-head rule binds all four inputs in R. -/
theorem keep_law : Consumer .free keepClauses keepLaw := by
  have clauses (p : Pass) : Available .free (keepClauses.map Clause.statement) (keepClause p) :=
    Available.of_mem (by
      cases p <;> repeat' first | exact List.Mem.head _ | apply List.Mem.tail)
  unfold keepLaw
  refine .allIntro _ _ (.allIntro _ _ (.allIntro _ _ (.allIntro _ _ (.impIntro ?_))))
  apply valid_keep _ _ (.hyp (.head _))
  intro p
  exact Available.withPremise _ (Available.lift item (Available.lift .witness
    (Available.lift ctx (Available.lift ctx (clauses p)))))

end Logic.Reasoning.Specification.Propositional.PermutationTheory
