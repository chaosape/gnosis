import Logic.Reasoning.Specification.Propositional.PermutationKeep

/-! The adjacent swap constructor, proved using only its four checked
equations and the validity of its suffix witness. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

variable {V : List Kind} {m : RMode} {H : List (Form sig V)}

def swapClause (p : Pass) : Clause where
  pass := p
  node := { val := .swap, property := rfl }

def swapClauses : List Clause :=
  [swapClause .source, swapClause .target, swapClause .actual, swapClause .expected]

def swap (a b : Expr V item) (w : Expr V .witness) : Expr V .witness :=
  Term.apply (signature := sig) (.inl .swap)
    (fun | Fin.mk 0 _ => a | Fin.mk 1 _ => b | Fin.mk 2 _ => w)

def swapResult (a b : Expr V item) (w : Expr V .witness) :
    (p : Pass) -> Expr V p.result
  | .source => cons a (cons b (call .source w))
  | .target => cons b (cons a (call .target w))
  | .actual => call .actual w
  | .expected => call .expected w

private theorem swapEach {P : Fin 3 -> Prop} (zero : P 0) (one : P 1) (two : P 2) :
    forall i, P i
  | Fin.mk 0 _ => zero
  | Fin.mk 1 _ => one
  | Fin.mk 2 _ => two

private theorem swapOne {P : Fin 1 -> Prop} (zero : P 0) : forall i, P i
  | Fin.mk 0 _ => zero

theorem swap_equation (p : Pass) (a b : Expr V item) (w : Expr V .witness)
    (h : Available m H (swapClause p)) :
    Derives sig m H (.eq (call p (swap a b w)) (swapResult a b w p)) := by
  let c := (swapClause p).node
  let sigma : Sub sig [item, item, .witness] V :=
    Sub.ofScope [item, item, .witness]
      (fun | Fin.mk 0 _ => a | Fin.mk 1 _ => b | Fin.mk 2 _ => w)
  have d := Derives.openQuantifiedEquation sigma ((declaration p).equationBody c) h
  have left : Term.subst sigma ((declaration p).equationLeft c) = call p (swap a b w) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
    erw [Term.subst]
    congr 1
    apply funext
    apply swapOne
    erw [Term.subst]
    congr 1
    apply funext
    apply swapEach <;> rfl
  have right : Term.subst sigma (((declaration p).equation c).right) =
      swapResult a b w p := by
    change Term.subst sigma (swapResult (field [item, item, .witness] 0)
      (field [item, item, .witness] 1) (field [item, item, .witness] 2) p) = _
    cases p <;> simp only [swapResult, subst_cons, subst_call] <;> rfl
  rw [<- left, <- right]
  exact d

theorem rewrite_cons {xs ys : Expr V ctx} (a : Expr V item)
    (eq : Derives sig m H (.eq xs ys)) :
    Derives sig m H (.eq (cons a xs) (cons a ys)) := by
  exact rewrite_tail a eq (Derives.eqRefl (cons a xs))

theorem valid_swap (clauses : forall p, Available m H (swapClause p))
    (a b : Expr V item) {w : Expr V .witness} {xs ys : Expr V ctx}
    (v : Derives sig m H (valid w xs ys)) :
    Derives sig m H (valid (swap a b w) (cons a (cons b xs)) (cons b (cons a ys))) := by
  have d (p : Pass) := swap_equation p a b w (clauses p)
  have source : Derives sig m H
      (.eq (call .source (swap a b w)) (cons a (cons b xs))) :=
    Derives.equality_trans (d .source)
      (rewrite_cons a (rewrite_cons b v.conjElimLeft))
  have target : Derives sig m H
      (.eq (call .target (swap a b w)) (cons b (cons a ys))) :=
    Derives.equality_trans (d .target)
      (rewrite_cons b (rewrite_cons a v.conjElimRight.conjElimLeft))
  have join : Derives sig m H
      (.eq (call .actual (swap a b w)) (call .expected (swap a b w))) :=
    Derives.equality_trans (d .actual)
      (Derives.equality_trans v.conjElimRight.conjElimRight
        (Derives.equality_symm (d .expected)))
  exact .conjIntro source (.conjIntro target join)

def swapLaw : Form sig [] :=
  let a := field [item, item, .witness, ctx, ctx] 0
  let b := field [item, item, .witness, ctx, ctx] 1
  let w := field [item, item, .witness, ctx, ctx] 2
  let xs := field [item, item, .witness, ctx, ctx] 3
  let ys := field [item, item, .witness, ctx, ctx] 4
  .all ctx (.all ctx (.all .witness (.all item (.all item
    (.imp (valid w xs ys)
      (valid (swap a b w) (cons a (cons b xs)) (cons b (cons a ys))))))))

/-- The adjacent-swap rule binds the two items, suffix witness and both
contexts in R. All four constructor equations remain explicit premises. -/
theorem swap_law : Consumer .free swapClauses swapLaw := by
  have clauses (p : Pass) : Available .free (swapClauses.map Clause.statement) (swapClause p) :=
    Available.of_mem (by
      cases p <;> repeat' first | exact List.Mem.head _ | apply List.Mem.tail)
  unfold swapLaw
  refine .allIntro _ _ (.allIntro _ _ (.allIntro _ _ (.allIntro _ _
    (.allIntro _ _ (.impIntro ?_)))))
  apply valid_swap _ _ _ (.hyp (.head _))
  intro p
  exact Available.withPremise _ (Available.lift item (Available.lift item
    (Available.lift .witness (Available.lift ctx (Available.lift ctx (clauses p))))))

end Logic.Reasoning.Specification.Propositional.PermutationTheory
