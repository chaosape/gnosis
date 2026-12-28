import Logic.Reasoning.Specification.Propositional.PermutationTrans

/-! Elimination of existential permutation evidence. These rules do not
inspect or trust the hidden witness. They open it in the ordinary R
existential rule and construct a new checked witness from the premises. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

variable {V W : List Kind} {m : RMode} {H : List (Form sig V)}

private theorem eachOne {P : Fin 1 -> Prop} (zero : P 0) : forall i, P i
  | Fin.mk 0 _ => zero

private theorem eachTwo {P : Fin 2 -> Prop} (zero : P 0) (one : P 1) : forall i, P i
  | Fin.mk 0 _ => zero
  | Fin.mk 1 _ => one

private theorem rename_call (rho : Ren V W) (p : Pass) (w : Expr V .witness) :
    Term.rename rho (call p w) = call p (Term.rename rho w) := by
  unfold call
  rw [Term.rename]
  congr 1
  apply funext
  apply eachOne
  rfl

private theorem rename_cons (rho : Ren V W) (a : Expr V item) (xs : Expr V ctx) :
    Term.rename rho (cons a xs) = cons (Term.rename rho a) (Term.rename rho xs) := by
  unfold cons
  rw [Term.rename]
  congr 1
  apply funext
  apply eachTwo <;> rfl

theorem rename_valid (rho : Ren V W) (w : Expr V .witness)
    (xs ys : Expr V ctx) :
    Form.rename rho (valid w xs ys) =
      valid (Term.rename rho w) (Term.rename rho xs) (Term.rename rho ys) := by
  unfold valid
  simp only [Form.rename, rename_call]

private theorem rename_lift_weaken (sort : Kind) (rho : Ren V W)
    (t : Expr V ctx) :
    Term.rename (Ren.lift sort rho) (Term.rename (Ren.weaken sort) t) =
      Term.rename (Ren.weaken sort) (Term.rename rho t) := by
  rw [Term.rename_comp, Term.rename_comp]
  apply Term.rename_congr
  intro current x
  exact Ren.lift_weaken sort rho current x

theorem rename_perm (rho : Ren V W) (xs ys : Expr V ctx) :
    Form.rename rho (perm xs ys) = perm (Term.rename rho xs) (Term.rename rho ys) := by
  unfold perm
  simp only [Form.rename]
  rw [rename_valid]
  simp only [valid]
  rw [rename_lift_weaken .witness rho xs, rename_lift_weaken .witness rho ys]
  rfl

theorem perm_keep {clauses : forall p, Available m H (keepClause p)}
    (a : Expr V item) {xs ys : Expr V ctx}
    (proof : Derives sig m H (perm xs ys)) :
    Derives sig m H (perm (cons a xs) (cons a ys)) := by
  unfold perm at proof
  refine Derives.exElim
    (valid (.var (.head (V := V) .witness))
      (Term.rename (Ren.weaken .witness) xs)
      (Term.rename (Ren.weaken .witness) ys))
    (perm (cons a xs) (cons a ys)) proof ?_
  rw [rename_perm, rename_cons, rename_cons]
  apply perm_intro (w := keep (Term.rename (Ren.weaken .witness) a)
    (.var (.head (V := V) .witness)))
  apply valid_keep
  next =>
    intro p
    exact Available.withPremise _ (Available.lift .witness (clauses p))
  next => exact .hyp (.head _)

theorem perm_swap {clauses : forall p, Available m H (swapClause p)}
    (a b : Expr V item) {xs ys : Expr V ctx}
    (proof : Derives sig m H (perm xs ys)) :
    Derives sig m H (perm (cons a (cons b xs)) (cons b (cons a ys))) := by
  unfold perm at proof
  refine Derives.exElim
    (valid (.var (.head (V := V) .witness))
      (Term.rename (Ren.weaken .witness) xs)
      (Term.rename (Ren.weaken .witness) ys))
    (perm (cons a (cons b xs)) (cons b (cons a ys))) proof ?_
  rw [rename_perm, rename_cons, rename_cons, rename_cons, rename_cons]
  apply perm_intro (w := swap (Term.rename (Ren.weaken .witness) a)
    (Term.rename (Ren.weaken .witness) b)
    (.var (.head (V := V) .witness)))
  apply valid_swap
  next =>
    intro p
    exact Available.withPremise _ (Available.lift .witness (clauses p))
  next => exact .hyp (.head _)

theorem perm_trans {clauses : forall p, Available m H (transClause p)}
    {middle xs ys : Expr V ctx}
    (left : Derives sig m H (perm xs middle))
    (right : Derives sig m H (perm middle ys)) :
    Derives sig m H (perm xs ys) := by
  let leftBody : Form sig (.witness :: V) :=
    valid (.var (.head (V := V) .witness))
      (Term.rename (Ren.weaken .witness) xs)
      (Term.rename (Ren.weaken .witness) middle)
  let rightBody : Form sig (.witness :: .witness :: V) :=
    valid (.var (.head (V := .witness :: V) .witness))
      (Term.rename (Ren.weaken .witness)
        (Term.rename (Ren.weaken .witness) middle))
      (Term.rename (Ren.weaken .witness)
        (Term.rename (Ren.weaken .witness) ys))
  unfold perm at left
  refine Derives.exElim leftBody (perm xs ys) left ?_
  rw [rename_perm]
  have rightHere : Derives sig m
      (leftBody :: Form.renameList (Ren.weaken Kind.witness) H)
      (perm (Term.rename (Ren.weaken .witness) middle)
        (Term.rename (Ren.weaken .witness) ys)) := by
    have renamed := Derives.rename (Ren.weaken .witness) right
    rw [rename_perm] at renamed
    exact Derives.weaken (extra := leftBody) renamed
  unfold perm at rightHere
  refine Derives.exElim rightBody
    (perm (Term.rename (Ren.weaken .witness) xs)
      (Term.rename (Ren.weaken .witness) ys)) rightHere ?_
  rw [rename_perm]
  let middle' := Term.rename (Ren.weaken .witness)
    (Term.rename (Ren.weaken .witness) middle)
  let leftWitness : Expr (.witness :: .witness :: V) .witness :=
    .var (.tail .witness (.head (V := V) .witness))
  let rightWitness : Expr (.witness :: .witness :: V) .witness :=
    .var (.head (V := .witness :: V) .witness)
  apply perm_intro (w := trans middle' leftWitness rightWitness)
  apply valid_trans
  next =>
    intro p
    exact Available.withPremise _ (Available.withPremise _
      (Available.lift .witness (Available.lift .witness (clauses p))))
  next =>
    simp only [middle', leftWitness]
    change Derives sig m _ (valid
      (Term.rename (Ren.weaken Kind.witness) (.var (.head (V := V) Kind.witness)))
      (Term.rename (Ren.weaken Kind.witness) (Term.rename (Ren.weaken Kind.witness) xs))
      (Term.rename (Ren.weaken Kind.witness) (Term.rename (Ren.weaken Kind.witness) middle)))
    rw [<- rename_valid (Ren.weaken Kind.witness)
      (.var (.head (V := V) Kind.witness))
      (Term.rename (Ren.weaken Kind.witness) xs)
      (Term.rename (Ren.weaken Kind.witness) middle)]
    change Derives sig m _ (Form.rename (Ren.weaken Kind.witness) leftBody)
    exact .hyp (.tail _ (.head _))
  next => exact .hyp (.head _)

def keepPermLaw : Form sig [] :=
  let a := field [item, ctx, ctx] 0
  let xs := field [item, ctx, ctx] 1
  let ys := field [item, ctx, ctx] 2
  .all ctx (.all ctx (.all item
    (.imp (perm xs ys) (perm (cons a xs) (cons a ys)))))

theorem keep_perm_law : Consumer .free keepClauses keepPermLaw := by
  have clauses (p : Pass) : Available .free
      (keepClauses.map Clause.statement) (keepClause p) :=
    Available.of_mem (by
      cases p <;> repeat' first | exact List.Mem.head _ | apply List.Mem.tail)
  unfold keepPermLaw
  refine .allIntro _ _ (.allIntro _ _ (.allIntro _ _ (.impIntro ?_)))
  apply perm_keep (clauses := fun p =>
    Available.withPremise _ (Available.lift item (Available.lift ctx
      (Available.lift ctx (clauses p)))))
  exact .hyp (.head _)

def swapPermLaw : Form sig [] :=
  let a := field [item, item, ctx, ctx] 0
  let b := field [item, item, ctx, ctx] 1
  let xs := field [item, item, ctx, ctx] 2
  let ys := field [item, item, ctx, ctx] 3
  .all ctx (.all ctx (.all item (.all item
    (.imp (perm xs ys)
      (perm (cons a (cons b xs)) (cons b (cons a ys)))))))

theorem swap_perm_law : Consumer .free swapClauses swapPermLaw := by
  have clauses (p : Pass) : Available .free
      (swapClauses.map Clause.statement) (swapClause p) :=
    Available.of_mem (by
      cases p <;> repeat' first | exact List.Mem.head _ | apply List.Mem.tail)
  unfold swapPermLaw
  refine .allIntro _ _ (.allIntro _ _ (.allIntro _ _ (.allIntro _ _ (.impIntro ?_))))
  apply perm_swap (clauses := fun p =>
    Available.withPremise _ (Available.lift item (Available.lift item
      (Available.lift ctx (Available.lift ctx (clauses p))))))
  exact .hyp (.head _)

def transPermLaw : Form sig [] :=
  let middle := field [ctx, ctx, ctx] 0
  let xs := field [ctx, ctx, ctx] 1
  let ys := field [ctx, ctx, ctx] 2
  .all ctx (.all ctx (.all ctx
    (.imp (perm xs middle) (.imp (perm middle ys) (perm xs ys)))))

theorem trans_perm_law : Consumer .free transClauses transPermLaw := by
  have clauses (p : Pass) : Available .free
      (transClauses.map Clause.statement) (transClause p) :=
    Available.of_mem (by
      cases p <;> repeat' first | exact List.Mem.head _ | apply List.Mem.tail)
  unfold transPermLaw
  refine .allIntro _ _ (.allIntro _ _ (.allIntro _ _
    (.impIntro (.impIntro ?_))))
  apply perm_trans (clauses := fun p =>
    Available.withPremise _ (Available.withPremise _
      (Available.lift ctx (Available.lift ctx (Available.lift ctx (clauses p))))))
  next => exact .hyp (.tail _ (.head _))
  next => exact .hyp (.head _)

end Logic.Reasoning.Specification.Propositional.PermutationTheory
