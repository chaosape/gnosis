import Logic.Reasoning.Substitution

/-! The intuitionistic reasoning judgment R. Ordinary hypotheses are reusable.
Only the full judgment permits explicit composition of proofs. -/

namespace Logic.Reasoning

/-- The two proof modes of R. Their names are separate from the
specification judgment's modes. -/
inductive RMode where
  | full
  | free
  deriving DecidableEq

/-- Evidence that explicit proof composition is allowed. -/
inductive FullOnly : RMode -> Prop where
  | full : FullOnly .full

theorem fullOnly_free : FullOnly .free -> False := by
  intro allowed
  cases allowed

/-- Intuitionistic natural deduction over an arbitrary many-sorted signature.
`H` is a mutable list of reusable hypotheses. Every rule preserves it except
the explicitly opened assumption in introduction and elimination rules. -/
inductive Derives {S : Type} (signature : Signature S) :
    RMode -> {V : List S} -> List (Form signature V) -> Form signature V -> Prop where
  | hyp {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A : Form signature V} (member : List.Mem A H) :
      Derives signature mode H A
  | falseElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A : Form signature V}
      (proof : Derives signature mode H .false) :
      Derives signature mode H A
  | conjIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A B : Form signature V}
      (left : Derives signature mode H A)
      (right : Derives signature mode H B) :
      Derives signature mode H (.conj A B)
  | conjElimLeft {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A B : Form signature V}
      (proof : Derives signature mode H (.conj A B)) :
      Derives signature mode H A
  | conjElimRight {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A B : Form signature V}
      (proof : Derives signature mode H (.conj A B)) :
      Derives signature mode H B
  | impIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A B : Form signature V}
      (proof : Derives signature mode (A :: H) B) :
      Derives signature mode H (.imp A B)
  | impElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A B : Form signature V}
      (function : Derives signature mode H (.imp A B))
      (argument : Derives signature mode H A) :
      Derives signature mode H B
  | disjIntroLeft {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A B : Form signature V}
      (proof : Derives signature mode H A) :
      Derives signature mode H (.disj A B)
  | disjIntroRight {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A B : Form signature V}
      (proof : Derives signature mode H B) :
      Derives signature mode H (.disj A B)
  | disjElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {A B C : Form signature V}
      (proof : Derives signature mode H (.disj A B))
      (left : Derives signature mode (A :: H) C)
      (right : Derives signature mode (B :: H) C) :
      Derives signature mode H C
  | allIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} (sort : S)
      (body : Form signature (sort :: V))
      (proof : Derives signature mode
        (Form.renameList (Ren.weaken sort) H) body) :
      Derives signature mode H (.all sort body)
  | allElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (body : Form signature (sort :: V)) (term : Term signature V sort)
      (proof : Derives signature mode H (.all sort body)) :
      Derives signature mode H (Form.openBinder term body)
  | exIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (body : Form signature (sort :: V)) (term : Term signature V sort)
      (proof : Derives signature mode H (Form.openBinder term body)) :
      Derives signature mode H (.ex sort body)
  | exElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (body : Form signature (sort :: V)) (target : Form signature V)
      (proof : Derives signature mode H (.ex sort body))
      (branch : Derives signature mode
        (body :: Form.renameList (Ren.weaken sort) H)
        (Form.rename (Ren.weaken sort) target)) :
      Derives signature mode H target
  | eqRefl {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (term : Term signature V sort) :
      Derives signature mode H (.eq term term)
  | eqReplace {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      {left right : Term signature V sort}
      (equality : Derives signature mode H (.eq left right))
      (slot : Form signature (sort :: V))
      (proof : Derives signature mode H (Form.openBinder left slot)) :
      Derives signature mode H (Form.openBinder right slot)
  | comp {mode : RMode} {V : List S}
      {H : List (Form signature V)} {B C : Form signature V}
      (allowed : FullOnly mode)
      (producer : Derives signature mode H B)
      (consumer : Derives signature mode (B :: H) C) :
      Derives signature mode H C

namespace Derives

variable {S : Type} {signature : Signature S}

theorem identity {mode : RMode} {V : List S} {H : List (Form signature V)}
    {formula : Form signature V} (member : List.Mem formula H) :
    Derives signature mode H formula :=
  .hyp member

theorem openBinder_eq_head {V : List S} {sort : S}
    (value right : Term signature V sort) :
    Form.openBinder value
        (.eq (.var (Var.head (V := V) sort))
          (Term.rename (Ren.weaken sort) right)) =
      .eq value right := by
  unfold Form.openBinder Form.subst
  change Form.eq value
      (Term.openBinder value (Term.rename (Ren.weaken sort) right)) =
    Form.eq value right
  rw [Term.open_weaken sort value right]

theorem openBinder_eq_tail {V : List S} {sort : S}
    (left value : Term signature V sort) :
    Form.openBinder value
        (.eq (Term.rename (Ren.weaken sort) left)
          (.var (Var.head (V := V) sort))) =
      .eq left value := by
  unfold Form.openBinder Form.subst
  change Form.eq
      (Term.openBinder value (Term.rename (Ren.weaken sort) left)) value =
    Form.eq left value
  rw [Term.open_weaken sort value left]

theorem equality_symm {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort : S}
    {left right : Term signature V sort}
    (equality : Derives signature mode H (.eq left right)) :
    Derives signature mode H (.eq right left) := by
  let slot : Form signature (sort :: V) :=
    .eq (.var (Var.head (V := V) sort))
      (Term.rename (Ren.weaken sort) left)
  have result := Derives.eqReplace equality slot (by
    rw [openBinder_eq_head]
    exact .eqRefl (mode := mode) (signature := signature) left)
  rw [openBinder_eq_head] at result
  exact result

theorem equality_trans {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort : S}
    {left middle right : Term signature V sort}
    (first : Derives signature mode H (.eq left middle))
    (second : Derives signature mode H (.eq middle right)) :
    Derives signature mode H (.eq left right) := by
  let slot : Form signature (sort :: V) :=
    .eq (Term.rename (Ren.weaken sort) left)
      (.var (Var.head (V := V) sort))
  have result := Derives.eqReplace second slot (by
    rw [openBinder_eq_tail]
    exact first)
  rw [openBinder_eq_tail] at result
  exact result

/-- Equality is a congruence for every one-hole term context. The context
is a term with one distinguished outer variable, so this uses only the
ordinary equality replacement rule of R. -/
theorem congruence {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort result : S}
    {left right : Term signature V sort}
    (context : Term signature (sort :: V) result)
    (equality : Derives signature mode H (.eq left right)) :
    Derives signature mode H
      (.eq (Term.openBinder left context) (Term.openBinder right context)) := by
  let openedLeft := Term.openBinder left context
  let slot : Form signature (sort :: V) :=
    .eq (Term.rename (Ren.weaken sort) openedLeft) context
  have start : Derives signature mode H (Form.openBinder left slot) := by
    change Derives signature mode H
      (.eq (Term.openBinder left (Term.rename (Ren.weaken sort) openedLeft))
        (Term.openBinder left context))
    rw [Term.open_weaken]
    exact .eqRefl (mode := mode) (signature := signature) openedLeft
  have result := Derives.eqReplace equality slot start
  unfold Form.openBinder at result
  change Derives signature mode H
    (.eq (Term.subst (Sub.head sort right) (Term.rename (Ren.weaken sort) openedLeft))
      (Term.openBinder right context)) at result
  have first : Term.subst (Sub.head sort right)
      (Term.rename (Ren.weaken sort) openedLeft) = openedLeft :=
    Term.open_weaken sort right openedLeft
  rw [first] at result
  exact result

end Derives

end Logic.Reasoning
