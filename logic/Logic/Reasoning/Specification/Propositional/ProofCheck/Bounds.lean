import Logic.Reasoning.Specification.Propositional.ProofCheck.Checks

/-! Identity is valid for every formula, including an open variable.
Use simultaneous R data induction for reflexivity of the comparisons. -/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

variable {V : List SortCode} {mode : RMode} {H : List (Form signature V)}

local notation "R" => JointDerives proofCheckerFamily

private theorem sameApplication {f : Fn}
    {xs ys : (i : Fin (signature.functionArguments f).length) ->
      Term signature V (signature.functionArguments f)[i]}
    (h : forall i, xs i = ys i) :
    Term.apply (signature := signature) f xs = Term.apply (signature := signature) f ys :=
  congrArg _ (funext h)

-- Substitution produces functions of a finite field index. Compare each
-- argument separately, including nullary constructors.
local macro "fields_eq" : tactic =>
  `(tactic| repeat' first
      | rfl
      | exact Term.open_weaken _ _ _
      | exact fun i => Fin.elim0 i
      | refine sameApplication ?_
      | refine Fin.cases ?_ ?_)

private theorem instantiate {s : SortCode} {l r : Expr V s}
    (i : proofCheckerFamily.Index)
    (c : description.ConstructorAt (proofCheckerFamily.definition i).recursiveSort)
    (xs : (j : Fin (description.grammar.fields c).length) ->
      Term signature V (description.grammar.fields c)[j])
    (ys : (j : Fin (proofCheckerFamily.definition i).plan.parameterSorts.length) ->
      Term signature V (proofCheckerFamily.definition i).plan.parameterSorts[j])
    (h : (proofCheckerFamily.definition i).equationInstance c xs ys = Form.eq l r) :
    R mode H (.eq l r) :=
  by rw [<- h]; exact JointDerives.equationInstance i c xs ys

private theorem sameEquality {s : SortCode} {a b c d : Expr V s}
    (h : a = c) (k : b = d) : Form.eq a b = Form.eq c d := by rw [h, k]

local macro "by_equation " n:num c:term:max xs:term:max ys:term:max : tactic =>
  `(tactic| (
    refine instantiate (Fin.mk $n (by decide)) (Subtype.mk $c rfl) $xs $ys ?_
    erw [FunctionDefinition.equationInstance_eq]
    refine sameEquality ?_ ?_ <;> fields_eq))

private theorem rightComparison {s : SortCode} {x y : Expr V s}
    (compare : {U : List SortCode} -> Expr U s -> Expr U s -> Expr U .verdict)
    (slot : Expr (s :: V) .verdict)
    (opens : forall t : Expr V s, Term.openBinder t slot = compare y t)
    (eq : R mode H (.eq x y))
    (ih : R mode H (.eq (compare y y) verdictTrue)) :
    R mode H (.eq (compare y x) verdictTrue) := by
  have lifted := JointDerives.eqCongr slot eq
  rw [opens, opens] at lifted
  exact lifted.eqTrans ih

private theorem andTrue {x y : Expr V .verdict}
    (l : R mode H (.eq x verdictTrue)) (r : R mode H (.eq y verdictTrue)) :
    R mode H (.eq (verdictAndCall x y) verdictTrue) :=
  .impElim (.impElim (verdictAnd_true_intro _ _) l) r

private theorem labelCompare {x y : Expr V .label}
    (eq : R mode H (.eq x y))
    (ih : R mode H (.eq (labelEqualCall y y) verdictTrue)) :
    R mode H (.eq (labelEqualCall y x) verdictTrue) := by
  refine rightComparison labelEqualCall
    (labelEqualCall (Term.rename (Ren.weaken SortCode.label) y) (.var (.head SortCode.label))) ?_ eq ih
  intro t
  fields_eq

private theorem formulaCompare {x y : Expr V .formula}
    (eq : R mode H (.eq x y))
    (ih : R mode H (.eq (formulaEqualCall y y) verdictTrue)) :
    R mode H (.eq (formulaEqualCall y x) verdictTrue) := by
  refine rightComparison formulaEqualCall
    (formulaEqualCall (Term.rename (Ren.weaken SortCode.formula) y) (.var (.head SortCode.formula))) ?_ eq ih
  intro t
  fields_eq

private theorem contextCompare {x y : Expr V .context}
    (eq : R mode H (.eq x y))
    (ih : R mode H (.eq (contextEqualCall y y) verdictTrue)) :
    R mode H (.eq (contextEqualCall y x) verdictTrue) := by
  refine rightComparison contextEqualCall
    (contextEqualCall (Term.rename (Ren.weaken SortCode.context) y) (.var (.head SortCode.context))) ?_ eq ih
  intro t
  fields_eq

private theorem zeroRefl :
    R mode H (.eq (labelEqualCall labelZero labelZero) verdictTrue) := by
  have eq : R mode H (.eq (labelEqualCall labelZero labelZero)
      (labelIsZeroCall labelZero)) := by
    by_equation 4 .labelZero at0 (at1 labelZero)
  apply eq.eqTrans
  by_equation 2 .labelZero at0 at0

private theorem succRefl (a : Expr V .label)
    (ih : R mode H (.eq (labelEqualCall a a) verdictTrue)) :
    R mode H (.eq (labelEqualCall (labelSucc a) (labelSucc a)) verdictTrue) := by
  have eq : R mode H (.eq (labelEqualCall (labelSucc a) (labelSucc a))
      (verdictAndCall (verdictNotCall (labelIsZeroCall (labelSucc a)))
        (labelEqualCall a (labelPredCall (labelSucc a))))) := by
    by_equation 4 .labelSucc (at1 a) (at1 (labelSucc a))
  refine eq.eqTrans (andTrue ?_ (labelCompare ?_ ih))
  next =>
    have no : R mode H (.eq (labelIsZeroCall (labelSucc a)) verdictFalse) := by
      by_equation 2 .labelSucc (at1 a) at0
    have neg : R mode H (.eq (verdictNotCall verdictFalse) verdictTrue) := by
      by_equation 0 .verdictFalse at0 at0
    have lifted := JointDerives.eqCongr (verdictNotCall (.var (.head SortCode.verdict))) no
    have same : Form.eq (Term.openBinder (labelIsZeroCall (labelSucc a))
        (verdictNotCall (.var (.head SortCode.verdict))))
        (Term.openBinder (V := V) verdictFalse (verdictNotCall (.var (.head SortCode.verdict)))) =
        Form.eq (verdictNotCall (labelIsZeroCall (labelSucc a)))
          (verdictNotCall verdictFalse) := by
      refine sameEquality ?_ ?_ <;> fields_eq
    rw [same] at lifted
    exact lifted.eqTrans neg
  next => by_equation 3 .labelSucc (at1 a) at0

private theorem tagRefl (n : Nat) :
    R mode H (.eq (labelEqualCall (labelCodeTerm n) (labelCodeTerm n)) verdictTrue) := by
  induction n with
  | zero => exact zeroRefl
  | succ _ ih => exact succRefl _ ih

private theorem formulaAtomRefl (a : Expr V .label)
    (ih0 : R mode H (.eq (labelEqualCall a a) verdictTrue)) :
    R mode H (.eq (formulaEqualCall (formulaAtom a) (formulaAtom a)) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall (formulaAtom a)) (labelCodeTerm 0)) := by
    by_equation 9 .formulaAtom (at1 a) at0
  have eq : R mode H (.eq (formulaEqualCall (formulaAtom a) (formulaAtom a))
      (verdictAndCall (labelEqualCall (labelCodeTerm 0) (formulaTagCall (formulaAtom a)))
        (labelEqualCall a (formulaDataCall (formulaAtom a))))) := by
    by_equation 14 .formulaAtom (at1 a) (at1 (formulaAtom a))
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 0))
    (labelCompare ?_ ih0))
  next => by_equation 10 .formulaAtom (at1 a) at0

private theorem formulaOneRefl :
    R mode H (.eq (formulaEqualCall formulaOne formulaOne) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall formulaOne) (labelCodeTerm 1)) := by
    by_equation 9 .formulaOne at0 at0
  have eq : R mode H (.eq (formulaEqualCall formulaOne formulaOne)
      (verdictAndCall (labelEqualCall (labelCodeTerm 1) (formulaTagCall formulaOne))
        verdictTrue)) := by
    by_equation 14 .formulaOne at0 (at1 formulaOne)
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 1)) (.eqRefl _))

private theorem formulaTensorRefl (a : Expr V .formula) (b : Expr V .formula)
    (ih0 : R mode H (.eq (formulaEqualCall a a) verdictTrue))
    (ih1 : R mode H (.eq (formulaEqualCall b b) verdictTrue)) :
    R mode H (.eq (formulaEqualCall (formulaTensor a b) (formulaTensor a b)) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall (formulaTensor a b)) (labelCodeTerm 2)) := by
    by_equation 9 .formulaTensor (at2 a b) at0
  have eq : R mode H (.eq (formulaEqualCall (formulaTensor a b) (formulaTensor a b))
      (verdictAndCall (labelEqualCall (labelCodeTerm 2) (formulaTagCall (formulaTensor a b)))
        (verdictAndCall (formulaEqualCall a (formulaLeftCall (formulaTensor a b)))
          (formulaEqualCall b (formulaRightCall (formulaTensor a b)))))) := by
    by_equation 14 .formulaTensor (at2 a b) (at1 (formulaTensor a b))
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 2))
    (andTrue (formulaCompare ?_ ih0) (formulaCompare ?_ ih1)))
  next => by_equation 11 .formulaTensor (at2 a b) at0
  next => by_equation 12 .formulaTensor (at2 a b) at0

private theorem formulaLolliRefl (a : Expr V .formula) (b : Expr V .formula)
    (ih0 : R mode H (.eq (formulaEqualCall a a) verdictTrue))
    (ih1 : R mode H (.eq (formulaEqualCall b b) verdictTrue)) :
    R mode H (.eq (formulaEqualCall (formulaLolli a b) (formulaLolli a b)) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall (formulaLolli a b)) (labelCodeTerm 3)) := by
    by_equation 9 .formulaLolli (at2 a b) at0
  have eq : R mode H (.eq (formulaEqualCall (formulaLolli a b) (formulaLolli a b))
      (verdictAndCall (labelEqualCall (labelCodeTerm 3) (formulaTagCall (formulaLolli a b)))
        (verdictAndCall (formulaEqualCall a (formulaLeftCall (formulaLolli a b)))
          (formulaEqualCall b (formulaRightCall (formulaLolli a b)))))) := by
    by_equation 14 .formulaLolli (at2 a b) (at1 (formulaLolli a b))
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 3))
    (andTrue (formulaCompare ?_ ih0) (formulaCompare ?_ ih1)))
  next => by_equation 11 .formulaLolli (at2 a b) at0
  next => by_equation 12 .formulaLolli (at2 a b) at0

private theorem formulaConjRefl (a : Expr V .formula) (b : Expr V .formula)
    (ih0 : R mode H (.eq (formulaEqualCall a a) verdictTrue))
    (ih1 : R mode H (.eq (formulaEqualCall b b) verdictTrue)) :
    R mode H (.eq (formulaEqualCall (formulaConj a b) (formulaConj a b)) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall (formulaConj a b)) (labelCodeTerm 4)) := by
    by_equation 9 .formulaConj (at2 a b) at0
  have eq : R mode H (.eq (formulaEqualCall (formulaConj a b) (formulaConj a b))
      (verdictAndCall (labelEqualCall (labelCodeTerm 4) (formulaTagCall (formulaConj a b)))
        (verdictAndCall (formulaEqualCall a (formulaLeftCall (formulaConj a b)))
          (formulaEqualCall b (formulaRightCall (formulaConj a b)))))) := by
    by_equation 14 .formulaConj (at2 a b) (at1 (formulaConj a b))
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 4))
    (andTrue (formulaCompare ?_ ih0) (formulaCompare ?_ ih1)))
  next => by_equation 11 .formulaConj (at2 a b) at0
  next => by_equation 12 .formulaConj (at2 a b) at0

private theorem formulaPlusRefl (a : Expr V .formula) (b : Expr V .formula)
    (ih0 : R mode H (.eq (formulaEqualCall a a) verdictTrue))
    (ih1 : R mode H (.eq (formulaEqualCall b b) verdictTrue)) :
    R mode H (.eq (formulaEqualCall (formulaPlus a b) (formulaPlus a b)) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall (formulaPlus a b)) (labelCodeTerm 5)) := by
    by_equation 9 .formulaPlus (at2 a b) at0
  have eq : R mode H (.eq (formulaEqualCall (formulaPlus a b) (formulaPlus a b))
      (verdictAndCall (labelEqualCall (labelCodeTerm 5) (formulaTagCall (formulaPlus a b)))
        (verdictAndCall (formulaEqualCall a (formulaLeftCall (formulaPlus a b)))
          (formulaEqualCall b (formulaRightCall (formulaPlus a b)))))) := by
    by_equation 14 .formulaPlus (at2 a b) (at1 (formulaPlus a b))
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 5))
    (andTrue (formulaCompare ?_ ih0) (formulaCompare ?_ ih1)))
  next => by_equation 11 .formulaPlus (at2 a b) at0
  next => by_equation 12 .formulaPlus (at2 a b) at0

private theorem formulaTopRefl :
    R mode H (.eq (formulaEqualCall formulaTop formulaTop) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall formulaTop) (labelCodeTerm 6)) := by
    by_equation 9 .formulaTop at0 at0
  have eq : R mode H (.eq (formulaEqualCall formulaTop formulaTop)
      (verdictAndCall (labelEqualCall (labelCodeTerm 6) (formulaTagCall formulaTop))
        verdictTrue)) := by
    by_equation 14 .formulaTop at0 (at1 formulaTop)
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 6)) (.eqRefl _))

private theorem formulaZeroRefl :
    R mode H (.eq (formulaEqualCall formulaZero formulaZero) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall formulaZero) (labelCodeTerm 7)) := by
    by_equation 9 .formulaZero at0 at0
  have eq : R mode H (.eq (formulaEqualCall formulaZero formulaZero)
      (verdictAndCall (labelEqualCall (labelCodeTerm 7) (formulaTagCall formulaZero))
        verdictTrue)) := by
    by_equation 14 .formulaZero at0 (at1 formulaZero)
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 7)) (.eqRefl _))

private theorem formulaBangRefl (a : Expr V .formula)
    (ih0 : R mode H (.eq (formulaEqualCall a a) verdictTrue)) :
    R mode H (.eq (formulaEqualCall (formulaBang a) (formulaBang a)) verdictTrue) := by
  have tag : R mode H (.eq (formulaTagCall (formulaBang a)) (labelCodeTerm 8)) := by
    by_equation 9 .formulaBang (at1 a) at0
  have eq : R mode H (.eq (formulaEqualCall (formulaBang a) (formulaBang a))
      (verdictAndCall (labelEqualCall (labelCodeTerm 8) (formulaTagCall (formulaBang a)))
        (formulaEqualCall a (formulaBodyCall (formulaBang a))))) := by
    by_equation 14 .formulaBang (at1 a) (at1 (formulaBang a))
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 8))
    (formulaCompare ?_ ih0))
  next => by_equation 13 .formulaBang (at1 a) at0

private theorem modeFullRefl :
    R mode H (.eq (modeEqualCall modeFull modeFull) verdictTrue) := by
  have tag : R mode H (.eq (modeTagCall modeFull) (labelCodeTerm 0)) := by
    by_equation 7 .modeFull at0 at0
  have eq : R mode H (.eq (modeEqualCall modeFull modeFull)
      (labelEqualCall (labelCodeTerm 0) (modeTagCall modeFull))) := by
    by_equation 8 .modeFull at0 (at1 modeFull)
  refine eq.eqTrans (labelCompare tag (tagRefl 0))

private theorem modeFreeRefl :
    R mode H (.eq (modeEqualCall modeFree modeFree) verdictTrue) := by
  have tag : R mode H (.eq (modeTagCall modeFree) (labelCodeTerm 1)) := by
    by_equation 7 .modeFree at0 at0
  have eq : R mode H (.eq (modeEqualCall modeFree modeFree)
      (labelEqualCall (labelCodeTerm 1) (modeTagCall modeFree))) := by
    by_equation 8 .modeFree at0 (at1 modeFree)
  refine eq.eqTrans (labelCompare tag (tagRefl 1))

private theorem contextNilRefl :
    R mode H (.eq (contextEqualCall nil nil) verdictTrue) := by
  have tag : R mode H (.eq (contextTagCall nil) (labelCodeTerm 0)) := by
    by_equation 15 .contextNil at0 at0
  have eq : R mode H (.eq (contextEqualCall nil nil)
      (labelEqualCall (labelCodeTerm 0) (contextTagCall nil))) := by
    by_equation 18 .contextNil at0 (at1 nil)
  refine eq.eqTrans (labelCompare tag (tagRefl 0))

private theorem contextConsRefl (a : Expr V .formula) (b : Expr V .context)
    (ih0 : R mode H (.eq (formulaEqualCall a a) verdictTrue))
    (ih1 : R mode H (.eq (contextEqualCall b b) verdictTrue)) :
    R mode H (.eq (contextEqualCall (cons a b) (cons a b)) verdictTrue) := by
  have tag : R mode H (.eq (contextTagCall (cons a b)) (labelCodeTerm 1)) := by
    by_equation 15 .contextCons (at2 a b) at0
  have eq : R mode H (.eq (contextEqualCall (cons a b) (cons a b))
      (verdictAndCall (labelEqualCall (labelCodeTerm 1) (contextTagCall (cons a b)))
        (verdictAndCall (formulaEqualCall a (contextHeadCall (cons a b)))
          (contextEqualCall b (contextTailCall (cons a b)))))) := by
    by_equation 18 .contextCons (at2 a b) (at1 (cons a b))
  refine eq.eqTrans (andTrue (labelCompare tag (tagRefl 1))
    (andTrue (formulaCompare ?_ ih0) (contextCompare ?_ ih1)))
  next => by_equation 16 .contextCons (at2 a b) at0
  next => by_equation 17 .contextCons (at2 a b) at0

/-- Simultaneous reflexivity. The atom case needs the label hypothesis,
and the cons case needs both the formula and the context hypotheses. -/
def reflexive {U : List SortCode} : {s : SortCode} -> Expr U s -> Form signature U
  | .label, x => .eq (labelEqualCall x x) verdictTrue
  | .formula, x => .eq (formulaEqualCall x x) verdictTrue
  | .context, x => .eq (contextEqualCall x x) verdictTrue
  | .mode, x => .eq (modeEqualCall x x) verdictTrue
  | _, _ => .imp .false .false

def comparisonMotive (V : List SortCode) (s : SortCode) : Form signature (s :: V) :=
  reflexive (.var (.head s))

private theorem adjust {A B : Form signature V} (h : R mode H A) (e : A = B) :
    R mode H B := by rw [<- e]; exact h

local macro "same_test" : tactic =>
  `(tactic| (refine sameEquality ?_ ?_ <;> fields_eq))

local macro "open_case" : tactic =>
  `(tactic| repeat' first
      | refine JointDerives.allIntro _ _ ?_
      | refine JointDerives.impIntro ?_)

private theorem comparisonCases (c : Constructor) :
    R mode H (Form.inductionCase description (comparisonMotive V) c) := by
  cases c with
  | labelZero =>
      refine adjust zeroRefl ?_
      same_test
  | labelSucc =>
      open_case
      refine adjust (succRefl (.var (.head SortCode.label)) ?_) ?_
      next => refine adjust (.hyp (.head _)) ?_; same_test
      same_test
  | formulaAtom =>
      open_case
      refine adjust (formulaAtomRefl (.var (.head SortCode.label)) ?_) ?_
      next => refine adjust (.hyp (.head _)) ?_; same_test
      same_test
  | formulaOne =>
      refine adjust formulaOneRefl ?_
      same_test
  | formulaTensor =>
      open_case
      refine adjust (formulaTensorRefl (.var (.head SortCode.formula))
        (.var (.tail SortCode.formula (.head SortCode.formula))) ?_ ?_) ?_
      next => refine adjust (.hyp (.tail _ (.head _))) ?_; same_test
      next => refine adjust (.hyp (.head _)) ?_; same_test
      same_test
  | formulaLolli =>
      open_case
      refine adjust (formulaLolliRefl (.var (.head SortCode.formula))
        (.var (.tail SortCode.formula (.head SortCode.formula))) ?_ ?_) ?_
      next => refine adjust (.hyp (.tail _ (.head _))) ?_; same_test
      next => refine adjust (.hyp (.head _)) ?_; same_test
      same_test
  | formulaConj =>
      open_case
      refine adjust (formulaConjRefl (.var (.head SortCode.formula))
        (.var (.tail SortCode.formula (.head SortCode.formula))) ?_ ?_) ?_
      next => refine adjust (.hyp (.tail _ (.head _))) ?_; same_test
      next => refine adjust (.hyp (.head _)) ?_; same_test
      same_test
  | formulaPlus =>
      open_case
      refine adjust (formulaPlusRefl (.var (.head SortCode.formula))
        (.var (.tail SortCode.formula (.head SortCode.formula))) ?_ ?_) ?_
      next => refine adjust (.hyp (.tail _ (.head _))) ?_; same_test
      next => refine adjust (.hyp (.head _)) ?_; same_test
      same_test
  | formulaTop =>
      refine adjust formulaTopRefl ?_
      same_test
  | formulaZero =>
      refine adjust formulaZeroRefl ?_
      same_test
  | formulaBang =>
      open_case
      refine adjust (formulaBangRefl (.var (.head SortCode.formula)) ?_) ?_
      next => refine adjust (.hyp (.head _)) ?_; same_test
      same_test
  | modeFull =>
      refine adjust modeFullRefl ?_
      same_test
  | modeFree =>
      refine adjust modeFreeRefl ?_
      same_test
  | contextNil =>
      refine adjust contextNilRefl ?_
      same_test
  | contextCons =>
      open_case
      refine adjust (contextConsRefl (.var (.head SortCode.formula))
        (.var (.tail SortCode.formula (.head SortCode.context))) ?_ ?_) ?_
      next => refine adjust (.hyp (.tail _ (.head _))) ?_; same_test
      next => refine adjust (.hyp (.head _)) ?_; same_test
      same_test
  | verdictTrue | verdictFalse | witnessKeep | witnessTrans | witnessSwap | witnessEmpty
  | proofIdentity | proofExchange | proofTensorRight | proofMalformed =>
      open_case
      exact .hyp (.head _)

theorem comparisonRefl {s : SortCode} (x : Expr V s) :
    R mode H (reflexive x) := by
  have all : R mode H (.all s (comparisonMotive V s)) :=
    .induct (comparisonMotive V) comparisonCases s
  refine adjust (.allElim _ x all) ?_
  cases s <;> first | rfl | same_test

private def addMotive (V : List SortCode) : (s : SortCode) -> Form signature (s :: V)
  | .label =>
    let n : Expr (.label :: V) .label := .var (.head SortCode.label)
    .eq (labelAddCall n labelZero) n
  | _ => .imp .false .false

private theorem succCongr {x y : Expr V .label} (e : R mode H (.eq x y)) :
    R mode H (.eq (labelSucc x) (labelSucc y)) := by
  refine adjust (JointDerives.eqCongr (labelSucc (.var (.head SortCode.label))) e) ?_
  same_test

private theorem addCases (c : Constructor) :
    R mode H (Form.inductionCase description (addMotive V) c) := by
  cases c with
  | labelZero =>
      have e : R mode H (.eq (labelAddCall labelZero labelZero) labelZero) := by
        by_equation 5 .labelZero at0 (at1 labelZero)
      refine adjust e ?_
      same_test
  | labelSucc =>
      open_case
      let x : Expr (.label :: V) .label := .var (.head SortCode.label)
      suffices step : forall {U : List SortCode} {G : List (Form signature U)}
          (a : Expr U .label), R mode G (.eq (labelAddCall a labelZero) a) ->
          R mode G (.eq (labelAddCall (labelSucc a) labelZero) (labelSucc a)) by
        refine adjust (step x ?_) ?_
        next => refine adjust (.hyp (.head _)) ?_; same_test
        same_test
      intro U G a ih
      have eq : R mode G (.eq (labelAddCall (labelSucc a) labelZero)
          (labelSucc (labelAddCall a labelZero))) := by
        by_equation 5 .labelSucc (at1 a) (at1 labelZero)
      exact eq.eqTrans (succCongr ih)
  | _ => open_case; exact .hyp (.head _)

theorem labelAddZero (a : Expr V .label) :
    R mode H (.eq (labelAddCall a labelZero) a) := by
  refine adjust (.allElim _ a (.induct (addMotive V) addCases .label)) ?_
  same_test

theorem atMostIntro {small large : Expr V .label} (extra : Expr V .label)
    (h : R mode H (.eq large (labelAddCall small extra))) :
    R mode H (atMost small large) := by
  refine .exIntro _ extra (adjust h ?_)
  symm
  same_test

private theorem underSlack (b : Expr V .label) (p : Expr V .proof) :
    Term.subst (Sub.lift SortCode.label (Sub.head SortCode.proof p))
      (Term.rename (Ren.weaken SortCode.label) (Term.rename (Ren.weaken SortCode.proof) b)) =
      Term.rename (Ren.weaken SortCode.label) b := by
  rw [Term.subst_lift_weaken]
  exact congrArg (Term.rename (Ren.weaken SortCode.label)) (Term.open_weaken _ p b)

theorem boundIntro {m : Expr V .mode} {g : Expr V .context} {a : Expr V .formula}
    {n : Expr V .label} (p : Expr V .proof)
    (ok : R mode H (valid m g a p)) (h : R mode H (atMost (proofHeightCall p) n)) :
    R mode H (bound m n g a) := by
  refine .exIntro _ p (adjust (.conjIntro ok h) ?_)
  symm
  refine congr (congrArg Form.conj ?_) ?_
  next =>
    refine congr (congrArg Form.conj ?_) (congr (congrArg Form.conj ?_)
      (congr (congrArg Form.conj ?_) ?_)) <;> same_test
  next =>
    refine congrArg (Form.ex SortCode.label) ?_
    refine sameEquality (underSlack n p) ?_
    fields_eq

theorem exactBound {m : Expr V .mode} {g : Expr V .context} {a : Expr V .formula}
    {n : Expr V .label} (p : Expr V .proof)
    (ok : R mode H (valid m g a p)) (h : R mode H (heightAt p n)) :
    R mode H (bound m n g a) :=
  boundIntro p ok (atMostIntro labelZero
    ((JointDerives.eqSymm h).eqTrans (JointDerives.eqSymm (labelAddZero _))))

theorem identityValid (m : Expr V .mode) (a : Expr V .formula) :
    R mode H (valid m (cons a nil) a (proofIdentity m (cons a nil) a)) := by
  refine .conjIntro ((proofCheckIdentity_equation _ _ _).eqTrans
    (comparisonRefl (cons a nil))) (.conjIntro ?_ (.conjIntro ?_ ?_))
  next => by_equation 23 .proofIdentity (at3 m (cons a nil) a) at0
  next => by_equation 24 .proofIdentity (at3 m (cons a nil) a) at0
  next => by_equation 25 .proofIdentity (at3 m (cons a nil) a) at0

theorem identityBound (m : Expr V .mode) (a : Expr V .formula) :
    R mode H (bound m (labelSucc labelZero) (cons a nil) a) :=
  exactBound _ (identityValid m a) (proofHeightIdentity_equation _ _ _)

private theorem modeCompare {x y : Expr V .mode}
    (eq : R mode H (.eq x y)) :
    R mode H (.eq (modeEqualCall y x) verdictTrue) := by
  refine rightComparison modeEqualCall
    (modeEqualCall (Term.rename (Ren.weaken SortCode.mode) y)
      (.var (.head SortCode.mode))) ?_ eq (comparisonRefl y)
  intro t
  fields_eq

private theorem formulaTensorCongr {x y z w : Expr V .formula}
    (l : R mode H (.eq x y)) (r : R mode H (.eq z w)) :
    R mode H (.eq (formulaTensor x z) (formulaTensor y w)) := by
  refine JointDerives.eqTrans (middle := formulaTensor y z) ?_ ?_
  next =>
    refine adjust (JointDerives.eqCongr (formulaTensor (.var (.head SortCode.formula))
      (Term.rename (Ren.weaken SortCode.formula) z)) l) ?_
    same_test
  next =>
    refine adjust (JointDerives.eqCongr (formulaTensor
      (Term.rename (Ren.weaken SortCode.formula) y) (.var (.head SortCode.formula))) r) ?_
    same_test

private theorem contextAppendCallCongr {x y z w : Expr V .context}
    (l : R mode H (.eq x y)) (r : R mode H (.eq z w)) :
    R mode H (.eq (contextAppendCall x z) (contextAppendCall y w)) := by
  refine JointDerives.eqTrans (middle := contextAppendCall y z) ?_ ?_
  next =>
    refine adjust (JointDerives.eqCongr (contextAppendCall (.var (.head SortCode.context))
      (Term.rename (Ren.weaken SortCode.context) z)) l) ?_
    same_test
  next =>
    refine adjust (JointDerives.eqCongr (contextAppendCall
      (Term.rename (Ren.weaken SortCode.context) y) (.var (.head SortCode.context))) r) ?_
    same_test

private theorem labelMaxCallCongr {x y z w : Expr V .label}
    (l : R mode H (.eq x y)) (r : R mode H (.eq z w)) :
    R mode H (.eq (labelMaxCall x z) (labelMaxCall y w)) := by
  refine JointDerives.eqTrans (middle := labelMaxCall y z) ?_ ?_
  next =>
    refine adjust (JointDerives.eqCongr (labelMaxCall (.var (.head SortCode.label))
      (Term.rename (Ren.weaken SortCode.label) z)) l) ?_
    same_test
  next =>
    refine adjust (JointDerives.eqCongr (labelMaxCall
      (Term.rename (Ren.weaken SortCode.label) y) (.var (.head SortCode.label))) r) ?_
    same_test

variable {m : Expr V .mode} {g d : Expr V .context} {a b : Expr V .formula}
  {l r : Expr V .proof}

theorem tensorValid (left : R mode H (valid m g a l)) (right : R mode H (valid m d b r)) :
    R mode H (valid m (contextAppendCall g d) (formulaTensor a b)
      (proofTensorRight m (contextAppendCall g d) (formulaTensor a b) l r)) := by
  have lm := left.conjElimRight
  have rm := right.conjElimRight
  have lc := lm.conjElimRight
  have rc := rm.conjElimRight
  have formula := formulaTensorCongr lc.conjElimRight rc.conjElimRight
  have context := contextAppendCallCongr lc.conjElimLeft rc.conjElimLeft
  let fields := at5 (P := fun i => Term signature V (constructorFields .proofTensorRight)[i])
    m (contextAppendCall g d) (formulaTensor a b) l r
  refine .conjIntro ((proofCheckTensor_equation _ _ _ _ _).eqTrans ?_)
    (.conjIntro ?_ (.conjIntro ?_ ?_))
  next =>
    exact andTrue left.conjElimLeft (andTrue right.conjElimLeft
      (andTrue (modeCompare lm.conjElimLeft) (andTrue (modeCompare rm.conjElimLeft)
        (andTrue (formulaCompare formula (comparisonRefl (formulaTensor a b)))
          (contextCompare context (comparisonRefl (contextAppendCall g d)))))))
  next => by_equation 23 .proofTensorRight fields at0
  next => by_equation 24 .proofTensorRight fields at0
  next => by_equation 25 .proofTensorRight fields at0

/-- The premises supply the actual proof witnesses and exact child heights.
Both children have the same mode. Their contexts concatenate in order. -/
theorem tensorBound {i j : Expr V .label}
    (left : R mode H (valid m g a l)) (right : R mode H (valid m d b r))
    (hl : R mode H (heightAt l i)) (hr : R mode H (heightAt r j)) :
    R mode H (bound m (labelSucc (labelMaxCall i j))
      (contextAppendCall g d) (formulaTensor a b)) :=
  exactBound _ (tensorValid left right)
    ((proofHeightTensor_equation _ _ _ _ _).eqTrans (succCongr (labelMaxCallCongr hl hr)))

private def verdictMotive (V : List SortCode) : (s : SortCode) -> Form signature (s :: V)
  | .verdict =>
    let v : Expr (.verdict :: V) .verdict := .var (.head SortCode.verdict)
    .disj (.eq v verdictTrue) (.eq v verdictFalse)
  | _ => .imp .false .false

private theorem verdictCases (c : Constructor) :
    R mode H (Form.inductionCase description (verdictMotive V) c) := by
  cases c with
  | verdictTrue =>
      refine .disjIntroLeft (adjust (.eqRefl verdictTrue) ?_)
      same_test
  | verdictFalse =>
      refine .disjIntroRight (adjust (.eqRefl verdictFalse) ?_)
      same_test
  | _ => open_case; exact .hyp (.head _)

private theorem verdictSplit (v : Expr V .verdict) :
    R mode H (.disj (.eq v verdictTrue) (.eq v verdictFalse)) := by
  refine adjust (.allElim _ v (.induct (verdictMotive V) verdictCases .verdict)) ?_
  refine congr (congrArg Form.disj ?_) ?_ <;> same_test

private theorem andCongr {x y : Expr V .verdict} (z : Expr V .verdict)
    (h : R mode H (.eq x y)) :
    R mode H (.eq (verdictAndCall x z) (verdictAndCall y z)) := by
  refine adjust (JointDerives.eqCongr (verdictAndCall (.var (.head SortCode.verdict))
    (Term.rename (Ren.weaken SortCode.verdict) z)) h) ?_
  same_test

private theorem impossibleVerdict (e : R mode H (.eq verdictFalse verdictTrue)) :
    R mode H .false :=
  .constructorClash .verdictFalse .verdictTrue (by intro h; cases h) rfl at0 at0 e

private theorem andInvert {x y : Expr V .verdict}
    (h : R mode H (.eq (verdictAndCall x y) verdictTrue)) :
    R mode H (.conj (.eq x verdictTrue) (.eq y verdictTrue)) := by
  refine .disjElim (verdictSplit x) (.conjIntro (.hyp (.head _)) ?_) ?_
  next =>
    have eq : R mode H (.eq (verdictAndCall verdictTrue y) y) := by
      by_equation 1 .verdictTrue at0 (at1 y)
    exact ((andCongr y (.hyp (.head _))).eqTrans eq.weaken).eqSymm.eqTrans h.weaken
  next =>
    have eq : R mode H (.eq (verdictAndCall verdictFalse y) verdictFalse) := by
      by_equation 1 .verdictFalse at0 (at1 y)
    exact .falseElim (impossibleVerdict
      (((andCongr y (.hyp (.head _))).eqTrans eq.weaken).eqSymm.eqTrans h.weaken))

/-- A successful tensor check entails both child verdicts, even when the
displayed conclusion has no relation to the two child claims. -/
theorem tensorChildren (h : R mode H
    (.eq (proofCheckCall (proofTensorRight m g a l r)) verdictTrue)) :
    R mode H (.conj (.eq (proofCheckCall l) verdictTrue)
      (.eq (proofCheckCall r) verdictTrue)) := by
  have pair := andInvert ((proofCheckTensor_equation m g a l r).eqSymm.eqTrans h)
  exact .conjIntro pair.conjElimLeft (andInvert pair.conjElimRight).conjElimLeft

theorem malformedClash (h : R mode H
    (.eq (proofCheckCall (proofMalformed m g a)) verdictTrue)) : R mode H .false := by
  have eq : R mode H (.eq (proofCheckCall (proofMalformed m g a)) verdictFalse) := by
    by_equation 26 .proofMalformed (at3 m g a) at0
  exact impossibleVerdict (eq.eqSymm.eqTrans h)

end Logic.Reasoning.Specification.Propositional.ProofCheck
