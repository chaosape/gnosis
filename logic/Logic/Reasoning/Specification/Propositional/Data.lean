import Logic.Reasoning.Soundness

/-! Typed internal data for the propositional specification presentation.

This module is the data product of T01. It imports only the reasoning logic,
not the existing Lean specification logic. The signature contains mode
constructors, natural-number labels, every propositional formula
constructor and finite lists of formulas. `ZonedContext` keeps the linear
and reusable zones separate.
-/

namespace Logic.Reasoning.Specification.Propositional

open Logic.Reasoning

inductive ModeCode where
  | full
  | free
  deriving DecidableEq

/-- The internal propositional formula data. -/
inductive FormulaCode where
  | atom (label : Nat)
  | one
  | tensor (left right : FormulaCode)
  | lolli (domain codomain : FormulaCode)
  | conj (left right : FormulaCode)
  | plus (left right : FormulaCode)
  | top
  | zero
  | bang (body : FormulaCode)
  deriving DecidableEq

abbrev ContextCode := List FormulaCode

/-- The four sorts used by the internal presentation. -/
inductive DataSort where
  | mode
  | label
  | formula
  | context
  deriving DecidableEq

/-- Every internal data constructor has a unique explicit tag. -/
inductive Symbol where
  | modeFull
  | modeFree
  | labelZero
  | labelSucc
  | formulaAtom
  | formulaOne
  | formulaTensor
  | formulaLolli
  | formulaConj
  | formulaPlus
  | formulaTop
  | formulaZero
  | formulaBang
  | contextNil
  | contextCons
  deriving DecidableEq

def functionId : Symbol -> Nat
  | .modeFull => 0
  | .modeFree => 1
  | .labelZero => 2
  | .labelSucc => 3
  | .formulaAtom => 4
  | .formulaOne => 5
  | .formulaTensor => 6
  | .formulaLolli => 7
  | .formulaConj => 8
  | .formulaPlus => 9
  | .formulaTop => 10
  | .formulaZero => 11
  | .formulaBang => 12
  | .contextNil => 13
  | .contextCons => 14

theorem functionId_injective : forall {left right : Symbol},
    functionId left = functionId right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [functionId] at equal
  all_goals rfl

abbrev signature : Signature DataSort where
  Function := Symbol
  Relation := Empty
  functionId := functionId
  relationId := fun relation => nomatch relation
  functionArguments
    | .modeFull => []
    | .modeFree => []
    | .labelZero => []
    | .labelSucc => [.label]
    | .formulaAtom => [.label]
    | .formulaOne => []
    | .formulaTensor => [.formula, .formula]
    | .formulaLolli => [.formula, .formula]
    | .formulaConj => [.formula, .formula]
    | .formulaPlus => [.formula, .formula]
    | .formulaTop => []
    | .formulaZero => []
    | .formulaBang => [.formula]
    | .contextNil => []
    | .contextCons => [.formula, .context]
  functionResult
    | .modeFull => .mode
    | .modeFree => .mode
    | .labelZero => .label
    | .labelSucc => .label
    | .formulaAtom => .formula
    | .formulaOne => .formula
    | .formulaTensor => .formula
    | .formulaLolli => .formula
    | .formulaConj => .formula
    | .formulaPlus => .formula
    | .formulaTop => .formula
    | .formulaZero => .formula
    | .formulaBang => .formula
    | .contextNil => .context
    | .contextCons => .context
  relationArguments := fun relation => nomatch relation
  functionId_injective := functionId_injective
  relationId_injective := by
    intro relation left right
    cases relation

abbrev carrier : DataSort -> Type
  | .mode => ModeCode
  | .label => Nat
  | .formula => FormulaCode
  | .context => ContextCode

def oneWorld : KripkeFrame where
  World := Unit
  le := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial

/-- Interpretation in the intended semantic carrier. -/
def interpret (symbol : Symbol)
    (arguments : (index : Fin
      (signature.functionArguments symbol).length) ->
        carrier ((signature.functionArguments symbol)[index])) :
    carrier (signature.functionResult symbol) :=
  match symbol with
  | .modeFull => (ModeCode.full : ModeCode)
  | .modeFree => (ModeCode.free : ModeCode)
  | .labelZero => (0 : Nat)
  | .labelSucc => (Nat.succ (arguments (Fin.mk 0 (by decide))) : Nat)
  | .formulaAtom =>
      (FormulaCode.atom (arguments (Fin.mk 0 (by decide))) : FormulaCode)
  | .formulaOne => (FormulaCode.one : FormulaCode)
  | .formulaTensor =>
      (FormulaCode.tensor
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : FormulaCode)
  | .formulaLolli =>
      (FormulaCode.lolli
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : FormulaCode)
  | .formulaConj =>
      (FormulaCode.conj
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : FormulaCode)
  | .formulaPlus =>
      (FormulaCode.plus
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : FormulaCode)
  | .formulaTop => (FormulaCode.top : FormulaCode)
  | .formulaZero => (FormulaCode.zero : FormulaCode)
  | .formulaBang =>
      (FormulaCode.bang (arguments (Fin.mk 0 (by decide))) : FormulaCode)
  | .contextNil => ([] : ContextCode)
  | .contextCons =>
      (List.cons
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : ContextCode)

abbrev model : KripkeModel DataSort signature where
  frame := oneWorld
  Carrier := carrier
  functionInterpretation := fun symbol arguments => interpret symbol arguments
  relationInterpretation := fun relation => nomatch relation
  relation_monotone := by
    intro relation
    cases relation

def emptyEnvironment : Env model [] :=
  fun _ entry => nomatch entry

def fullModeTerm : Term signature [] .mode :=
  .apply (signature := signature) Symbol.modeFull
    (fun index => nomatch index)

def freeModeTerm : Term signature [] .mode :=
  .apply (signature := signature) Symbol.modeFree
    (fun index => nomatch index)

def quoteMode : ModeCode -> Term signature [] .mode
  | .full => fullModeTerm
  | .free => freeModeTerm

@[simp] theorem quoteMode_full : quoteMode .full = fullModeTerm := rfl

@[simp] theorem quoteMode_free : quoteMode .free = freeModeTerm := rfl

def labelZeroTerm : Term signature [] .label :=
  .apply (signature := signature) Symbol.labelZero
    (fun index => nomatch index)

def labelSuccTerm (previous : Term signature [] .label) :
    Term signature [] .label :=
  .apply (signature := signature) Symbol.labelSucc (fun index =>
    Fin.cases previous (fun remaining => nomatch remaining) index)

def quoteLabel : Nat -> Term signature [] .label
  | 0 => labelZeroTerm
  | n + 1 => labelSuccTerm (quoteLabel n)

@[simp] theorem quoteLabel_zero : quoteLabel 0 = labelZeroTerm := rfl

@[simp] theorem quoteLabel_succ (previous : Nat) :
    quoteLabel (Nat.succ previous) = labelSuccTerm (quoteLabel previous) := rfl

def formulaOneTerm : Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaOne
    (fun index => nomatch index)

def formulaTopTerm : Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaTop
    (fun index => nomatch index)

def formulaZeroTerm : Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaZero
    (fun index => nomatch index)

def formulaAtomTerm (label : Term signature [] .label) :
    Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaAtom (fun index =>
    Fin.cases label (fun remaining => nomatch remaining) index)

def formulaBangTerm (argument : Term signature [] .formula) :
    Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaBang (fun index =>
    Fin.cases argument (fun remaining => nomatch remaining) index)

def formulaTensorTerm (left right : Term signature [] .formula) :
    Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaTensor (fun index =>
    Fin.cases left (fun rest => Fin.cases right
      (fun impossible => nomatch impossible) rest) index)

def formulaLolliTerm (left right : Term signature [] .formula) :
    Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaLolli (fun index =>
    Fin.cases left (fun rest => Fin.cases right
      (fun impossible => nomatch impossible) rest) index)

def formulaConjTerm (left right : Term signature [] .formula) :
    Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaConj (fun index =>
    Fin.cases left (fun rest => Fin.cases right
      (fun impossible => nomatch impossible) rest) index)

def formulaPlusTerm (left right : Term signature [] .formula) :
    Term signature [] .formula :=
  .apply (signature := signature) Symbol.formulaPlus (fun index =>
    Fin.cases left (fun rest => Fin.cases right
      (fun impossible => nomatch impossible) rest) index)

def quoteFormula : FormulaCode -> Term signature [] .formula
  | .atom label => formulaAtomTerm (quoteLabel label)
  | .one => formulaOneTerm
  | .tensor left right =>
      formulaTensorTerm (quoteFormula left) (quoteFormula right)
  | .lolli domain codomain =>
      formulaLolliTerm (quoteFormula domain) (quoteFormula codomain)
  | .conj left right =>
      formulaConjTerm (quoteFormula left) (quoteFormula right)
  | .plus left right =>
      formulaPlusTerm (quoteFormula left) (quoteFormula right)
  | .top => formulaTopTerm
  | .zero => formulaZeroTerm
  | .bang body =>
      formulaBangTerm (quoteFormula body)

theorem quoteFormula_atom (label : Nat) :
    quoteFormula (.atom label) = formulaAtomTerm (quoteLabel label) := rfl

theorem quoteFormula_one : quoteFormula .one = formulaOneTerm := rfl

theorem quoteFormula_tensor (left right : FormulaCode) :
    quoteFormula (.tensor left right) =
      formulaTensorTerm (quoteFormula left) (quoteFormula right) := rfl

theorem quoteFormula_lolli (domain codomain : FormulaCode) :
    quoteFormula (.lolli domain codomain) =
      formulaLolliTerm (quoteFormula domain) (quoteFormula codomain) := rfl

theorem quoteFormula_conj (left right : FormulaCode) :
    quoteFormula (.conj left right) =
      formulaConjTerm (quoteFormula left) (quoteFormula right) := rfl

theorem quoteFormula_plus (left right : FormulaCode) :
    quoteFormula (.plus left right) =
      formulaPlusTerm (quoteFormula left) (quoteFormula right) := rfl

theorem quoteFormula_top : quoteFormula .top = formulaTopTerm := rfl

theorem quoteFormula_zero : quoteFormula .zero = formulaZeroTerm := rfl

theorem quoteFormula_bang (body : FormulaCode) :
    quoteFormula (.bang body) = formulaBangTerm (quoteFormula body) := rfl

def contextNilTerm : Term signature [] .context :=
  .apply (signature := signature) Symbol.contextNil
    (fun index => nomatch index)

def contextConsTerm (head : Term signature [] .formula)
    (tail : Term signature [] .context) : Term signature [] .context :=
  .apply (signature := signature) Symbol.contextCons (fun index =>
    Fin.cases head (fun rest => Fin.cases tail
      (fun impossible => nomatch impossible) rest) index)

def quoteContext : ContextCode -> Term signature [] .context
  | [] => contextNilTerm
  | formula :: rest =>
      contextConsTerm (quoteFormula formula) (quoteContext rest)

theorem quoteContext_nil : quoteContext [] = contextNilTerm := rfl

theorem quoteContext_cons (formula : FormulaCode) (rest : ContextCode) :
    quoteContext (formula :: rest) =
      contextConsTerm (quoteFormula formula) (quoteContext rest) := rfl

@[simp] theorem eval_labelZeroTerm :
    Term.eval emptyEnvironment labelZeroTerm = 0 := rfl

theorem eval_quoteMode : forall mode : ModeCode,
    Term.eval emptyEnvironment (quoteMode mode) = mode := by
  intro mode
  cases mode <;> rfl

theorem eval_quoteLabel : forall label : Nat,
    Term.eval emptyEnvironment (quoteLabel label) = label := by
  intro label
  induction label with
  | zero => exact eval_labelZeroTerm
  | succ previous induction =>
      simp [quoteLabel, labelSuccTerm, Term.eval, interpret, induction]

@[simp] theorem eval_formulaOneTerm :
    Term.eval emptyEnvironment formulaOneTerm = FormulaCode.one := rfl

@[simp] theorem eval_formulaTopTerm :
    Term.eval emptyEnvironment formulaTopTerm = FormulaCode.top := rfl

@[simp] theorem eval_formulaZeroTerm :
    Term.eval emptyEnvironment formulaZeroTerm = FormulaCode.zero := rfl

@[simp] theorem eval_contextNilTerm :
    Term.eval emptyEnvironment contextNilTerm = ([] : ContextCode) := rfl

theorem eval_quoteFormula : forall formula : FormulaCode,
    Term.eval emptyEnvironment (quoteFormula formula) = formula := by
  intro formula
  induction formula with
  | atom label =>
      simp [quoteFormula, formulaAtomTerm, Term.eval, interpret,
        eval_quoteLabel]
  | one => exact eval_formulaOneTerm
  | tensor left right leftInduction rightInduction =>
      simp [quoteFormula, formulaTensorTerm, Term.eval, interpret]
      exact And.intro leftInduction rightInduction
  | lolli domain codomain domainInduction codomainInduction =>
      simp [quoteFormula, formulaLolliTerm, Term.eval, interpret]
      exact And.intro domainInduction codomainInduction
  | conj left right leftInduction rightInduction =>
      simp [quoteFormula, formulaConjTerm, Term.eval, interpret]
      exact And.intro leftInduction rightInduction
  | plus left right leftInduction rightInduction =>
      simp [quoteFormula, formulaPlusTerm, Term.eval, interpret]
      exact And.intro leftInduction rightInduction
  | top => exact eval_formulaTopTerm
  | zero => exact eval_formulaZeroTerm
  | bang body induction =>
      simp [quoteFormula, formulaBangTerm, Term.eval, interpret, induction]

theorem eval_quoteContext : forall context : ContextCode,
    Term.eval emptyEnvironment (quoteContext context) = context := by
  intro context
  induction context with
  | nil => exact eval_contextNilTerm
  | cons formula rest restInduction =>
      simp [quoteContext, contextConsTerm, Term.eval, interpret,
        eval_quoteFormula]
      exact restInduction

theorem quoteMode_injective : Function.Injective quoteMode := by
  intro left right equal
  have evaluated := congrArg (Term.eval emptyEnvironment) equal
  rw [eval_quoteMode, eval_quoteMode] at evaluated
  exact evaluated

theorem quoteLabel_injective : Function.Injective quoteLabel := by
  intro left right equal
  have evaluated := congrArg (Term.eval emptyEnvironment) equal
  rw [eval_quoteLabel, eval_quoteLabel] at evaluated
  exact evaluated

theorem quoteFormula_injective : Function.Injective quoteFormula := by
  intro left right equal
  have evaluated := congrArg (Term.eval emptyEnvironment) equal
  rw [eval_quoteFormula, eval_quoteFormula] at evaluated
  exact evaluated

theorem quoteContext_injective : Function.Injective quoteContext := by
  intro left right equal
  have evaluated := congrArg (Term.eval emptyEnvironment) equal
  rw [eval_quoteContext, eval_quoteContext] at evaluated
  exact evaluated

theorem quoteMode_represents (mode : ModeCode) :
    exists term : Term signature [] .mode,
      term = quoteMode mode /\
        Term.eval emptyEnvironment term = mode :=
  Exists.intro (quoteMode mode)
    (And.intro rfl (eval_quoteMode mode))

theorem quoteLabel_represents (label : Nat) :
    exists term : Term signature [] .label,
      term = quoteLabel label /\
        Term.eval emptyEnvironment term = label :=
  Exists.intro (quoteLabel label)
    (And.intro rfl (eval_quoteLabel label))

theorem quoteFormula_represents (formula : FormulaCode) :
    exists term : Term signature [] .formula,
      term = quoteFormula formula /\
        Term.eval emptyEnvironment term = formula :=
  Exists.intro (quoteFormula formula)
    (And.intro rfl (eval_quoteFormula formula))

theorem quoteContext_represents (context : ContextCode) :
    exists term : Term signature [] .context,
      term = quoteContext context /\
        Term.eval emptyEnvironment term = context :=
  Exists.intro (quoteContext context)
    (And.intro rfl (eval_quoteContext context))

/-- Every value in each intended R carrier has a closed term which evaluates
to it. The inductive formula and list types contain no malformed codes. -/
theorem every_carrier_value_represented :
    (forall mode : ModeCode, exists term : Term signature [] .mode,
      Term.eval emptyEnvironment term = mode) /\
    (forall label : Nat, exists term : Term signature [] .label,
      Term.eval emptyEnvironment term = label) /\
    (forall formula : FormulaCode, exists term : Term signature [] .formula,
      Term.eval emptyEnvironment term = formula) /\
    (forall context : ContextCode, exists term : Term signature [] .context,
      Term.eval emptyEnvironment term = context) := by
  exact And.intro
    (fun mode => Exists.intro (quoteMode mode) (eval_quoteMode mode))
    (And.intro
      (fun label => Exists.intro (quoteLabel label) (eval_quoteLabel label))
      (And.intro
        (fun formula => Exists.intro (quoteFormula formula)
          (eval_quoteFormula formula))
        (fun context => Exists.intro (quoteContext context)
          (eval_quoteContext context))))

/-- Surface append on formula lists. -/
def appendContext (left right : ContextCode) : ContextCode := left ++ right

/-- Surface length on formula lists. -/
def contextLength (context : ContextCode) : Nat := context.length

/-- Membership used by the propositional definitions. -/
inductive Occurs (formula : FormulaCode) : ContextCode -> Prop where
  | here {tail : ContextCode} : Occurs formula (formula :: tail)
  | there {head : FormulaCode} {tail : ContextCode} :
      Occurs formula tail -> Occurs formula (head :: tail)

/-- Recognise an outer bang and return its body. -/
def outerBang : FormulaCode -> Option FormulaCode
  | .bang body => some body
  | _ => none

/-- A context is reusable when every member has an outer bang. -/
def Reusable (context : ContextCode) : Prop :=
  forall formula, Occurs formula context ->
    exists body, formula = FormulaCode.bang body

def checkOuterBang (formula : FormulaCode) : Bool :=
  match outerBang formula with
  | some _ => true
  | none => false

def checkReusable : ContextCode -> Bool
  | [] => true
  | formula :: rest =>
      checkOuterBang formula && checkReusable rest

theorem checkOuterBang_eq_true_iff (formula : FormulaCode) :
    checkOuterBang formula = true <->
      exists body, formula = FormulaCode.bang body := by
  cases formula <;>
    simp [checkOuterBang, outerBang]

theorem checkReusable_eq_true_iff (context : ContextCode) :
    checkReusable context = true <-> Reusable context := by
  induction context with
  | nil =>
      constructor
      case mp =>
        intro _ formula member
        cases member
      case mpr =>
        intro _
        rfl
  | cons formula rest induction =>
      rw [checkReusable]
      simp only [Bool.and_eq_true]
      constructor
      case mp =>
        intro facts current member
        cases member with
        | here =>
            exact (checkOuterBang_eq_true_iff formula).mp facts.1
        | there memberTail =>
            exact (induction.mp facts.2) current memberTail
      case mpr =>
        intro reusable
        exact And.intro
          ((checkOuterBang_eq_true_iff formula).mpr
            (reusable formula .here)
          )
          (induction.mpr (by
            intro current member
            exact reusable current (.there member)))

/-- The linear and reusable zones remain explicitly separate. `D` is the
`reusable` field; no theorem installs it as a hidden assumption. -/
structure ZonedContext where
  linear : ContextCode
  reusable : ContextCode

def ZonedContext.RespectsReuse (zones : ZonedContext) : Prop :=
  Reusable zones.reusable

def atomP : FormulaCode := FormulaCode.atom 0

def atomPP : FormulaCode := FormulaCode.tensor atomP atomP

def bangP : FormulaCode := FormulaCode.bang atomP

def bangTensored : FormulaCode :=
  FormulaCode.tensor bangP bangP

def oneConjP : FormulaCode :=
  FormulaCode.conj FormulaCode.one atomP

theorem reusable_classification :
    checkReusable [atomP, atomP] = false /\
      checkReusable [atomPP] = false /\
      checkReusable [bangP, bangP] = true /\
      checkReusable [bangTensored] = false /\
      checkReusable [oneConjP] = false := by
  simp [checkReusable, checkOuterBang, outerBang,
    atomP, atomPP, bangP, bangTensored, oneConjP]

theorem reusable_contexts_eq_true_iff :
    (checkReusable [atomP, atomP] = true <-> Reusable [atomP, atomP]) /\
      (checkReusable [atomPP] = true <-> Reusable [atomPP]) /\
      (checkReusable [bangP, bangP] = true <-> Reusable [bangP, bangP]) /\
      (checkReusable [bangTensored] = true <-> Reusable [bangTensored]) /\
      (checkReusable [oneConjP] = true <-> Reusable [oneConjP]) :=
  And.intro (checkReusable_eq_true_iff _)
    (And.intro (checkReusable_eq_true_iff _)
      (And.intro (checkReusable_eq_true_iff _)
        (And.intro (checkReusable_eq_true_iff _)
          (checkReusable_eq_true_iff _))))

theorem context_operations_checked :
    appendContext [atomP] [bangP] = [atomP, bangP] /\
      contextLength [atomP, bangP] = 2 /\
      Occurs bangP [atomP, bangP] /\
      Not (Occurs FormulaCode.one [atomP, bangP]) := by
  exact And.intro rfl
    (And.intro rfl
      (And.intro (Occurs.there (head := atomP) Occurs.here) (by
        intro found
        cases found with
        | there tailMember =>
            cases tailMember with
            | there impossible => cases impossible)))

end Logic.Reasoning.Specification.Propositional
