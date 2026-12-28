import Logic.Reasoning.Soundness

/-! One concrete model for the combined data vocabulary used by the
reasoning-logic trials. The signature contains natural numbers, lists, their
constructors, and the checked recursive operations addition, append, length,
maximum and maximum-combination. The carriers are ordinary natural numbers
and lists of natural numbers.

The module proves evaluation agreement for quotation of arbitrary natural
numbers and lists, checks closed evaluations, and preserves consistency for
ordinary R in the extended signature.
-/

namespace Logic.Reasoning.DataModelTrial

open Logic.Reasoning

/-- Two generated-data sorts occur in the combined trial. -/
inductive ValueSort where
  | number
  | list
  deriving DecidableEq

/-- Constructor and recursive-operation symbols used together. -/
inductive Symbol where
  | natZero
  | natSucc
  | listNil
  | listCons
  | addition
  | append
  | length
  | maxCombine
  | maximum
  deriving DecidableEq

def functionId : Symbol -> Nat
  | .natZero => 0
  | .natSucc => 1
  | .listNil => 2
  | .listCons => 3
  | .addition => 4
  | .append => 5
  | .length => 6
  | .maxCombine => 7
  | .maximum => 8

theorem functionId_injective : forall {left right : Symbol},
    functionId left = functionId right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [functionId] at equal
  all_goals rfl

abbrev signature : Signature ValueSort where
  Function := Symbol
  Relation := Empty
  functionId := functionId
  relationId := fun relation => nomatch relation
  functionArguments
    | .natZero => []
    | .natSucc => [.number]
    | .listNil => []
    | .listCons => [.number, .list]
    | .addition => [.number, .number]
    | .append => [.list, .list]
    | .length => [.list]
    | .maxCombine => [.number, .number]
    | .maximum => [.list]
  functionResult
    | .natZero => .number
    | .natSucc => .number
    | .listNil => .list
    | .listCons => .list
    | .addition => .number
    | .append => .list
    | .length => .number
    | .maxCombine => .number
    | .maximum => .number
  relationArguments := fun relation => nomatch relation
  functionId_injective := functionId_injective
  relationId_injective := by
    intro relation left right
    cases relation

/-- Carrier of the combined model. -/
abbrev carrier : ValueSort -> Type
  | .number => Nat
  | .list => List Nat

/-- Recursive maximum used to interpret the list-to-number operation. -/
def maximumValues : List Nat -> Nat
  | [] => 0
  | head :: tail => Nat.max head (maximumValues tail)

def oneWorld : KripkeFrame where
  World := Unit
  le := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial

/-- Interpretation of every constructor and recursive operation on the
intended mathematical carriers. -/
def interpret (symbol : Symbol)
    (arguments : (index : Fin
      (signature.functionArguments symbol).length) ->
        carrier ((signature.functionArguments symbol)[index])) :
    carrier (signature.functionResult symbol) :=
  match symbol with
  | .natZero => (0 : carrier .number)
  | .natSucc =>
      (Nat.succ (arguments (Fin.mk 0 (by decide))) : Nat)
  | .listNil => ([] : List Nat)
  | .listCons =>
      (List.cons
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : List Nat)
  | .addition =>
      (Nat.add
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : Nat)
  | .append =>
      (List.append
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : List Nat)
  | .length => (List.length (arguments (Fin.mk 0 (by decide))) : Nat)
  | .maxCombine =>
      (Nat.max
        (arguments (Fin.mk 0 (by decide)))
        (arguments (Fin.mk 1 (by decide))) : Nat)
  | .maximum => (maximumValues (arguments (Fin.mk 0 (by decide))) : Nat)

/-- The combined model interprets every constructor and recursive operation
on the intended mathematical carriers. -/
abbrev model : KripkeModel ValueSort signature where
  frame := oneWorld
  Carrier := carrier
  functionInterpretation := fun symbol arguments => interpret symbol arguments
  relationInterpretation := fun relation => nomatch relation
  relation_monotone := by
    intro relation
    cases relation

def emptyEnvironment : Env model [] :=
  fun _ entry => nomatch entry

def zeroTerm : Term signature [] .number :=
  .apply (signature := signature) Symbol.natZero (fun index => nomatch index)

def successorTerm (previous : Term signature [] .number) :
    Term signature [] .number :=
  .apply (signature := signature) Symbol.natSucc (fun index =>
    Fin.cases previous (fun remaining => nomatch remaining) index)

def nilTerm : Term signature [] .list :=
  .apply (signature := signature) Symbol.listNil (fun index => nomatch index)

def consTerm (head : Term signature [] .number)
    (tail : Term signature [] .list) : Term signature [] .list :=
  .apply (signature := signature) Symbol.listCons (fun index =>
    Fin.cases head (fun rest => Fin.cases tail
      (fun impossible => nomatch impossible) rest) index)

def additionTerm (left right : Term signature [] .number) :
    Term signature [] .number :=
  .apply (signature := signature) Symbol.addition (fun index =>
    Fin.cases left (fun rest => Fin.cases right
      (fun impossible => nomatch impossible) rest) index)

def appendTerm (left right : Term signature [] .list) :
    Term signature [] .list :=
  .apply (signature := signature) Symbol.append (fun index =>
    Fin.cases left (fun rest => Fin.cases right
      (fun impossible => nomatch impossible) rest) index)

def lengthTerm (value : Term signature [] .list) :
    Term signature [] .number :=
  .apply (signature := signature) Symbol.length (fun index =>
    Fin.cases value (fun remaining => nomatch remaining) index)

def maximumTerm (value : Term signature [] .list) :
    Term signature [] .number :=
  .apply (signature := signature) Symbol.maximum (fun index =>
    Fin.cases value (fun remaining => nomatch remaining) index)

/-- Quote an ordinary natural number as a closed R term. -/
def quoteNumber : Nat -> Term signature [] .number
  | 0 => zeroTerm
  | n + 1 => successorTerm (quoteNumber n)

/-- Quote an ordinary natural-number list as a closed R term. -/
def quoteList : List Nat -> Term signature [] .list
  | [] => nilTerm
  | head :: tail => consTerm (quoteNumber head) (quoteList tail)

@[simp] theorem eval_zeroTerm :
    Term.eval emptyEnvironment zeroTerm = 0 := rfl

@[simp] theorem eval_nilTerm :
    Term.eval emptyEnvironment nilTerm = [] := rfl

theorem eval_quoteNumber : forall value : Nat,
    Term.eval emptyEnvironment (quoteNumber value) = value := by
  intro value
  induction value with
  | zero => exact eval_zeroTerm
  | succ previous induction =>
      simp [quoteNumber, successorTerm, Term.eval, interpret, induction]

theorem eval_quoteList : forall values : List Nat,
    Term.eval emptyEnvironment (quoteList values) = values := by
  intro values
  induction values with
  | nil => exact eval_nilTerm
  | cons head tail induction =>
      simp [quoteList, consTerm, Term.eval, interpret, eval_quoteNumber]
      exact induction

/-- Evaluation agrees with the model interpretation of every recursive
operation on arbitrary quoted inputs. -/
theorem evaluation_agrees_with_recursive_interpretation :
    (forall leftValue rightValue : Nat,
      Term.eval emptyEnvironment
          (additionTerm (quoteNumber leftValue) (quoteNumber rightValue)) =
        leftValue + rightValue) /\
    (forall leftValue rightValue : List Nat,
      Term.eval emptyEnvironment
          (appendTerm (quoteList leftValue) (quoteList rightValue)) =
        leftValue ++ rightValue) /\
    (forall values : List Nat,
      Term.eval emptyEnvironment (lengthTerm (quoteList values)) =
        values.length) /\
    (forall values : List Nat,
      Term.eval emptyEnvironment (maximumTerm (quoteList values)) =
        maximumValues values) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  case refine_1 =>
    intro leftValue rightValue
    simp [additionTerm, Term.eval, interpret, eval_quoteNumber]
    exact eval_quoteNumber rightValue
  case refine_2 =>
    intro leftValue rightValue
    simp [appendTerm, Term.eval, interpret, eval_quoteList]
    exact eval_quoteList rightValue
  case refine_3 =>
    intro values
    simp [lengthTerm, Term.eval, interpret, eval_quoteList]
  case refine_4 =>
    intro values
    simp [maximumTerm, Term.eval, interpret, eval_quoteList]

theorem closed_two_plus_three :
    Term.eval emptyEnvironment
      (additionTerm (quoteNumber 2) (quoteNumber 3)) = 5 :=
  (evaluation_agrees_with_recursive_interpretation).1 2 3

theorem closed_append_length_maximum :
    Term.eval emptyEnvironment
        (appendTerm (quoteList [1, 2]) (quoteList [3, 1])) = [1, 2, 3, 1] /\
      Term.eval emptyEnvironment
        (lengthTerm (quoteList [1, 2, 3, 1])) = 4 /\
      Term.eval emptyEnvironment
        (maximumTerm (quoteList [1, 4, 2])) = 4 :=
  And.intro
    ((evaluation_agrees_with_recursive_interpretation).2.1 [1, 2] [3, 1])
    (And.intro
      ((evaluation_agrees_with_recursive_interpretation).2.2.1 [1, 2, 3, 1])
      ((evaluation_agrees_with_recursive_interpretation).2.2.2 [1, 4, 2]))

theorem consistent (mode : RMode)
    (proof : Derives signature mode
      ([] : List (Form signature [])) (.false (V := []))) : False :=
  proof.soundness model () emptyEnvironment (by
    intro formula member
    cases member)

end Logic.Reasoning.DataModelTrial
