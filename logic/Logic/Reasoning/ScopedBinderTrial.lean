import Logic.Reasoning.Substitution

/-! A typed quotation trial with one encoded quantifier body. The encoded
code distinguishes free positions from explicitly named bound variables.
The theorem `quote_open` checks commutation of quotation with opening.
This is a shallow trial: a quantified body contains a relation application
and no nested encoded quantifier. -/

namespace Logic.Reasoning.ScopedBinderTrial

variable {S : Type}

/-- Untyped code with explicit sort tags. `free` is a position in the
surrounding token environment. `bound` names the encoded binder. -/
inductive RawTerm (signature : Signature S) where
  | free (sort : S) (position : Nat)
  | bound (name : Nat) (sort : S)
  | apply (function : signature.Function)
      (arguments : (index : Fin
        (signature.functionArguments function).length) -> RawTerm signature)

/-- A relation application in raw code. -/
structure RawRelation (signature : Signature S) where
  relation : signature.Relation
  arguments : (index : Fin
    (signature.relationArguments relation).length) -> RawTerm signature

/-- Replacement of one encoded binder name. Since binder names are distinct
inside one quotation, no shifting or capture occurs. -/
noncomputable def RawTerm.openBinder {signature : Signature S}
    (name : Nat) (term : RawTerm signature)
    (replacement : RawTerm signature) : RawTerm signature :=
  RawTerm.rec
    (motive := fun _ => RawTerm signature)
    (fun sort position => .free sort position)
    (fun current sort =>
      if current = name then replacement else .bound current sort)
    (fun function _arguments induction =>
      .apply function (fun index => induction index))
    term

@[simp] theorem RawTerm.openBinder_free {signature : Signature S}
    (name : Nat) (replacement : RawTerm signature)
    (sort : S) (position : Nat) :
    (RawTerm.free sort position).openBinder name replacement =
      RawTerm.free sort position := rfl

@[simp] theorem RawTerm.openBinder_bound {signature : Signature S}
    (name : Nat) (replacement : RawTerm signature)
    (current : Nat) (sort : S) :
    (RawTerm.bound current sort).openBinder name replacement =
      if current = name then replacement else RawTerm.bound current sort := rfl

@[simp] theorem RawTerm.openBinder_apply {signature : Signature S}
    (name : Nat) (replacement : RawTerm signature)
    (function : signature.Function)
    (arguments : (index : Fin
      (signature.functionArguments function).length) -> RawTerm signature) :
    (RawTerm.apply function arguments).openBinder name replacement =
      RawTerm.apply function (fun index =>
        (arguments index).openBinder name replacement) := rfl

/-- Open one named binder in every raw relation argument. -/
noncomputable def RawRelation.openBinder {signature : Signature S} (name : Nat)
    (replacement : RawTerm signature) :
    RawRelation signature -> RawRelation signature
  | current =>
      { relation := current.relation
        arguments := fun index =>
          (current.arguments index).openBinder name replacement }

/-- Position of an intrinsically scoped variable, newest first. -/
def Var.position {scope : List S} {sort : S} :
    Var scope sort -> Nat
  | .head _ => 0
  | .tail _ older => Var.position older + 1

/-- Quotation of one variable. Entries of `binders` are the encoded names
of the currently active binders, newest first. Other variable positions are
free tokens counted after that active prefix. -/
def quoteVar (signature : Signature S)
    (binders : List Nat) {scope : List S} {sort : S}
    (entry : Var scope sort) : RawTerm signature := by
  let position := Var.position entry
  exact
    if inPrefix : position < binders.length then
      .bound (binders.get (Fin.mk position inPrefix)) sort
    else
      .free sort (position - binders.length)

/-- Quote a typed reasoning term into raw data. -/
def quoteTerm (signature : Signature S)
    (binders : List Nat) {scope : List S} {sort : S} :
    Term signature scope sort -> RawTerm signature
  | .var entry => quoteVar signature binders entry
  | .apply function arguments =>
      .apply function (fun index =>
        quoteTerm signature binders (arguments index))

theorem quoteTerm_openBinder_free (signature : Signature S)
    (name : Nat) (replacement : RawTerm signature)
    {scope : List S} {sort : S}
    (term : Term signature scope sort) :
    (quoteTerm signature [] term).openBinder name replacement =
      quoteTerm signature [] term := by
  induction term with
  | var entry =>
      cases entry with
      | head =>
          simp [quoteTerm, quoteVar, Var.position, RawTerm.openBinder_free]
      | tail newer older =>
          simp [quoteTerm, quoteVar, Var.position, RawTerm.openBinder_free]
  | apply function arguments induction =>
      simp only [quoteTerm, RawTerm.openBinder_apply]
      congr 1
      funext index
      exact induction index

/-- Quote a relation application. -/
def quoteRelation (signature : Signature S)
    (binders : List Nat) {scope : List S}
    (relation : signature.Relation)
    (arguments : (index : Fin
      (signature.relationArguments relation).length) ->
        Term signature scope (signature.relationArguments relation)[index]) :
    RawRelation signature :=
  { relation := relation
    arguments := fun index => quoteTerm signature binders (arguments index) }

/-- A shallow scoped formula: one relation or one quantifier over a
relation. The `quantified` constructor is the binder of this trial syntax.
It is different from the encoded binder name inside `RawRelation`. -/
inductive TrialForm (signature : Signature S) : List S -> Type where
  | relation {scope : List S} (relation : signature.Relation)
      (arguments : (index : Fin
        (signature.relationArguments relation).length) ->
          Term signature scope (signature.relationArguments relation)[index]) :
      TrialForm signature scope
  | quantified {scope : List S} (sort : S) (relation : signature.Relation)
      (arguments : (index : Fin
        (signature.relationArguments relation).length) ->
          Term signature (sort :: scope)
            (signature.relationArguments relation)[index]) :
      TrialForm signature scope

namespace TrialForm

/-- Substitute for the quantified variable and retain the surrounding
scope. The result is the relation application that was the body. -/
def openQuantified {signature : Signature S}
    {scope : List S} {sort : S}
    (value : Term signature scope sort) {relation : signature.Relation}
    (arguments : (index : Fin
      (signature.relationArguments relation).length) ->
        Term signature (sort :: scope)
          (signature.relationArguments relation)[index]) :
    RawRelation signature :=
  quoteRelation signature [] relation
    (fun index => Term.subst (Sub.head sort value) (arguments index))

end TrialForm

/-- The raw relation code of a quantified trial body, named by binder 0. -/
def quoteQuantifiedBody (signature : Signature S)
    (relation : signature.Relation)
    {scope : List S} {sort : S}
    (arguments : (index : Fin
      (signature.relationArguments relation).length) ->
        Term signature (sort :: scope)
          (signature.relationArguments relation)[index]) :
    RawRelation signature :=
  quoteRelation signature [0] relation arguments

/-- Opening a term quotation replaces the encoded name and leaves free
tokens unchanged. -/
theorem quoteTerm_open_head (signature : Signature S)
    {scope : List S} {sort result : S}
    (value : Term signature scope sort)
    (term : Term signature (sort :: scope) result) :
    quoteTerm signature [] (Term.subst (Sub.head sort value) term) =
      (quoteTerm signature [0] term).openBinder 0
        (quoteTerm signature [] value) := by
  induction term with
  | var entry =>
      cases entry with
      | head =>
          simp [Term.subst, Sub.head, quoteTerm, quoteVar, Var.position,
            RawTerm.openBinder_bound]
      | tail newer older =>
          simp [Term.subst, Sub.head, quoteTerm, quoteVar, Var.position,
            RawTerm.openBinder_free]
  | apply function arguments induction =>
      simp only [Term.subst, quoteTerm, RawTerm.openBinder_apply]
      congr 1
      funext index
      exact induction index

/-- Quotation commutes with opening of the sole encoded binder. -/
theorem quote_open (signature : Signature S)
    {scope : List S} {sort : S}
    (value : Term signature scope sort) {relation : signature.Relation}
    (arguments : (index : Fin
      (signature.relationArguments relation).length) ->
        Term signature (sort :: scope)
          (signature.relationArguments relation)[index]) :
    quoteRelation signature [] relation
        (fun index => Term.subst (Sub.head sort value) (arguments index)) =
      (quoteRelation signature [0] relation arguments).openBinder 0
        (quoteTerm signature [] value) := by
  apply congrArg (fun current =>
    ({ relation := relation, arguments := current } : RawRelation signature))
  funext index
  exact quoteTerm_open_head signature value (arguments index)

/-! The concrete tests use one sort, one unary function and one binary
relation. They compare a bound occurrence, a free occurrence of the same
sort and an application used as the opening argument. -/

inductive TestSort where
  | value
  deriving DecidableEq

inductive TestFunction where
  | wrap
  deriving DecidableEq

inductive TestRelation where
  | binary
  deriving DecidableEq

def testSignature : Signature TestSort where
  Function := TestFunction
  Relation := TestRelation
  functionId
    | .wrap => 0
  relationId
    | .binary => 0
  functionArguments := fun _ => [.value]
  functionResult := fun _ => .value
  relationArguments := fun _ => [.value, .value]
  functionId_injective := by
    intro left right equal
    cases left
    cases right
    rfl
  relationId_injective := by
    intro left right equal
    cases left
    cases right
    rfl

def twoOuterScope : List TestSort := [.value, .value]

def bodyScope : List TestSort := .value :: twoOuterScope

def newestOuter : Var twoOuterScope .value :=
  Var.head (S := TestSort) (V := [.value]) .value

def olderOuter : Var twoOuterScope .value :=
  Var.tail (S := TestSort) .value
    (Var.head (S := TestSort) (V := []) .value)

/-- The bound variable is the newest variable in `bodyScope`. -/
def boundOccurrence : Term testSignature bodyScope .value :=
  .var (Var.head (S := TestSort) (V := twoOuterScope) .value)

/-- The free occurrence is the newest variable of the surrounding scope. -/
def freeOccurrence : Term testSignature bodyScope .value :=
  .var (Var.tail (S := TestSort) .value newestOuter)

/-- The opening argument uses the older surrounding variable. -/
def openingValue : Term testSignature twoOuterScope .value :=
  .var olderOuter

/-- The opening argument is an application, so application code is exercised. -/
def appliedOpeningValue : Term testSignature twoOuterScope .value :=
  .apply TestFunction.wrap (fun _ => openingValue)

/-- A binary relation containing both a bound and a free occurrence of the
same sort. -/
def occurrenceBody : TrialForm testSignature bodyScope :=
  TrialForm.relation TestRelation.binary (fun index =>
    Fin.cases boundOccurrence
      (fun rest => Fin.cases freeOccurrence
        (fun impossible => nomatch impossible) rest) index)

def quotedBoundOccurrence : RawTerm testSignature :=
  quoteTerm testSignature [0] boundOccurrence

def quotedFreeOccurrence : RawTerm testSignature :=
  quoteTerm testSignature [0] freeOccurrence

/-- Quotation keeps the bound and free occurrences distinct. -/
theorem quoted_occurrences_distinct :
    (quotedBoundOccurrence = quotedFreeOccurrence) -> False := by
  intro equal
  cases equal

noncomputable def openedOccurrenceBody : RawRelation testSignature :=
  (quoteRelation testSignature [0] TestRelation.binary (fun index =>
    Fin.cases boundOccurrence
      (fun rest => Fin.cases freeOccurrence
        (fun impossible => nomatch impossible) rest) index)).openBinder 0
      (quoteTerm testSignature [] appliedOpeningValue)

/-- Opening replaces the bound occurrence by the quoted application. -/
theorem opening_instantiates_bound_occurrence :
    openedOccurrenceBody.arguments (Fin.mk 0 (by decide)) =
      RawTerm.apply TestFunction.wrap
        (fun _ => RawTerm.free .value 1) := rfl

/-- The free occurrence remains distinct after opening. -/
theorem opening_retains_free_occurrence :
    openedOccurrenceBody.arguments (Fin.mk 1 (by decide)) =
      RawTerm.free .value 0 := rfl

theorem opened_occurrences_distinct :
    (openedOccurrenceBody.arguments (Fin.mk 0 (by decide)) =
      openedOccurrenceBody.arguments (Fin.mk 1 (by decide))) -> False := by
  rw [opening_instantiates_bound_occurrence,
    opening_retains_free_occurrence]
  intro equal
  cases equal

end Logic.Reasoning.ScopedBinderTrial
