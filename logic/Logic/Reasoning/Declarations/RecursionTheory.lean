import Logic.Reasoning.Declarations.RecursionEvaluation
import Logic.Reasoning.GeneratedDerivation

/-! Executable equation evidence for terminating generated-tree definitions.

Each constructor equation is expressed as a closed R formula. A checked
definition can therefore introduce that formula directly. No equation is a
model assumption: the evaluator proves its semantic agreement separately. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

namespace Sub

/-- Build a substitution into `V` from one term for every variable in `scope`. -/
def ofScope {V : List S} :
    forall (scope : List S),
      ((index : Fin scope.length) -> Term signature V scope[index]) ->
      Sub signature scope V
  | [], _ => fun _ entry => nomatch entry
  | _sort :: rest, terms => fun current entry =>
      match entry with
      | .head _ => terms 0
      | .tail _ older =>
          ofScope rest (fun index => terms index.succ) current older

theorem rename_ofScope {V W : List S} (rho : Ren V W) :
    forall (scope : List S)
      (terms : (index : Fin scope.length) ->
        Term signature V scope[index]),
      (fun sort entry => Term.rename rho
          (Sub.ofScope (V := V) (signature := signature) scope terms
            sort entry)) =
        Sub.ofScope (V := W) (signature := signature) scope
          (fun index => Term.rename rho (terms index)) := by
  intro scope
  induction scope with
  | nil =>
      intro terms
      funext sort entry
      nomatch entry
  | cons sort rest induction =>
      intro terms
      funext current entry
      cases entry with
      | head _ => rfl
      | tail _ older =>
          change (fun current older => Term.rename rho
              (Sub.ofScope (V := V) (signature := signature) rest
                (fun index => terms index.succ) current older)) current older =
            Sub.ofScope (V := W) (signature := signature) rest
              (fun index => Term.rename rho (terms index.succ)) current older
          exact congrFun (congrFun
            (induction (fun index => terms index.succ)) current) older

theorem subst_ofScope {W U : List S}
    (sigma : Sub signature W U) :
    forall (scope : List S)
      (terms : (index : Fin scope.length) ->
        Term signature W scope[index]),
      (fun sort entry => Term.subst sigma
          (Sub.ofScope (V := W) (signature := signature) scope terms
            sort entry)) =
        Sub.ofScope (V := U) (signature := signature) scope
          (fun index => Term.subst sigma (terms index)) := by
  intro scope
  induction scope with
  | nil =>
      intro terms
      funext sort entry
      nomatch entry
  | cons sort rest induction =>
      intro terms
      funext current entry
      cases entry with
      | head _ => rfl
      | tail _ older =>
          change (fun current older => Term.subst sigma
              (Sub.ofScope (V := W) (signature := signature) rest
                (fun index => terms index.succ) current older)) current older =
            Sub.ofScope (V := U) (signature := signature) rest
              (fun index => Term.subst sigma (terms index.succ)) current older
          exact congrFun (congrFun
            (induction (fun index => terms index.succ)) current) older

theorem ofScope_indexed {V : List S} :
    forall (scope : List S)
      (terms : (index : Fin scope.length) ->
        Term signature V scope[index]) (index : Fin scope.length),
      Sub.ofScope scope terms scope[index] (Var.indexed scope index) =
        terms index := by
  intro scope
  induction scope with
  | nil =>
      intro terms index
      exact Fin.elim0 index
  | cons sort rest induction =>
      intro terms index
      refine Fin.cases ?zero ?succ index
      case zero => rfl
      case succ =>
          intro older
          exact induction (fun current => terms current.succ) older

/-- Combine separate field and parameter term families into one term family
for the displayed scope of an equation. -/
def appendTerms {V : List S} :
    forall (front back : List S),
      ((index : Fin front.length) -> Term signature V front[index]) ->
      ((index : Fin back.length) -> Term signature V back[index]) ->
      (index : Fin (front ++ back).length) ->
        Term signature V (front ++ back)[index]
  | [], _, _, terms, index => terms index
  | _ :: rest, back, frontTerms, backTerms, index =>
      Fin.cases
        (frontTerms 0)
        (fun older =>
          appendTerms rest back (fun current => frontTerms current.succ)
            backTerms older)
        index

theorem appendTerms_rename {V W : List S} (rho : Ren V W) :
    forall (front back : List S)
      (frontTerms : (index : Fin front.length) ->
        Term signature V front[index])
      (backTerms : (index : Fin back.length) ->
        Term signature V back[index]) (index : Fin (front ++ back).length),
      Term.rename rho
          (appendTerms front back frontTerms backTerms index) =
        appendTerms front back
          (fun current => Term.rename rho (frontTerms current))
          (fun current => Term.rename rho (backTerms current)) index := by
  intro front
  induction front with
  | nil =>
      intro back frontTerms backTerms index
      rfl
  | cons sort rest induction =>
      intro back frontTerms backTerms index
      refine Fin.cases ?zero ?succ index
      case zero => rfl
      case succ =>
          intro older
          exact induction back
            (fun current => frontTerms current.succ) backTerms older

theorem appendTerms_subst {W U : List S}
    (sigma : Sub signature W U) :
    forall (front back : List S)
      (frontTerms : (index : Fin front.length) ->
        Term signature W front[index])
      (backTerms : (index : Fin back.length) ->
        Term signature W back[index]) (index : Fin (front ++ back).length),
      Term.subst sigma
          (appendTerms front back frontTerms backTerms index) =
        appendTerms front back
          (fun current => Term.subst sigma (frontTerms current))
          (fun current => Term.subst sigma (backTerms current)) index := by
  intro front
  induction front with
  | nil =>
      intro back frontTerms backTerms index
      rfl
  | cons sort rest induction =>
      intro back frontTerms backTerms index
      refine Fin.cases ?zero ?succ index
      case zero => rfl
      case succ =>
          intro older
          exact induction back
            (fun current => frontTerms current.succ) backTerms older

theorem ofScope_appendTerms_inPrefix {V : List S} :
    forall (front back : List S)
      (frontTerms : (index : Fin front.length) ->
        Term signature V front[index])
      (backTerms : (index : Fin back.length) ->
        Term signature V back[index]) (index : Fin front.length),
      Sub.ofScope (front ++ back)
          (appendTerms front back frontTerms backTerms)
          front[index]
          (Var.inPrefix (V := back) front index) =
        frontTerms index := by
  intro front
  induction front with
  | nil =>
      intro back frontTerms backTerms index
      exact Fin.elim0 index
  | cons sort rest induction =>
      intro back frontTerms backTerms index
      cases index with
      | mk value bound =>
          cases value with
          | zero => rfl
          | succ older =>
              exact induction back
                (fun current => frontTerms current.succ) backTerms
                (Fin.mk older (Nat.lt_of_succ_lt_succ bound))

theorem ofScope_appendTerms_under {V : List S} :
    forall (front back : List S)
      (frontTerms : (index : Fin front.length) ->
        Term signature V front[index])
      (backTerms : (index : Fin back.length) ->
        Term signature V back[index])
      (sort : S) (entry : Var back sort),
      Sub.ofScope (front ++ back)
          (appendTerms front back frontTerms backTerms)
          sort (Var.under front entry) =
        Sub.ofScope back backTerms sort entry := by
  intro front
  induction front with
  | nil =>
      intro back frontTerms backTerms sort entry
      rfl
  | cons sort rest induction =>
      intro back frontTerms backTerms current entry
      change Sub.ofScope (rest ++ back)
          (appendTerms rest back
            (fun index => frontTerms index.succ) backTerms)
          current (Var.under rest entry) =
        Sub.ofScope back backTerms current entry
      exact induction back (fun index => frontTerms index.succ)
        backTerms current entry

end Sub

namespace Form

/-- Opening a renamed formula replaces its distinguished head variable with
the supplied term while the remaining variables follow the underlying
renaming. -/
theorem openBinder_rename_lift {V W : List S} {sort : S}
    (rho : Ren V W) (value : Term signature W sort)
    (formula : Form signature (sort :: V)) :
    Form.openBinder value
        (Form.rename (Ren.lift sort rho) formula) =
      Form.subst (fun current entry =>
        Sub.head sort value current
          (Ren.lift sort rho current entry)) formula := by
  unfold Form.openBinder
  rw [Form.subst_rename]

end Form

namespace FunctionDefinition

variable {description : DataDescription S signature}
variable (definition : FunctionDefinition description)

/-- The recursive argument of one displayed equation is the generated
constructor applied to the freshly bound constructor fields. -/
def recursiveArgumentTerm
    (constructor : description.ConstructorAt definition.recursiveSort) :
    Term signature (definition.fieldScope constructor) definition.recursiveSort :=
  cast (congrArg (Term signature (definition.fieldScope constructor))
    constructor.property)
    (Form.constructorTerm (V := definition.plan.parameterSorts)
      description constructor.val)

/-- A static parameter as a variable after all constructor fields. -/
def parameterTerm
    (constructor : description.ConstructorAt definition.recursiveSort)
    (parameter : Fin definition.plan.parameterSorts.length) :
    Term signature (definition.fieldScope constructor)
      definition.plan.parameterSorts[parameter] :=
  .var (Var.under (description.grammar.fields constructor)
    (Var.indexed definition.plan.parameterSorts parameter))

/-- The left side of an equation is the selected function applied to the
constructed recursive value and the displayed static parameter variables. -/
def equationLeft
    (constructor : description.ConstructorAt definition.recursiveSort) :
    Term signature (definition.fieldScope constructor)
      (signature.functionResult definition.function) :=
  definition.plan.callTerm (definition.recursiveArgumentTerm constructor)
    (definition.parameterTerm constructor)

/-- The displayed equality of one constructor case. -/
def equationBody
    (constructor : description.ConstructorAt definition.recursiveSort) :
    Form signature (definition.fieldScope constructor) :=
  .eq (definition.equationLeft constructor)
    (definition.equation constructor).right

/-- The substitution that opens an equation by supplying every constructor
field and static parameter. -/
def instanceSub {V : List S}
    (constructor : description.ConstructorAt definition.recursiveSort)
    (fieldTerms : (index : Fin
      (description.grammar.fields constructor).length) ->
        Term signature V (description.grammar.fields constructor)[index])
    (parameterTerms : (parameter : Fin
      definition.plan.parameterSorts.length) ->
        Term signature V definition.plan.parameterSorts[parameter]) :
    Sub signature (definition.fieldScope constructor) V :=
  Sub.ofScope (definition.fieldScope constructor)
    (Sub.appendTerms (description.grammar.fields constructor)
      definition.plan.parameterSorts fieldTerms parameterTerms)

/-- The displayed equality after supplying constructor fields and static
parameters. This is the conclusion of the instantiated equation rule. -/
def equationInstance {V : List S}
    (constructor : description.ConstructorAt definition.recursiveSort)
    (fieldTerms : (index : Fin
      (description.grammar.fields constructor).length) ->
        Term signature V (description.grammar.fields constructor)[index])
    (parameterTerms : (parameter : Fin
      definition.plan.parameterSorts.length) ->
        Term signature V definition.plan.parameterSorts[parameter]) :
    Form signature V :=
  Form.subst (definition.instanceSub constructor fieldTerms parameterTerms)
    (definition.equationBody constructor)

/-- Opening an equation exposes the substituted left and right terms as an
ordinary R equality. -/
theorem equationInstance_eq {V : List S}
    (constructor : description.ConstructorAt definition.recursiveSort)
    (fieldTerms : (index : Fin
      (description.grammar.fields constructor).length) ->
        Term signature V (description.grammar.fields constructor)[index])
    (parameterTerms : (parameter : Fin
      definition.plan.parameterSorts.length) ->
        Term signature V definition.plan.parameterSorts[parameter]) :
    definition.equationInstance constructor fieldTerms parameterTerms =
      .eq
        (Term.subst
          (definition.instanceSub constructor fieldTerms parameterTerms)
          (definition.equationLeft constructor))
        (Term.subst
          (definition.instanceSub constructor fieldTerms parameterTerms)
          (definition.equation constructor).right) := rfl

theorem equationInstance_rename {V W : List S} (rho : Ren V W)
    (constructor : description.ConstructorAt definition.recursiveSort)
    (fieldTerms : (index : Fin
      (description.grammar.fields constructor).length) ->
        Term signature V (description.grammar.fields constructor)[index])
    (parameterTerms : (parameter : Fin
      definition.plan.parameterSorts.length) ->
        Term signature V definition.plan.parameterSorts[parameter]) :
    Form.rename rho
        (definition.equationInstance constructor fieldTerms parameterTerms) =
      definition.equationInstance constructor
        (fun index => Term.rename rho (fieldTerms index))
        (fun parameter => Term.rename rho (parameterTerms parameter)) := by
  unfold equationInstance instanceSub
  rw [Form.rename_subst, Sub.rename_ofScope]
  apply Form.subst_congr
  intro sort entry
  change Sub.ofScope (V := W) (signature := signature)
      (definition.fieldScope constructor)
      (fun index => Term.rename rho
        (Sub.appendTerms (description.grammar.fields constructor)
          definition.plan.parameterSorts fieldTerms parameterTerms index))
      sort entry = _
  congr 1
  funext index
  exact Sub.appendTerms_rename rho
    (description.grammar.fields constructor)
    definition.plan.parameterSorts fieldTerms parameterTerms index

theorem equationInstance_subst {V W : List S}
    (sigma : Sub signature V W)
    (constructor : description.ConstructorAt definition.recursiveSort)
    (fieldTerms : (index : Fin
      (description.grammar.fields constructor).length) ->
        Term signature V (description.grammar.fields constructor)[index])
    (parameterTerms : (parameter : Fin
      definition.plan.parameterSorts.length) ->
        Term signature V definition.plan.parameterSorts[parameter]) :
    Form.subst sigma
        (definition.equationInstance constructor fieldTerms parameterTerms) =
      definition.equationInstance constructor
        (fun index => Term.subst sigma (fieldTerms index))
        (fun parameter => Term.subst sigma (parameterTerms parameter)) := by
  unfold equationInstance instanceSub
  rw [Form.subst_comp]
  apply Form.subst_congr
  intro sort entry
  change Term.subst sigma
      (Sub.ofScope (V := V) (signature := signature)
        (definition.fieldScope constructor)
        (Sub.appendTerms (description.grammar.fields constructor)
          definition.plan.parameterSorts fieldTerms parameterTerms)
        sort entry) = _
  rw [congrFun (congrFun (Sub.subst_ofScope
    (signature := signature) sigma
    (definition.fieldScope constructor)
    (Sub.appendTerms (description.grammar.fields constructor)
      definition.plan.parameterSorts fieldTerms parameterTerms)) sort) entry]
  congr 1
  funext index
  exact Sub.appendTerms_subst sigma
    (description.grammar.fields constructor)
    definition.plan.parameterSorts fieldTerms parameterTerms index

/-- Universally quantify a displayed prefix and return a closed formula. -/
def quantifyEquation : (scope : List S) -> Form signature scope ->
    Form signature []
  | [], formula => formula
  | sort :: rest, formula => quantifyEquation rest (.all sort formula)

/-- The constructor equation, universally quantified over its displayed
constructor fields and static parameters. -/
def equationFormula
    (constructor : description.ConstructorAt definition.recursiveSort) :
    Form signature [] :=
  FunctionDefinition.quantifyEquation (definition.fieldScope constructor)
    (definition.equationBody constructor)

/-- Rename the closed equation to any reasoning scope. The empty source
renaming leaves every quantified field and parameter unchanged. -/
def equationFormulaAt (V : List S)
    (constructor : description.ConstructorAt definition.recursiveSort) :
    Form signature V :=
  Form.rename (fun sort entry => False.elim (Var.empty sort entry))
    (definition.equationFormula constructor)

end FunctionDefinition

/-- Structural recursion and a decreasing helper-call rank, checked against
one shared function rank. -/
structure CheckedDefinition (rank : signature.Function -> Nat)
    {description : DataDescription S signature}
    (definition : FunctionDefinition description) where
  strict : definition.StrictDefinition
  ordered : forall constructor,
    FunctionDefinition.HelperOrdered rank definition.function
      (definition.equation constructor).right

/-- Two checked definitions under one shared rank cannot call each other.
Their equation calls would require both `rank other < rank definition` and
the reverse inequality. -/
theorem CheckedDefinition.no_helper_cycle {rank : signature.Function -> Nat}
    {description : DataDescription S signature}
    {definition other : FunctionDefinition description}
    (checked : CheckedDefinition rank definition)
    (otherChecked : CheckedDefinition rank other)
    (constructor : description.ConstructorAt definition.recursiveSort)
    (otherConstructor : description.ConstructorAt other.recursiveSort)
    (callsOther : FunctionDefinition.TermOccurs other.function
      (definition.equation constructor).right)
    (callsDefinition : FunctionDefinition.TermOccurs definition.function
      (other.equation otherConstructor).right)
    (different : (other.function = definition.function) -> False)
    (otherDifferent : (definition.function = other.function) -> False) : False := by
  have first := (checked.ordered constructor).decrease_of_occurs callsOther
    different
  have second := (otherChecked.ordered otherConstructor).decrease_of_occurs
    callsDefinition otherDifferent
  omega

/-- R extended by the justified equations of one checked terminating
definition. The new rule introduces only a formula whose model agreement is
proved from total evaluation. -/
inductive RecursiveDerives {description : DataDescription S signature}
    (rank : signature.Function -> Nat)
    (definition : FunctionDefinition description)
    (checked : CheckedDefinition rank definition) :
    RMode -> {V : List S} -> List (Form signature V) ->
      Form signature V -> Prop where
  | core {mode : RMode} {V : List S}
      {H : List (Form signature V)} {formula : Form signature V}
      (proof : GeneratedDerives description mode H formula) :
      RecursiveDerives rank definition checked mode H formula
  | equation {mode : RMode} {V : List S}
      {H : List (Form signature V)}
      (constructor : description.ConstructorAt definition.recursiveSort) :
      RecursiveDerives rank definition checked mode H
        (definition.equationFormulaAt V constructor)
  | equationInstance {mode : RMode} {V : List S}
      {H : List (Form signature V)}
      (constructor : description.ConstructorAt definition.recursiveSort)
      (fieldTerms : (index : Fin
        (description.grammar.fields constructor).length) ->
          Term signature V (description.grammar.fields constructor)[index])
      (parameterTerms : (parameter : Fin
        definition.plan.parameterSorts.length) ->
          Term signature V definition.plan.parameterSorts[parameter]) :
      RecursiveDerives rank definition checked mode H
        (definition.equationInstance constructor fieldTerms parameterTerms)
  | allIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} (sort : S)
      (body : Form signature (sort :: V))
      (proof : RecursiveDerives rank definition checked mode
        (Form.renameList (Ren.weaken sort) H) body) :
      RecursiveDerives rank definition checked mode H (.all sort body)
  | impIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} {antecedent consequent : Form signature V}
      (proof : RecursiveDerives rank definition checked mode
        (antecedent :: H) consequent) :
      RecursiveDerives rank definition checked mode H
        (.imp antecedent consequent)
  | impElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {antecedent consequent : Form signature V}
      (function : RecursiveDerives rank definition checked mode H
        (.imp antecedent consequent))
      (argument : RecursiveDerives rank definition checked mode H antecedent) :
      RecursiveDerives rank definition checked mode H consequent
  | allElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (body : Form signature (sort :: V))
      (term : Term signature V sort)
      (proof : RecursiveDerives rank definition checked mode H
        (.all sort body)) :
      RecursiveDerives rank definition checked mode H
        (Form.openBinder term body)
  | eqReplace {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      {left right : Term signature V sort}
      (equality : RecursiveDerives rank definition checked mode H
        (.eq left right))
      (slot : Form signature (sort :: V))
      (proof : RecursiveDerives rank definition checked mode H
        (Form.openBinder left slot)) :
      RecursiveDerives rank definition checked mode H
        (Form.openBinder right slot)
  | induct {mode : RMode} {V : List S}
      {H : List (Form signature V)}
      (motive : forall sort : S, Form signature (sort :: V))
      (cases : forall (constructor : description.Constructor),
          RecursiveDerives rank definition checked mode H
            (Form.inductionCase description motive constructor))
      (target : S) :
      RecursiveDerives rank definition checked mode H
        (.all target (motive target))

end Logic.Reasoning
