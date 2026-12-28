import Logic.Reasoning.Substitution

/-! Typed source expressions for nonrecursive declarations in R.

Declaration names are finite indices into three separate namespaces: data
functions, reasoning propositions and specification resources.  Expressions
may call names from any proposed signature, so checking an ordered program is
what establishes that a call names a previously admitted definition.  The
source does not contain a parser or a representation of arbitrary Lean data.
-/

namespace Logic.Reasoning

/-- The metadata of finite namespaces for definitions at the two levels.
The primitive data signature remains the one used by `Term` and `Form`. -/
structure DefinitionSignature (S : Type) (signature : Signature S) where
  dataCount : Nat
  propositionCount : Nat
  resourceCount : Nat
  atomCount : Nat
  dataArguments : Fin dataCount -> List S
  dataResult : Fin dataCount -> S
  propositionArguments : Fin propositionCount -> List S
  resourceArguments : Fin resourceCount -> List S
  atomArguments : Fin atomCount -> List S

variable {S : Type} {signature : Signature S}

/-- A data expression is either existing R term syntax or a call of a
proposed data-function name.  Calls retain their declared typed arguments. -/
inductive DataExpr (definitions : DefinitionSignature S signature) :
    List S -> S -> Type where
  | term {V : List S} {sort : S} (term : Term signature V sort) :
      DataExpr definitions V sort
  | call {V : List S} (name : Fin definitions.dataCount)
      (arguments : (i : Fin (definitions.dataArguments name).length) ->
        DataExpr definitions V (definitions.dataArguments name)[i]) :
      DataExpr definitions V (definitions.dataResult name)

/-- A reasoning proposition may contain calls to data functions and to
proposed R proposition definitions.  Its logical constructors mirror R
syntax exactly; the extra `call` constructor is the only definition form. -/
inductive PropositionExpr (definitions : DefinitionSignature S signature) :
    List S -> Type where
  | relation {V : List S} (symbol : signature.Relation)
      (arguments : (i : Fin (signature.relationArguments symbol).length) ->
        DataExpr definitions V (signature.relationArguments symbol)[i]) :
      PropositionExpr definitions V
  | eq {V : List S} {sort : S}
      (left right : DataExpr definitions V sort) :
      PropositionExpr definitions V
  | false {V : List S} : PropositionExpr definitions V
  | conj {V : List S} (left right : PropositionExpr definitions V) :
      PropositionExpr definitions V
  | disj {V : List S} (left right : PropositionExpr definitions V) :
      PropositionExpr definitions V
  | imp {V : List S} (antecedent consequent : PropositionExpr definitions V) :
      PropositionExpr definitions V
  | all {V : List S} (sort : S)
      (body : PropositionExpr definitions (sort :: V)) :
      PropositionExpr definitions V
  | ex {V : List S} (sort : S)
      (body : PropositionExpr definitions (sort :: V)) :
      PropositionExpr definitions V
  | call {V : List S} (name : Fin definitions.propositionCount)
      (arguments : (i : Fin (definitions.propositionArguments name).length) ->
        DataExpr definitions V (definitions.propositionArguments name)[i]) :
      PropositionExpr definitions V

/-- The nonrecursive resource expression language used at the specification
level.  Only data expressions may be arguments of an SL predicate.  There is
no constructor that accepts an R proposition as a resource formula. -/
inductive ResourceExpr (definitions : DefinitionSignature S signature) :
    List S -> Type where
  | atom {V : List S} (symbol : Fin definitions.atomCount)
      (arguments : (i : Fin (definitions.atomArguments symbol).length) ->
        DataExpr definitions V (definitions.atomArguments symbol)[i]) :
      ResourceExpr definitions V

  | one {V : List S} : ResourceExpr definitions V
  | tensor {V : List S} (left right : ResourceExpr definitions V) :
      ResourceExpr definitions V
  | lolli {V : List S} (antecedent consequent : ResourceExpr definitions V) :
      ResourceExpr definitions V
  | call {V : List S} (name : Fin definitions.resourceCount)
      (arguments : (i : Fin (definitions.resourceArguments name).length) ->
        DataExpr definitions V (definitions.resourceArguments name)[i]) :
      ResourceExpr definitions V

/-- Expanded specification resources contain only primitive data terms. -/
inductive ResourceForm (definitions : DefinitionSignature S signature) :
    List S -> Type where
  | atom {V : List S} (symbol : Fin definitions.atomCount)
      (arguments : (i : Fin (definitions.atomArguments symbol).length) ->
        Term signature V (definitions.atomArguments symbol)[i]) :
      ResourceForm definitions V
  | one {V : List S} : ResourceForm definitions V
  | tensor {V : List S} (left right : ResourceForm definitions V) :
      ResourceForm definitions V
  | lolli {V : List S} (antecedent consequent : ResourceForm definitions V) :
      ResourceForm definitions V

namespace DataExpr

variable {definitions : DefinitionSignature S signature} {V W : List S}

/-- Rename free term variables throughout a data expression. -/
def rename (rho : Ren V W) {sort : S} (expression :
    DataExpr definitions V sort) : DataExpr definitions W sort :=
  match expression with
  | .term value => .term (Term.rename rho value)
  | .call name arguments =>
      .call name (fun i => rename rho (arguments i))

/-- Substitute terms for free variables throughout a data expression. -/
def subst (sigma : Sub signature V W) {sort : S} (expression :
    DataExpr definitions V sort) : DataExpr definitions W sort :=
  match expression with
  | .term value => .term (Term.subst sigma value)
  | .call name arguments =>
      .call name (fun i => subst sigma (arguments i))

theorem rename_congr (rho sigma : Ren V W)
    (pointwise : forall sort entry, rho sort entry = sigma sort entry) :
    forall {sort : S} (expression : DataExpr definitions V sort),
      rename rho expression = rename sigma expression := by
  intro sort expression
  induction expression with
  | term value =>
      exact congrArg DataExpr.term
        (Term.rename_congr rho sigma pointwise value)
  | call name arguments induction =>
      simp only [rename]
      congr 1
      funext i
      exact induction i

theorem rename_identity :
    forall {sort : S} (expression : DataExpr definitions V sort),
      rename (Ren.identity V) expression = expression := by
  intro sort expression
  induction expression with
  | term value => exact congrArg DataExpr.term (Term.rename_identity value)
  | call name arguments induction =>
      simp only [rename]
      congr 1
      funext i
      exact induction i

end DataExpr

namespace PropositionExpr

variable {definitions : DefinitionSignature S signature}

/-- Rename every free data variable, including beneath quantifiers. -/
def rename {scope W : List S} (rho : Ren scope W) (expression :
    PropositionExpr definitions scope) : PropositionExpr definitions W := by
  exact match expression with
  | .relation symbol arguments =>
      .relation symbol (fun i => DataExpr.rename rho (arguments i))
  | .eq left right =>
      .eq (DataExpr.rename rho left) (DataExpr.rename rho right)
  | .false => .false
  | .conj left right => .conj (rename rho left) (rename rho right)
  | .disj left right => .disj (rename rho left) (rename rho right)
  | .imp antecedent consequent =>
      .imp (rename rho antecedent) (rename rho consequent)
  | .all sort body => .all sort ((rename (Ren.lift sort rho)) body)
  | .ex sort body => .ex sort ((rename (Ren.lift sort rho)) body)
  | .call name arguments =>
      .call name (fun i => DataExpr.rename rho (arguments i))

/-- Substitute terms for free data variables, lifting under every binder. -/
def subst {scope W : List S} (sigma : Sub signature scope W) (expression :
    PropositionExpr definitions scope) : PropositionExpr definitions W := by
  exact match expression with
  | .relation symbol arguments =>
      .relation symbol (fun i => DataExpr.subst sigma (arguments i))
  | .eq left right =>
      .eq (DataExpr.subst sigma left) (DataExpr.subst sigma right)
  | .false => .false
  | .conj left right => .conj (subst sigma left) (subst sigma right)
  | .disj left right => .disj (subst sigma left) (subst sigma right)
  | .imp antecedent consequent =>
      .imp (subst sigma antecedent) (subst sigma consequent)
  | .all sort body => .all sort ((subst (Sub.lift sort sigma)) body)
  | .ex sort body => .ex sort ((subst (Sub.lift sort sigma)) body)
  | .call name arguments =>
      .call name (fun i => DataExpr.subst sigma (arguments i))

end PropositionExpr

namespace ResourceExpr

variable {definitions : DefinitionSignature S signature}

def rename {scope W : List S} (rho : Ren scope W)
    (expression : ResourceExpr definitions scope) :
    ResourceExpr definitions W :=
  match expression with
  | .atom symbol arguments =>
      .atom symbol (fun i => DataExpr.rename rho (arguments i))
  | .one => .one
  | .tensor left right => .tensor (rename rho left) (rename rho right)
  | .lolli antecedent consequent =>
      .lolli (rename rho antecedent) (rename rho consequent)
  | .call name arguments =>
      .call name (fun i => DataExpr.rename rho (arguments i))

def subst {scope W : List S} (sigma : Sub signature scope W)
    (expression : ResourceExpr definitions scope) :
    ResourceExpr definitions W :=
  match expression with
  | .atom symbol arguments =>
      .atom symbol (fun i => DataExpr.subst sigma (arguments i))
  | .one => .one
  | .tensor left right => .tensor (subst sigma left) (subst sigma right)
  | .lolli antecedent consequent =>
      .lolli (subst sigma antecedent) (subst sigma consequent)
  | .call name arguments =>
      .call name (fun i => DataExpr.subst sigma (arguments i))

end ResourceExpr

end Logic.Reasoning
