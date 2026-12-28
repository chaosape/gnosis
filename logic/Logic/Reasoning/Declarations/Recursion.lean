import Logic.Reasoning.DataInduction

/-! Syntax for terminating recursion on one generated finite-tree sort.

A definition selects one ordinary R function symbol and marks one of its
arguments as recursive. Every other argument has a static parameter type.
One right-hand side is required for every constructor of the recursive
sort, so cases are exhaustive and nonoverlapping. Calls to the selected
function may recur only on a direct constructor child. Other function calls
are retained as helper calls and are checked only for the same recursion
condition. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

namespace Var

/-- Select an entry by its position in a scope. This is the same variable
layout as `inPrefix` with no remaining tail scope, stated without an append
that must reduce through dependent typing. -/
def indexed : (scope : List S) ->
    (index : Fin scope.length) -> Var scope scope[index]
  | [], index => nomatch index
  | sort :: rest, index =>
      Fin.cases (.head sort)
        (fun older => .tail sort (Var.indexed rest older)) index

end Var

/-- A partition of a function's displayed arguments into static parameters
and exactly one structural recursive argument. -/
structure ArgumentPlan (function : signature.Function) (recursiveSort : S) where
  parameterSorts : List S
  recursiveArgument : Fin (signature.functionArguments function).length
  recursive_sort :
    (signature.functionArguments function)[recursiveArgument] = recursiveSort
  role : (i : Fin (signature.functionArguments function).length) ->
    Option (Fin parameterSorts.length)
  role_recursive : role recursiveArgument = none
  role_other_none : forall i, role i = none -> i = recursiveArgument
  role_sorted : forall i parameter (_selected : role i = some parameter),
    (signature.functionArguments function)[i] = parameterSorts[parameter]
  parameterArgument : Fin parameterSorts.length ->
    Fin (signature.functionArguments function).length
  role_parameter : forall parameter,
    role (parameterArgument parameter) = some parameter
  role_injective : forall left right parameter,
    role left = some parameter -> role right = some parameter -> left = right

namespace ArgumentPlan

variable {function : signature.Function} {recursiveSort : S}
variable (plan : ArgumentPlan function recursiveSort)

/-- One argument of `function recursive parameters`, selected by the plan.
This named selector keeps proof-dependent argument inspection out of callers. -/
def callArgument {V : List S}
    (recursive : Term signature V recursiveSort)
    (parameters : (parameter : Fin plan.parameterSorts.length) ->
      Term signature V plan.parameterSorts[parameter])
    (i : Fin (signature.functionArguments function).length) :
    Term signature V (signature.functionArguments function)[i] :=
  match selected : plan.role i with
  | some parameter =>
      let sorted := plan.role_sorted i parameter selected
      cast (congrArg (Term signature V) sorted.symm)
        (parameters parameter)
  | none =>
      let equalIndex := plan.role_other_none i selected
      let recursiveAt : (signature.functionArguments function)[i] =
          recursiveSort := by
        cases equalIndex
        exact plan.recursive_sort
      cast (congrArg (Term signature V) recursiveAt.symm)
        recursive

/-- Build the call `function recursive parameters`. The recursive argument
is inserted at its declared position and every static parameter is inserted
at its recorded position. -/
def callTerm {V : List S}
    (recursive : Term signature V recursiveSort)
    (parameters : (parameter : Fin plan.parameterSorts.length) ->
      Term signature V plan.parameterSorts[parameter]) :
    Term signature V (signature.functionResult function) :=
  Term.apply function (plan.callArgument recursive parameters)

/-- Substitution commutes with assembling a displayed function call. -/
theorem callTerm_subst {V W : List S} (sigma : Sub signature V W)
    (recursive : Term signature V recursiveSort)
    (parameters : (parameter : Fin plan.parameterSorts.length) ->
      Term signature V plan.parameterSorts[parameter]) :
    Term.subst sigma (plan.callTerm recursive parameters) =
      plan.callTerm (Term.subst sigma recursive)
        (fun parameter => Term.subst sigma (parameters parameter)) := by
  unfold callTerm callArgument
  simp only [Term.subst]
  congr 1
  funext index
  split
  next parameter selected =>
      rw [Term.subst_cast
        (same := (plan.role_sorted index parameter selected).symm)]
  next selected =>
      let recursiveAt : (signature.functionArguments function)[index] =
          recursiveSort := by
        cases plan.role_other_none index selected
        exact plan.recursive_sort
      rw [Term.subst_cast (same := recursiveAt.symm)]

end ArgumentPlan

/-- A nonrecursive equation for one constructor of the recursive sort.
Constructor fields precede all static parameters in the right-hand scope. -/
structure Equation (description : DataDescription S signature)
    (definition : signature.Function) (recursiveSort : S)
    (plan : ArgumentPlan definition recursiveSort)
    (constructor : description.ConstructorAt recursiveSort) where
  right : Term signature
    (description.grammar.fields constructor ++
      plan.parameterSorts)
    (signature.functionResult definition)

/-- A complete equation set for one recursive R function.

The equation field is a function over all constructors of `recursiveSort`.
There is no accepted definition with a missing constructor case. A duplicate
case cannot be represented because constructors retain their explicit names
and distinct constructors are disjoint. -/
structure FunctionDefinition (description : DataDescription S signature) where
  function : signature.Function
  recursiveSort : S
  plan : ArgumentPlan function recursiveSort
  equation : forall constructor : description.ConstructorAt recursiveSort,
    Equation description function recursiveSort plan constructor

namespace FunctionDefinition

variable {description : DataDescription S signature}
variable (definition : FunctionDefinition description)

/-- The displayed field scope of one equation. -/
abbrev fieldScope (constructor : description.ConstructorAt
    definition.recursiveSort) : List S :=
  description.grammar.fields constructor ++ definition.plan.parameterSorts

/-- A defined symbol is distinct from every constructor. This separate
check matters for combining interpretations. Structural descent by itself
says nothing about which symbol is being defined. -/
def DisjointHead : Prop :=
  forall c, definition.function = description.function c -> False

/-- A checked direct recursive child occurrence in an equation body. The
chosen constructor field has the recursive result sort, and the argument is
exactly that field variable, not an arbitrary term denoting a descendant. -/
structure DirectChild (constructor : description.ConstructorAt
    definition.recursiveSort)
    (term : Term signature (definition.fieldScope constructor)
      (signature.functionArguments definition.function)[
        definition.plan.recursiveArgument]) where
  index : Fin (description.grammar.fields constructor).length
  sameSort : (description.grammar.fields constructor)[index] =
    definition.recursiveSort
  term_eq : term = cast (congrArg
    (Term signature (definition.fieldScope constructor))
    (sameSort.trans definition.plan.recursive_sort.symm))
    (.var (Var.inPrefix (V := definition.plan.parameterSorts)
      (description.grammar.fields constructor) index))

/-- Terms in an equation body whose calls to the selected function recur
only on direct fields. Variables and ordinary helper calls remain allowed. -/
inductive StrictBody {constructor : description.ConstructorAt
      definition.recursiveSort} :
    {sort : S} ->
      Term signature (definition.fieldScope constructor) sort -> Type where
  | var {sort : S}
      (entry : Var (definition.fieldScope constructor) sort) :
      StrictBody (.var entry)
  | other {symbol : signature.Function}
      (different : (symbol = definition.function) -> False)
      (arguments : (i : Fin (signature.functionArguments symbol).length) ->
        Term signature (definition.fieldScope constructor)
          (signature.functionArguments symbol)[i])
      (argumentsStrict : forall i, StrictBody (arguments i)) :
      StrictBody (.apply symbol arguments)
  | self
      (arguments : (i : Fin
          (signature.functionArguments definition.function).length) ->
        Term signature (definition.fieldScope constructor)
          (signature.functionArguments definition.function)[i])
      (argumentsStrict : forall i, StrictBody (arguments i))
      (recursiveChild : definition.DirectChild constructor
        (arguments definition.plan.recursiveArgument)) :
      StrictBody (.apply definition.function arguments)

/-- The call-graph condition for helper definitions. Every call to a function
other than the definition being checked must decrease a shared function rank.
Direct self-calls are separate because their termination came from
`StrictBody`. `rank` must be one shared map for every definition in a program. -/
inductive HelperOrdered (rank : signature.Function -> Nat)
    (bound : signature.Function) :
    {V : List S} -> {sort : S} -> Term signature V sort -> Prop where
  | var {V : List S} {sort : S}
      (entry : Var V sort) :
      HelperOrdered rank bound (.var entry)
  | other {V : List S} {sort : S} {symbol : signature.Function}
      (different : (symbol = bound) -> False)
      (decreases : rank symbol < rank bound)
      (arguments : (index : Fin (signature.functionArguments symbol).length) ->
        Term signature V (signature.functionArguments symbol)[index])
      (ordered : forall index,
        HelperOrdered rank bound (arguments index)) :
      HelperOrdered rank bound (.apply symbol arguments)
  | self {V : List S} {sort : S}
      (arguments : (index : Fin
        (signature.functionArguments bound).length) ->
          Term signature V (signature.functionArguments bound)[index])
      (ordered : forall index,
        HelperOrdered rank bound (arguments index)) :
      HelperOrdered rank bound (.apply bound arguments)

/-- All function symbols in head position anywhere in a term. The explicit
recursor traverses function-indexed arguments without imposing a bogus size
measure on the argument functions. -/
noncomputable def Term.symbols {V : List S} {sort : S} :
    Term signature V sort -> List signature.Function :=
  Term.rec (motive := fun _ _ => List signature.Function)
    (fun _ => [])
    (fun symbol _arguments induction =>
      symbol :: (List.finRange
        (signature.functionArguments symbol).length).flatMap
          (fun index => induction index))

def TermOccurs (symbol : signature.Function) {V : List S} {sort : S}
    (term : Term signature V sort) : Prop :=
  Membership.mem (Term.symbols term) symbol

theorem HelperOrdered.decrease_of_occurs {rank : signature.Function -> Nat}
    {bound symbol : signature.Function} {V : List S} {sort : S}
    {term : Term signature V sort}
    (ordered : HelperOrdered rank bound term)
    (occurs : TermOccurs symbol term)
    (different : (symbol = bound) -> False) :
    rank symbol < rank bound := by
  induction ordered generalizing symbol with
  | var entry =>
      simp only [TermOccurs, Term.symbols, List.not_mem_nil] at occurs
  | other _ decreases arguments ordered induction =>
      simp only [TermOccurs, Term.symbols, List.mem_cons,
        List.mem_flatMap, List.mem_finRange] at occurs
      cases occurs with
      | inl same =>
          cases same
          exact decreases
      | inr existsIndex =>
          cases existsIndex with
          | intro index inner =>
              cases inner with
              | intro _ membership =>
                  exact induction index membership different
  | self arguments ordered induction =>
      simp only [TermOccurs, Term.symbols, List.mem_cons,
        List.mem_flatMap, List.mem_finRange] at occurs
      cases occurs with
      | inl same => exact False.elim (different same)
      | inr existsIndex =>
          cases existsIndex with
          | intro index inner =>
              cases inner with
              | intro _ membership =>
                  exact induction index membership different

/-- Checked evidence that every equation obeys the structural recursion
condition for every constructor. -/
structure StrictDefinition where
  strict : forall constructor,
    definition.StrictBody (definition.equation constructor).right

end FunctionDefinition

end Logic.Reasoning
