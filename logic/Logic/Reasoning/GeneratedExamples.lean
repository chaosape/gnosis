import Logic.Reasoning.GeneratedSoundness

/-! A concrete generated natural-number signature, its finite-tree model,
and its consistency theorem. This is an example of the R11 boundary, not a
new primitive natural-number sort in ordinary R. -/

namespace Logic.Reasoning.GeneratedExamples

open Logic.Reasoning

inductive ValueSort where
  | number
  deriving DecidableEq

inductive Function where
  | zero
  | successor
  deriving DecidableEq

def functionId : Function -> Nat
  | .zero => 0
  | .successor => 1

theorem functionId_injective : forall {left right : Function},
    functionId left = functionId right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [functionId] at equal
  all_goals rfl

def signature : Signature ValueSort where
  Function := Function
  Relation := Empty
  functionId := functionId
  relationId := fun relation => nomatch relation
  functionArguments
    | .zero => []
    | .successor => [.number]
  functionResult := fun _ => .number
  relationArguments := fun relation => nomatch relation
  functionId_injective := functionId_injective
  relationId_injective := by
    intro relation left right
    cases relation

inductive Constructor where
  | zero
  | successor
  deriving DecidableEq

def constructorFunction : Constructor -> Function
  | .zero => .zero
  | .successor => .successor

theorem constructorFunction_injective : forall {left right : Constructor},
    constructorFunction left = constructorFunction right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [constructorFunction] at equal
  all_goals rfl

def description : DataDescription ValueSort signature where
  Constructor := Constructor
  function := constructorFunction
  function_injective := constructorFunction_injective

abbrev Code := Data.Tree description.grammar ValueSort.number

def zeroConstructor : description.ConstructorAt ValueSort.number :=
  { val := .zero, property := rfl }

def successorConstructor : description.ConstructorAt ValueSort.number :=
  { val := .successor, property := rfl }

def zero : Code :=
  Data.Tree.node zeroConstructor (fun i => nomatch i)

def successor (previous : Code) : Code :=
  Data.Tree.node successorConstructor (fun _ => previous)

def oneWorld : KripkeFrame where
  World := Unit
  le := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial

def treeModel : KripkeModel ValueSort signature where
  frame := oneWorld
  Carrier := fun _ => Code
  functionInterpretation := fun function arguments =>
    match function with
    | .zero => Data.Tree.node zeroConstructor arguments
    | .successor => Data.Tree.node successorConstructor arguments
  relationInterpretation := fun relation => nomatch relation
  relation_monotone := by
    intro relation
    cases relation

def treeRealization : DataRealization description treeModel where
  carrierEquiv := fun _ =>
    { toFun := fun value => value
      invFun := fun value => value
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor_agrees := by
    intro constructor arguments
    cases constructor with
    | zero => rfl
    | successor => rfl

def reflexiveMotive : forall sort : ValueSort,
    Form signature (sort :: []) :=
  fun _ => .eq (.var (Var.head (V := []) ValueSort.number))
    (.var (Var.head (V := []) ValueSort.number))

/-- The induction constructor is usable in R: every generated natural number
equals itself. Each displayed constructor case is closed by an ordinary R
rule, and the zero and successor cases are both present. -/
theorem natural_reflexivity :
    GeneratedDerives description .free []
      (.all ValueSort.number (reflexiveMotive ValueSort.number)) := by
  apply GeneratedDerives.induct reflexiveMotive
    (target := ValueSort.number)
  intro constructor
  cases constructor with
  | zero =>
      dsimp [description]
      rw [Form.inductionCase_eq]
      apply GeneratedDerives.core
      apply Derives.eqRefl
  | successor =>
      dsimp [description]
      rw [Form.inductionCase_eq]
      apply GeneratedDerives.core
      apply Derives.allIntro ValueSort.number
      apply Derives.impIntro
      apply Derives.eqRefl

/-- A formula at one parameter scope used to test binder weakening in a
motive and both syntax actions on generated induction. -/
def parameterFormula : Form signature [ValueSort.number] :=
  .eq (.var (Var.head (V := []) ValueSort.number))
    (.var (Var.head (V := []) ValueSort.number))

/-- A motive that mentions an older parameter while ignoring the newly
bound number. It therefore observes how maps are lifted under induction. -/
def parameterMotive : forall sort : ValueSort,
    Form signature (sort :: [ValueSort.number]) := fun sort =>
  .eq
    (.var (Var.tail sort (Var.head (V := []) ValueSort.number)))
    (.var (Var.tail sort (Var.head (V := []) ValueSort.number)))

/-- From one reusable parameter equality, generated induction proves the
same equality for every newly quantified number. -/
theorem parameter_induction :
    GeneratedDerives description .free [parameterFormula]
      (.all ValueSort.number (parameterMotive ValueSort.number)) := by
  apply GeneratedDerives.induct parameterMotive
    (target := ValueSort.number)
  intro constructor
  cases constructor with
  | zero =>
      apply GeneratedDerives.core
      change Derives signature .free [parameterFormula] parameterFormula
      exact .hyp
        (List.Mem.head [] : List.Mem parameterFormula [parameterFormula])
  | successor =>
      apply GeneratedDerives.core
      change Derives signature .free [parameterFormula]
        (.all ValueSort.number
          (.imp
            (Form.rename (Ren.weaken ValueSort.number) parameterFormula)
            (Form.rename (Ren.weaken ValueSort.number) parameterFormula)))
      apply Derives.allIntro ValueSort.number
      apply Derives.impIntro
      exact .hyp (.tail _ (.head _))

/-- Rename the sole parameter to the second position of a two-parameter
scope. The new induction variable stays first, so this checks lifting in
the generated motive and every constructor case. -/
def shiftParameter :
    Ren [ValueSort.number] [ValueSort.number, ValueSort.number] :=
  fun _ _ => .tail ValueSort.number (.head ValueSort.number)

theorem parameter_renaming :
    GeneratedDerives description .free
      (Form.renameList shiftParameter [parameterFormula])
      (Form.rename shiftParameter
        (.all ValueSort.number (parameterMotive ValueSort.number))) :=
  GeneratedDerives.rename shiftParameter parameter_induction

/-- Substitute zero for the parameter. Both the reusable assumption and
the motive below the universal binder acquire the zero term. -/
def parameterToZero : Sub signature [ValueSort.number] [] :=
  fun _ _ => Form.constructorTerm (V := []) description zeroConstructor

theorem parameter_substitution :
    GeneratedDerives description .free
      (Form.substList parameterToZero [parameterFormula])
      (Form.subst parameterToZero
        (.all ValueSort.number (parameterMotive ValueSort.number))) :=
  GeneratedDerives.subst parameterToZero parameter_induction

/-- Generated induction is sound in the intended natural-tree model. -/
theorem intended_model_soundness {mode : RMode}
    {H : List (Form signature [])} {formula : Form signature []}
    (proof : GeneratedDerives description mode H formula) :
    forall world (environment : Env treeModel []),
      Satisfies treeModel world environment H ->
      Form.Forces treeModel world environment formula :=
  GeneratedDerives.soundness (description := description)
    proof treeModel treeRealization

/-- The generated natural-number theory is consistent in free and full mode. -/
theorem consistent (mode : RMode)
    (proof : GeneratedDerives description mode
      ([] : List (Form signature [])) (.false (V := []))) : False :=
  let environment : Env treeModel [] := fun _ entry => by cases entry
  GeneratedDerives.soundness (description := description)
    proof treeModel treeRealization () environment (by
    intro formula member
    cases member)

end Logic.Reasoning.GeneratedExamples
