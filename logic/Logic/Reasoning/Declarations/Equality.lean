import Logic.Reasoning.Declarations.Data

/-! Executable equality for generated finite trees.

A tree is serialized to its constructor tag and an ordered list of serialized
children. Constructor-tag injectivity makes this serialization injective on
each generated sort. Equality of serialized values is therefore an executable
decision procedure proved to accept exactly equal trees. It does not decide
arbitrary reasoning propositions. -/

namespace Logic.Reasoning.Data

variable {Kind : Type}

namespace Tree

/-- Finite serialized form of generated trees. -/
inductive Code where
  | node (tag : Nat) (children : List Code)

mutual

def Code.decEq : (left right : Code) -> Decidable (left = right)
  | .node leftTag leftChildren, .node rightTag rightChildren =>
      match Nat.decEq leftTag rightTag with
      | .isFalse different =>
          .isFalse (by
            intro equal
            injection equal with tags
            exact different tags)
      | .isTrue sameTag =>
          match Code.listsDecEq leftChildren rightChildren with
          | .isFalse different =>
              .isFalse (by
                intro equal
                injection equal with tags children
                exact different children)
          | .isTrue sameChildren =>
              .isTrue (by rw [sameTag, sameChildren])

def Code.listsDecEq : (left right : List Code) -> Decidable (left = right)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro equal; cases equal)
  | _ :: _, [] => isFalse (by intro equal; cases equal)
  | left :: leftRest, right :: rightRest =>
      match Code.decEq left right with
      | .isFalse different =>
          .isFalse (by
            intro equal
            injection equal with heads tails
            exact different heads)
      | .isTrue sameHead =>
          match Code.listsDecEq leftRest rightRest with
          | .isFalse different =>
              .isFalse (by
                intro equal
                injection equal with heads tails
                exact different tails)
          | .isTrue sameTail =>
              .isTrue (by rw [sameHead, sameTail])

end

instance Code.decidableEq : DecidableEq Code := Code.decEq

/-- Executable equality on serialized values. -/
def Code.equal (left right : Code) : Bool :=
  decide (left = right)

/-- The serialized equality test accepts exactly equality of codes. -/
theorem Code.equal_eq_true_iff (left right : Code) :
    Code.equal left right = true <-> left = right := by
  simp [Code.equal]

/-- Serialize every constructor application together with its ordered
children. -/
def encode (grammar : Grammar Kind) :
    {sort : Kind} -> Tree grammar sort -> Code :=
  Tree.fold grammar (fun _ => Code) (fun constructor children =>
    .node (grammar.constructorId constructor)
      (List.ofFn fun index => children index))

theorem encode_node (grammar : Grammar Kind) {sort : Kind}
    (constructor : grammar.Constructor sort)
    (children : (index : Fin (grammar.fields constructor).length) ->
      Tree grammar (grammar.fields constructor)[index]) :
    encode grammar (.node constructor children) =
      .node (grammar.constructorId constructor)
        (List.ofFn fun index => encode grammar (children index)) := rfl

/-- The serialization uniquely determines a generated tree of its sort. -/
theorem encode_injective (grammar : Grammar Kind) :
    forall {sort : Kind} (left right : Tree grammar sort),
      encode grammar left = encode grammar right -> left = right := by
  intro sort left
  induction left with
  | node leftConstructor leftChildren induction =>
      intro right
      cases right with
      | node rightConstructor rightChildren =>
          intro equalCodes
          rw [encode_node, encode_node] at equalCodes
          injection equalCodes with tagEqual childrenEqual
          have constructorEqual : leftConstructor = rightConstructor :=
            grammar.constructorId_injective tagEqual
          cases constructorEqual
          congr 1
          funext index
          have childrenFunctions :
              (fun childIndex => encode grammar (leftChildren childIndex)) =
                (fun childIndex => encode grammar (rightChildren childIndex)) := by
            funext childIndex
            have memberEqual := congrArg
              (fun values : List Code => values[childIndex.val]?)
              childrenEqual
            simpa using memberEqual
          have childCodesEqual :
              encode grammar (leftChildren index) =
                encode grammar (rightChildren index) := congrFun childrenFunctions index
          exact induction index (rightChildren index) childCodesEqual

variable (grammar : Grammar Kind)

/-- Executable equality of generated finite trees. -/
def equal {sort : Kind} (left right : Tree grammar sort) : Bool :=
  decide (encode grammar left = encode grammar right)

/-- The Boolean equality test accepts exactly generated-tree equality. -/
theorem equal_eq_true_iff {sort : Kind}
    (left right : Tree grammar sort) :
    equal grammar left right = true <-> left = right := by
  unfold equal
  rw [decide_eq_true_iff]
  constructor
  case mp => exact encode_injective grammar left right
  case mpr =>
    intro equalTrees
    rw [equalTrees]

end Tree

end Logic.Reasoning.Data
