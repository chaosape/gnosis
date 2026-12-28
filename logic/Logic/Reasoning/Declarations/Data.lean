import Init

/-! Generated finite data for the next R extension.

This module checks the reusable semantic kernel for structural data.  It
does not add a constructor to `Form` or `Derives`: the current R model class
allows arbitrary carriers, so induction over a generated carrier is not yet
sound there.  The admitted objects here have exactly the generated finite
tree carriers below. -/

namespace Logic.Reasoning.Data

/-- A finite many-sorted constructor signature.  Every field is an immediate
recursive child of the constructor's result sort.  The stored identifiers
make constructor identity explicit even when two constructors share a sort. -/
structure Grammar (Kind : Type) where
  Constructor : Kind -> Type
  constructorId : {sort : Kind} -> Constructor sort -> Nat
  constructorId_injective : forall {sort : Kind}
    {left right : Constructor sort},
      constructorId left = constructorId right -> left = right
  fields : {sort : Kind} -> Constructor sort -> List Kind

section Generated

variable {Kind : Type} (grammar : Grammar Kind)

/-- The generated finite trees.  A constructor stores one child for every
field, and every field type is another generated tree. -/
inductive Tree : Kind -> Type where
  | node {sort : Kind} (constructor : grammar.Constructor sort)
      (children : (i : Fin (grammar.fields constructor).length) ->
        Tree (grammar.fields constructor)[i]) : Tree sort

namespace Tree

/-- Constructor identity as an observable finite tag. -/
def tag {sort : Kind} : Tree grammar sort -> Nat
  | .node constructor _ => grammar.constructorId constructor

theorem tag_node {sort : Kind} (constructor : grammar.Constructor sort)
    (children : (i : Fin (grammar.fields constructor).length) ->
      Tree grammar (grammar.fields constructor)[i]) :
    tag grammar (.node constructor children) =
      grammar.constructorId constructor := rfl

/-- Casting only the sort index of a generated tree preserves its tag. -/
theorem tag_cast {left right : Kind} (same : left = right)
    (tree : Tree grammar left) :
    tag grammar (cast (congrArg (Tree grammar) same) tree) =
      tag grammar tree := by
  cases same
  rfl

/-- Every value is displayed by one constructor and its immediate children. -/
theorem coverage {sort : Kind} (value : Tree grammar sort) :
    exists (constructor : grammar.Constructor sort)
      (children : (i : Fin (grammar.fields constructor).length) ->
        Tree grammar (grammar.fields constructor)[i]),
      value = .node constructor children := by
  cases value with
  | node constructor children =>
      refine Exists.intro constructor ?_
      refine Exists.intro children ?_
      rfl

/-- Constructors with different identifiers produce disjoint values. -/
theorem disjoint {sort : Kind} {left right : grammar.Constructor sort}
    (different : (grammar.constructorId left = grammar.constructorId right) -> False)
    (leftChildren : (i : Fin (grammar.fields left).length) ->
      Tree grammar (grammar.fields left)[i])
    (rightChildren : (i : Fin (grammar.fields right).length) ->
      Tree grammar (grammar.fields right)[i]) :
    (.node left leftChildren : Tree grammar sort) =
      .node right rightChildren -> False := by
  intro equal
  apply different
  exact (tag_node grammar left leftChildren).symm.trans
    ((congrArg (tag grammar) equal).trans (tag_node grammar right rightChildren))

/-- Equality of decorated constructors determines equality of their names. -/
theorem constructor_eq_of_eq {sort : Kind}
    {left right : grammar.Constructor sort}
    {leftChildren : (i : Fin (grammar.fields left).length) ->
      Tree grammar (grammar.fields left)[i]}
    {rightChildren : (i : Fin (grammar.fields right).length) ->
      Tree grammar (grammar.fields right)[i]}
    (equal : (.node left leftChildren : Tree grammar sort) =
      .node right rightChildren) : left = right := by
  apply grammar.constructorId_injective
  exact (tag_node grammar left leftChildren).symm.trans
    ((congrArg (tag grammar) equal).trans (tag_node grammar right rightChildren))

/-- With its constructor fixed, a tree is determined by its child family. -/
theorem children_equal {sort : Kind} {constructor : grammar.Constructor sort}
    {leftChildren rightChildren :
      (i : Fin (grammar.fields constructor).length) ->
        Tree grammar (grammar.fields constructor)[i]}
    (equal : (.node constructor leftChildren : Tree grammar sort) =
      .node constructor rightChildren) : leftChildren = rightChildren := by
  cases equal
  rfl

/-- Structural recursion over the generated finite trees. -/
def fold (Motive : Kind -> Type)
    (step : forall {sort : Kind} (constructor : grammar.Constructor sort),
      ((i : Fin (grammar.fields constructor).length) ->
        Motive (grammar.fields constructor)[i]) -> Motive sort) :
    {sort : Kind} -> Tree grammar sort -> Motive sort
  | _, .node constructor children =>
      step constructor (fun i => fold Motive step (children i))

theorem fold_node (Motive : Kind -> Type)
    (step : forall {sort : Kind} (constructor : grammar.Constructor sort),
      ((i : Fin (grammar.fields constructor).length) ->
        Motive (grammar.fields constructor)[i]) -> Motive sort)
    {sort : Kind} (constructor : grammar.Constructor sort)
    (children : (i : Fin (grammar.fields constructor).length) ->
      Tree grammar (grammar.fields constructor)[i]) :
    fold grammar Motive step (.node constructor children) =
      step constructor (fun i => fold grammar Motive step (children i)) := rfl

/-- Generated trees satisfy structural induction with an induction hypothesis
for every immediate recursive child of a constructor. -/
theorem induction (Motive : forall sort : Kind, Tree grammar sort -> Prop)
    (step : forall {sort : Kind} (constructor : grammar.Constructor sort)
      (children : (i : Fin (grammar.fields constructor).length) ->
        Tree grammar (grammar.fields constructor)[i]),
      (forall i, Motive _ (children i)) ->
        Motive sort (.node constructor children)) :
    forall {sort : Kind} (value : Tree grammar sort), Motive sort value := by
  intro sort value
  induction value using Tree.rec with
  | node constructor children inductionHypothesis =>
      exact step constructor children (fun i => inductionHypothesis i)

end Tree

end Generated

namespace Natural

/-! Natural numbers as the first generated finite carrier. -/

inductive Code where
  | zero
  | successor (previous : Code)
  deriving DecidableEq

abbrev Kind := Unit

inductive Constructor where
  | zero
  | successor
  deriving DecidableEq

def constructorId : Constructor -> Nat
  | .zero => 0
  | .successor => 1

theorem constructorId_injective : forall {left right : Constructor},
    constructorId left = constructorId right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [constructorId] at equal
  all_goals rfl

abbrev grammar : Grammar Kind where
  Constructor := fun _ => Constructor
  constructorId := fun constructor => constructorId constructor
  constructorId_injective := constructorId_injective
  fields
    | .zero => []
    | .successor => [()]

def depth : Code -> Nat
  | .zero => 0
  | .successor previous => depth previous + 1

theorem depth_zero : depth .zero = 0 := rfl

theorem depth_successor (value : Code) :
    depth (.successor value) = depth value + 1 := rfl

/-- Structural induction specialized to the natural-number carrier. -/
theorem induction (Motive : Code -> Prop)
    (zeroCase : Motive .zero)
    (successorCase : forall value, Motive value -> Motive (.successor value)) :
    forall value, Motive value
  | .zero => zeroCase
  | .successor previous =>
      successorCase previous (induction Motive zeroCase successorCase previous)

end Natural

/-- Finite tags for the two proof modes. -/
inductive ModeTag where
  | full
  | free

def modeTag : ModeTag -> Nat
  | .full => 0
  | .free => 1

theorem modeTag_injective : forall {left right : ModeTag},
    modeTag left = modeTag right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [modeTag] at equal
  all_goals rfl

theorem modeTag_coverage (mode : ModeTag) :
    mode = .full \/ mode = .free := by
  cases mode <;> simp

/-- A small finite formula tree used by the first R data encodings. -/
inductive FormulaCode where
  | atom (label : Nat)
  | one
  | tensor (left right : FormulaCode)
  | lolli (left right : FormulaCode)

def FormulaCode.tag : FormulaCode -> Nat
  | .atom _ => 0
  | .one => 1
  | .tensor _ _ => 2
  | .lolli _ _ => 3

theorem FormulaCode.tag_constructor (left right : FormulaCode)
    (equal : left = right) : left.tag = right.tag := by
  rw [equal]

theorem FormulaCode.atom_ne_one (label : Nat) :
    FormulaCode.atom label = .one -> False := by
  intro equal
  have tags := congrArg FormulaCode.tag equal
  cases tags

theorem FormulaCode.atom_eq_atom_iff (left right : Nat) :
    FormulaCode.atom left = FormulaCode.atom right <-> left = right := by
  constructor
  case mp =>
    intro equal
    injection equal
  case mpr =>
    intro equal
    rw [equal]

/-- Lists over formula codes. Cons and nil are disjoint and cons is injective
on both its fields. -/
inductive FormulaList where
  | nil
  | cons (head : FormulaCode) (tail : FormulaList)

def FormulaList.tag : FormulaList -> Nat
  | .nil => 0
  | .cons _ _ => 1

theorem FormulaList.nil_ne_cons (head : FormulaCode) (tail : FormulaList) :
    FormulaList.nil = .cons head tail -> False := by
  intro equal
  have tags := congrArg FormulaList.tag equal
  cases tags

theorem FormulaList.cons_injective {headLeft headRight : FormulaCode}
    {tailLeft tailRight : FormulaList}
    (equal : FormulaList.cons headLeft tailLeft = .cons headRight tailRight) :
    headLeft = headRight /\ tailLeft = tailRight := by
  injection equal
  constructor <;> assumption

/-- Finite evidence trees for three representative proof shapes. Side
evidence remains separate from a proof-tree height. -/
inductive EvidenceCode where
  | identity
  | exchange
  | tensorRight
  | cut (left right : EvidenceCode)

def EvidenceCode.tag : EvidenceCode -> Nat
  | .identity => 0
  | .exchange => 1
  | .tensorRight => 2
  | .cut _ _ => 3

theorem EvidenceCode.tag_preserved (left right : EvidenceCode)
    (equal : left = right) : left.tag = right.tag := by
  rw [equal]

theorem EvidenceCode.identity_ne_exchange :
    EvidenceCode.identity = .exchange -> False := by
  intro equal
  have tags := congrArg EvidenceCode.tag equal
  cases tags

theorem EvidenceCode.cut_injective {leftLeft leftRight : EvidenceCode}
    {rightLeft rightRight : EvidenceCode}
    (equal : EvidenceCode.cut leftLeft rightLeft =
      .cut leftRight rightRight) :
    leftLeft = leftRight /\ rightLeft = rightRight := by
  injection equal
  constructor <;> assumption

end Logic.Reasoning.Data
