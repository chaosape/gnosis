import Logic.Reasoning.Specification.Propositional.PermutationLift
import Logic.Reasoning.Declarations.JointRecursion

/-! A joint generated-tree interpretation for all four permutation passes.
The four unary definitions share one data realization and one model. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

/-- The four passes indexed by the finite family. -/
def passOfIndex : Fin 4 -> Pass
  | Fin.mk 0 _ => .source
  | Fin.mk 1 _ => .target
  | Fin.mk 2 _ => .actual
  | Fin.mk 3 _ => .expected

def indexOfPass : Pass -> Fin 4
  | .source => 0
  | .target => 1
  | .actual => 2
  | .expected => 3

def passIndex : Pass -> Fin 8
  | .source => 0
  | .target => 1
  | .actual => 2
  | .expected => 3

theorem indexOfPass_passOfIndex :
    (index : Fin 4) -> indexOfPass (passOfIndex index) = index
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

theorem passOfIndex_indexOfPass :
    (pass : Pass) -> passOfIndex (indexOfPass pass) = pass
  | .source => rfl
  | .target => rfl
  | .actual => rfl
  | .expected => rfl

theorem passOfIndex_injective : Function.Injective passOfIndex := by
  intro left right equal
  have leftInverse := indexOfPass_passOfIndex left
  have rightInverse := indexOfPass_passOfIndex right
  rw [equal] at leftInverse
  exact leftInverse.symm.trans rightInverse

inductive FamilyEntry where
  | pass : Pass -> FamilyEntry
  | projection : BranchProjection -> FamilyEntry

def entryOfIndex : Fin 8 -> FamilyEntry
  | Fin.mk 0 _ => .pass .source
  | Fin.mk 1 _ => .pass .target
  | Fin.mk 2 _ => .pass .actual
  | Fin.mk 3 _ => .pass .expected
  | Fin.mk 4 _ => .projection .left
  | Fin.mk 5 _ => .projection .right
  | Fin.mk 6 _ => .projection .actual
  | Fin.mk 7 _ => .projection .expected

def indexOfEntry : FamilyEntry -> Fin 8
  | .pass .source => 0
  | .pass .target => 1
  | .pass .actual => 2
  | .pass .expected => 3
  | .projection .left => 4
  | .projection .right => 5
  | .projection .actual => 6
  | .projection .expected => 7

theorem indexOfEntry_entryOfIndex :
    (index : Fin 8) -> indexOfEntry (entryOfIndex index) = index
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl

theorem entryOfIndex_injective : Function.Injective entryOfIndex := by
  intro left right equal
  have leftInverse := indexOfEntry_entryOfIndex left
  have rightInverse := indexOfEntry_entryOfIndex right
  rw [equal] at leftInverse
  exact leftInverse.symm.trans rightInverse

def entryFunction : FamilyEntry -> Fn
  | .pass pass => .inr pass
  | .projection projection => .project projection

theorem entryFunction_injective : Function.Injective entryFunction := by
  intro left right equal
  cases left with
  | pass leftPass =>
      cases right with
      | pass rightPass =>
          have same : leftPass = rightPass :=
            Fn.inr.inj (by simpa [entryFunction] using equal)
          rw [same]
      | projection rightProjection =>
          simp [entryFunction] at equal
  | projection leftProjection =>
      cases right with
      | pass rightPass =>
          simp [entryFunction] at equal
      | projection rightProjection =>
          have same : leftProjection = rightProjection :=
            Fn.project.inj (by simpa [entryFunction] using equal)
          rw [same]

abbrev treeNil : Data.Tree grammar.grammar ctx :=
  .node ({ val := .original .contextNil, property := rfl } : grammar.ConstructorAt ctx)
    (fun index => nomatch index)

abbrev treeCons (head : Data.Tree grammar.grammar item) (tail : Data.Tree grammar.grammar ctx) :
    Data.Tree grammar.grammar ctx :=
  .node ({ val := .original .contextCons, property := rfl } : grammar.ConstructorAt ctx)
    (fun | Fin.mk 0 _ => head | Fin.mk 1 _ => tail)

abbrev treeLeaf : Data.Tree grammar.grammar Kind.joins :=
  .node ({ val := .leaf, property := rfl } : grammar.ConstructorAt Kind.joins)
    (fun index => nomatch index)

abbrev treeBranch (left right : Data.Tree grammar.grammar ctx)
    (actual expected : Data.Tree grammar.grammar Kind.joins) :
    Data.Tree grammar.grammar Kind.joins :=
  .node ({ val := .branch, property := rfl } : grammar.ConstructorAt Kind.joins)
    (fun | Fin.mk 0 _ => left | Fin.mk 1 _ => right
         | Fin.mk 2 _ => actual | Fin.mk 3 _ => expected)

structure TreeOutputs where
  source : Data.Tree grammar.grammar ctx
  target : Data.Tree grammar.grammar ctx
  actual : Data.Tree grammar.grammar Kind.joins
  expected : Data.Tree grammar.grammar Kind.joins

def finSum : (length : Nat) -> (Fin length -> Nat) -> Nat
  | 0, _ => 0
  | length + 1, values => values 0 + finSum length (fun index => values index.succ)

theorem finSum_bound (length : Nat) (values : Fin length -> Nat)
    (index : Fin length) : values index <= finSum length values := by
  induction length with
  | zero => exact Fin.elim0 index
  | succ length induction =>
      refine Fin.cases ?_ ?_ index
      next =>
        dsimp [finSum]
        omega
      next =>
        intro older
        dsimp [finSum]
        have := induction (fun current => values current.succ) older
        omega

def treeSize : {sort : Kind} -> Data.Tree grammar.grammar sort -> Nat :=
  Data.Tree.fold grammar.grammar (fun _ => Nat)
    (fun constructor children =>
      1 + finSum (grammar.grammar.fields constructor).length children)

theorem treeSize_node {sort : Kind}
    (constructor : grammar.ConstructorAt sort)
    (children : (index : Fin (grammar.grammar.fields constructor).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields constructor)[index]) :
    treeSize (Data.Tree.node constructor children) =
      1 + finSum (grammar.grammar.fields constructor).length
        (fun index => treeSize (children index)) := by
  unfold treeSize
  rw [Data.Tree.fold_node]

theorem treeSize_child_lt {sort : Kind}
    (constructor : grammar.ConstructorAt sort)
    (children : (index : Fin (grammar.grammar.fields constructor).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields constructor)[index])
    (index : Fin (grammar.grammar.fields constructor).length) :
    treeSize (children index) <
      treeSize (Data.Tree.node constructor children) := by
  rw [treeSize_node]
  have bounded := finSum_bound (grammar.grammar.fields constructor).length
    (fun i => treeSize (children i)) index
  omega

/-- Canonical case analysis for a generated context tree.  Only the two
original list constructors can inhabit the context sort. -/
def foldContext {Motive : Type} (nilValue : Motive)
    (consValue : Data.Tree grammar.grammar item ->
      Data.Tree grammar.grammar ctx -> Motive -> Motive) :
    Data.Tree grammar.grammar ctx -> Motive
  | .node (constructor : grammar.ConstructorAt ctx) children =>
      match constructor with
      | { val := .original .contextNil, property := _ } => nilValue
      | { val := .original .contextCons, property := _ } =>
          consValue
            (children (Fin.mk 0 (by simp [fields])))
            (children (Fin.mk 1 (by simp [fields])))
            (foldContext nilValue consValue
              (children (Fin.mk 1 (by simp [fields]))))
      | { val := .original .modeFull, property := impossible } => nomatch impossible
      | { val := .original .modeFree, property := impossible } => nomatch impossible
      | { val := .original .labelZero, property := impossible } => nomatch impossible
      | { val := .original .labelSucc, property := impossible } => nomatch impossible
      | { val := .original .formulaAtom, property := impossible } => nomatch impossible
      | { val := .original .formulaOne, property := impossible } => nomatch impossible
      | { val := .original .formulaTensor, property := impossible } => nomatch impossible
      | { val := .original .formulaLolli, property := impossible } => nomatch impossible
      | { val := .original .formulaConj, property := impossible } => nomatch impossible
      | { val := .original .formulaPlus, property := impossible } => nomatch impossible
      | { val := .original .formulaTop, property := impossible } => nomatch impossible
      | { val := .original .formulaZero, property := impossible } => nomatch impossible
      | { val := .original .formulaBang, property := impossible } => nomatch impossible
      | { val := .empty, property := impossible } => nomatch impossible
      | { val := .keep, property := impossible } => nomatch impossible
      | { val := .swap, property := impossible } => nomatch impossible
      | { val := .trans, property := impossible } => nomatch impossible
      | { val := .leaf, property := impossible } => nomatch impossible
      | { val := .branch, property := impossible } => nomatch impossible
      | { val := .selectHere, property := impossible } => nomatch impossible
      | { val := .selectThere, property := impossible } => nomatch impossible
      | { val := .partEmpty, property := impossible } => nomatch impossible
      | { val := .partLeft, property := impossible } => nomatch impossible
      | { val := .partRight, property := impossible } => nomatch impossible
termination_by tree => treeSize tree
decreasing_by
  exact treeSize_child_lt
    { val := .original .contextCons, property := rfl } children (1 : Fin 2)

def appendTree (left right : Data.Tree grammar.grammar ctx) :
    Data.Tree grammar.grammar ctx :=
  foldContext right (fun head _tail tail => treeCons head tail) left

def treeNatZero : Data.Tree grammar.grammar (Kind.data .label) :=
  .node ({ val := .original .labelZero, property := rfl } : grammar.ConstructorAt _)
    (fun index => nomatch index)

def treeNatSucc (previous : Data.Tree grammar.grammar (Kind.data .label)) :
    Data.Tree grammar.grammar (Kind.data .label) :=
  .node ({ val := .original .labelSucc, property := rfl } : grammar.ConstructorAt _)
    (fun | Fin.mk 0 _ => previous)

def lengthTree (context : Data.Tree grammar.grammar ctx) :
    Data.Tree grammar.grammar (Kind.data .label) :=
  foldContext treeNatZero (fun _head _tail length => treeNatSucc length) context

def selectionSourceTree : Data.Tree grammar.grammar .selection ->
    Data.Tree grammar.grammar ctx
  | .node constructor children =>
      match constructor with
      | { val := .selectHere, property := _ } =>
          treeCons (children (0 : Fin 2)) (children (1 : Fin 2))
      | { val := .selectThere, property := _ } =>
          treeCons (children (0 : Fin 2))
            (selectionSourceTree (children (1 : Fin 2)))
      | _ => treeNil
termination_by tree => treeSize tree
decreasing_by
  exact treeSize_child_lt ({ val := .selectThere, property := rfl }) _ (1 : Fin 2)

def selectionSelectedTree : Data.Tree grammar.grammar .selection ->
    Data.Tree grammar.grammar item
  | .node constructor children =>
      match constructor with
      | { val := .selectHere, property := _ } => children (0 : Fin 2)
      | { val := .selectThere, property := _ } =>
          selectionSelectedTree (children (1 : Fin 2))
termination_by tree => treeSize tree
decreasing_by
  exact treeSize_child_lt ({ val := .selectThere, property := rfl }) _ (1 : Fin 2)

def selectionResidualTree : Data.Tree grammar.grammar .selection ->
    Data.Tree grammar.grammar ctx
  | .node constructor children =>
      match constructor with
      | { val := .selectHere, property := _ } => children (1 : Fin 2)
      | { val := .selectThere, property := _ } =>
          treeCons (children (0 : Fin 2))
            (selectionResidualTree (children (1 : Fin 2)))
      | _ => treeNil
termination_by tree => treeSize tree
decreasing_by
  exact treeSize_child_lt ({ val := .selectThere, property := rfl }) _ (1 : Fin 2)

def partitionSourceTree : Data.Tree grammar.grammar .partition ->
    Data.Tree grammar.grammar ctx
  | .node constructor children =>
      match constructor with
      | { val := .partEmpty, property := _ } => treeNil
      | { val := .partLeft, property := _ } =>
          treeCons (children (0 : Fin 2))
            (partitionSourceTree (children (1 : Fin 2)))
      | { val := .partRight, property := _ } =>
          treeCons (children (0 : Fin 2))
            (partitionSourceTree (children (1 : Fin 2)))
      | _ => treeNil
termination_by tree => treeSize tree
decreasing_by
  all_goals first
  | exact treeSize_child_lt ({ val := .partLeft, property := rfl }) _ (1 : Fin 2)
  | exact treeSize_child_lt ({ val := .partRight, property := rfl }) _ (1 : Fin 2)

def partitionLeftTree : Data.Tree grammar.grammar .partition ->
    Data.Tree grammar.grammar ctx
  | .node constructor children =>
      match constructor with
      | { val := .partEmpty, property := _ } => treeNil
      | { val := .partLeft, property := _ } =>
          treeCons (children (0 : Fin 2))
            (partitionLeftTree (children (1 : Fin 2)))
      | { val := .partRight, property := _ } =>
          partitionLeftTree (children (1 : Fin 2))
      | _ => treeNil
termination_by tree => treeSize tree
decreasing_by
  all_goals first
  | exact treeSize_child_lt ({ val := .partLeft, property := rfl }) _ (1 : Fin 2)
  | exact treeSize_child_lt ({ val := .partRight, property := rfl }) _ (1 : Fin 2)

def partitionRightTree : Data.Tree grammar.grammar .partition ->
    Data.Tree grammar.grammar ctx
  | .node constructor children =>
      match constructor with
      | { val := .partEmpty, property := _ } => treeNil
      | { val := .partLeft, property := _ } =>
          partitionRightTree (children (1 : Fin 2))
      | { val := .partRight, property := _ } =>
          treeCons (children (0 : Fin 2))
            (partitionRightTree (children (1 : Fin 2)))
      | _ => treeNil
termination_by tree => treeSize tree
decreasing_by
  all_goals first
  | exact treeSize_child_lt ({ val := .partLeft, property := rfl }) _ (1 : Fin 2)
  | exact treeSize_child_lt ({ val := .partRight, property := rfl }) _ (1 : Fin 2)

def evalTree (tree : Data.Tree grammar.grammar Kind.witness) : TreeOutputs :=
  match tree with
  | .node constructor children =>
      match constructor with
      | { val := .empty, property := _ } =>
          TreeOutputs.mk treeNil treeNil treeLeaf treeLeaf
      | { val := .keep, property := _ } =>
          let tail := evalTree (children (1 : Fin 2))
          TreeOutputs.mk
            (treeCons (children (0 : Fin 2)) tail.source)
            (treeCons (children (0 : Fin 2)) tail.target)
            tail.actual tail.expected
      | { val := .swap, property := _ } =>
          let tail := evalTree (children (2 : Fin 3))
          TreeOutputs.mk
            (treeCons (children (0 : Fin 3))
              (treeCons (children (1 : Fin 3)) tail.source))
            (treeCons (children (1 : Fin 3))
              (treeCons (children (0 : Fin 3)) tail.target))
            tail.actual tail.expected
      | { val := .trans, property := _ } =>
          let left := evalTree (children (1 : Fin 3))
          let right := evalTree (children (2 : Fin 3))
          TreeOutputs.mk left.source right.target
            (treeBranch left.target right.source left.actual right.actual)
            (treeBranch (children (0 : Fin 3)) (children (0 : Fin 3))
              left.expected right.expected)
      | { val := .original _, property := impossible } => nomatch impossible
      | { val := .leaf, property := impossible } => nomatch impossible
      | { val := .branch, property := impossible } => nomatch impossible
termination_by treeSize tree
decreasing_by
  all_goals
    first
    | exact treeSize_child_lt
        { val := .keep, property := rfl } children (1 : Fin 2)
    | exact treeSize_child_lt
        { val := .swap, property := rfl } children (2 : Fin 3)
    | exact treeSize_child_lt
        { val := .trans, property := rfl } children (1 : Fin 3)
    | exact treeSize_child_lt
        { val := .trans, property := rfl } children (2 : Fin 3)

def selectOutput (p : Pass) (outputs : TreeOutputs) :
    Data.Tree grammar.grammar p.result :=
  match p with
  | .source => outputs.source
  | .target => outputs.target
  | .actual => outputs.actual
  | .expected => outputs.expected

def evalBranchProjection (p : BranchProjection)
    (tree : Data.Tree grammar.grammar .joins) :
    Data.Tree grammar.grammar p.result :=
  match tree with
  | .node constructor children =>
      match constructor with
      | { val := .branch, property := _ } =>
          match p with
          | .left => children 0
          | .right => children 1
          | .actual => children 2
          | .expected => children 3
      | { val := .leaf, property := _ } =>
          match p with
          | .left | .right => treeNil
          | .actual | .expected => treeLeaf
      | { val := .original _, property := impossible } => nomatch impossible
      | { val := .empty, property := impossible } => nomatch impossible
      | { val := .keep, property := impossible } => nomatch impossible
      | { val := .swap, property := impossible } => nomatch impossible
      | { val := .trans, property := impossible } => nomatch impossible
      | { val := .selectHere, property := impossible } => nomatch impossible
      | { val := .selectThere, property := impossible } => nomatch impossible
      | { val := .partEmpty, property := impossible } => nomatch impossible
      | { val := .partLeft, property := impossible } => nomatch impossible
      | { val := .partRight, property := impossible } => nomatch impossible

def evalTreePass (p : Pass) (tree : Data.Tree grammar.grammar Kind.witness) :
    Data.Tree grammar.grammar p.result :=
  selectOutput p (evalTree tree)

private abbrev emptyNode : grammar.ConstructorAt Kind.witness :=
  { val := .empty, property := rfl }

private abbrev keepNode : grammar.ConstructorAt Kind.witness :=
  { val := .keep, property := rfl }

private abbrev swapNode : grammar.ConstructorAt Kind.witness :=
  { val := .swap, property := rfl }

private abbrev transNode : grammar.ConstructorAt Kind.witness :=
  { val := .trans, property := rfl }

@[simp] theorem evalTree_empty
    (result : grammar.resultSort .empty = Kind.witness)
    (children : (i : Fin (grammar.grammar.fields
      { val := .empty, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .empty, property := result })[i]) :
    evalTree (.node { val := .empty, property := result } children) =
      TreeOutputs.mk treeNil treeNil treeLeaf treeLeaf := by
  cases result
  conv =>
    lhs
    unfold evalTree

@[simp] theorem evalTree_keep
    (result : grammar.resultSort .keep = Kind.witness)
    (children : (i : Fin (grammar.grammar.fields
      { val := .keep, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .keep, property := result })[i]) :
    evalTree (.node { val := .keep, property := result } children) =
      let tail := evalTree (children (1 : Fin 2))
      TreeOutputs.mk (treeCons (children (0 : Fin 2)) tail.source)
        (treeCons (children (0 : Fin 2)) tail.target)
        tail.actual tail.expected := by
  cases result
  conv =>
    lhs
    unfold evalTree

@[simp] theorem evalTree_swap
    (result : grammar.resultSort .swap = Kind.witness)
    (children : (i : Fin (grammar.grammar.fields
      { val := .swap, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .swap, property := result })[i]) :
    evalTree (.node { val := .swap, property := result } children) =
      let tail := evalTree (children (2 : Fin 3))
      TreeOutputs.mk
        (treeCons (children (0 : Fin 3))
          (treeCons (children (1 : Fin 3)) tail.source))
        (treeCons (children (1 : Fin 3))
          (treeCons (children (0 : Fin 3)) tail.target))
        tail.actual tail.expected := by
  cases result
  conv =>
    lhs
    unfold evalTree

@[simp] theorem evalTree_trans
    (result : grammar.resultSort .trans = Kind.witness)
    (children : (i : Fin (grammar.grammar.fields
      { val := .trans, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .trans, property := result })[i]) :
    evalTree (.node { val := .trans, property := result } children) =
      let left := evalTree (children (1 : Fin 3))
      let right := evalTree (children (2 : Fin 3))
      TreeOutputs.mk left.source right.target
        (treeBranch left.target right.source left.actual right.actual)
        (treeBranch (children (0 : Fin 3)) (children (0 : Fin 3))
          left.expected right.expected) := by
  cases result
  conv =>
    lhs
    unfold evalTree

@[simp] theorem evalTreePass_empty_node (p : Pass)
    (children : (i : Fin (grammar.grammar.fields emptyNode).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields emptyNode)[i]) :
    evalTreePass p (.node emptyNode children) =
      selectOutput p (TreeOutputs.mk treeNil treeNil treeLeaf treeLeaf) := by
  unfold evalTreePass
  rw [evalTree_empty]

@[simp] theorem evalTreePass_keep_node (p : Pass)
    (children : (i : Fin (grammar.grammar.fields keepNode).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields keepNode)[i]) :
    evalTreePass p (.node keepNode children) =
      let tail := evalTree (children (1 : Fin 2))
      selectOutput p (TreeOutputs.mk
        (treeCons (children (0 : Fin 2)) tail.source)
        (treeCons (children (0 : Fin 2)) tail.target)
        tail.actual tail.expected) := by
  unfold evalTreePass
  rw [evalTree_keep]

@[simp] theorem evalTreePass_swap_node (p : Pass)
    (children : (i : Fin (grammar.grammar.fields swapNode).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields swapNode)[i]) :
    evalTreePass p (.node swapNode children) =
      let tail := evalTree (children (2 : Fin 3))
      selectOutput p (TreeOutputs.mk
        (treeCons (children (0 : Fin 3))
          (treeCons (children (1 : Fin 3)) tail.source))
        (treeCons (children (1 : Fin 3))
          (treeCons (children (0 : Fin 3)) tail.target))
        tail.actual tail.expected) := by
  unfold evalTreePass
  rw [evalTree_swap]

@[simp] theorem evalTreePass_trans_node (p : Pass)
    (children : (i : Fin (grammar.grammar.fields transNode).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields transNode)[i]) :
    evalTreePass p (.node transNode children) =
      let left := evalTree (children (1 : Fin 3))
      let right := evalTree (children (2 : Fin 3))
      selectOutput p (TreeOutputs.mk left.source right.target
        (treeBranch left.target right.source left.actual right.actual)
        (treeBranch (children (0 : Fin 3)) (children (0 : Fin 3))
          left.expected right.expected)) := by
  unfold evalTreePass
  rw [evalTree_trans]

theorem evalTreePass_empty (p : Pass)
    (result : grammar.resultSort .empty = Kind.witness)
    (children : (i : Fin (grammar.grammar.fields
      { val := .empty, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .empty, property := result })[i]) :
    evalTreePass p (.node { val := .empty, property := result } children) =
      selectOutput p (TreeOutputs.mk treeNil treeNil treeLeaf treeLeaf) := by
  rw [evalTreePass, evalTree_empty]

theorem evalTreePass_keep (p : Pass)
    (result : grammar.resultSort .keep = Kind.witness)
    (children : (i : Fin (grammar.grammar.fields
      { val := .keep, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .keep, property := result })[i]) :
    evalTreePass p (.node { val := .keep, property := result } children) =
      let tail := evalTree (children (1 : Fin 2))
      selectOutput p (TreeOutputs.mk
        (treeCons (children (0 : Fin 2)) tail.source)
        (treeCons (children (0 : Fin 2)) tail.target)
        tail.actual tail.expected) := by
  rw [evalTreePass, evalTree_keep]

theorem evalTreePass_swap (p : Pass)
    (result : grammar.resultSort .swap = Kind.witness)
    (children : (i : Fin (grammar.grammar.fields
      { val := .swap, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .swap, property := result })[i]) :
    evalTreePass p (.node { val := .swap, property := result } children) =
      let tail := evalTree (children (2 : Fin 3))
      selectOutput p (TreeOutputs.mk
        (treeCons (children (0 : Fin 3))
          (treeCons (children (1 : Fin 3)) tail.source))
        (treeCons (children (1 : Fin 3))
          (treeCons (children (0 : Fin 3)) tail.target))
        tail.actual tail.expected) := by
  rw [evalTreePass, evalTree_swap]

theorem evalTreePass_trans (p : Pass)
    (result : grammar.resultSort .trans = Kind.witness)
    (children : (i : Fin (grammar.grammar.fields
      { val := .trans, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .trans, property := result })[i]) :
    evalTreePass p (.node { val := .trans, property := result } children) =
      let left := evalTree (children (1 : Fin 3))
      let right := evalTree (children (2 : Fin 3))
      selectOutput p (TreeOutputs.mk left.source right.target
        (treeBranch left.target right.source left.actual right.actual)
        (treeBranch (children (0 : Fin 3)) (children (0 : Fin 3))
          left.expected right.expected)) := by
  rw [evalTreePass, evalTree_trans]

def treeModel : KripkeModel Kind sig where
  frame := oneWorld
  Carrier := Data.Tree grammar.grammar
  functionInterpretation := fun function arguments =>
    match function with
    | .inl node =>
        Data.Tree.node ({ val := node, property := rfl } : grammar.ConstructorAt _)
          arguments
    | .inr pass => evalTreePass pass (arguments 0)
    | .project projection => evalBranchProjection projection (arguments 0)
    | .contextAppend => appendTree (arguments 0) (arguments 1)
    | .contextLength => lengthTree (arguments 0)
    | .selectionSource => selectionSourceTree (arguments 0)
    | .selectionSelected => selectionSelectedTree (arguments 0)
    | .selectionResidual => selectionResidualTree (arguments 0)
    | .partitionSource => partitionSourceTree (arguments 0)
    | .partitionLeft => partitionLeftTree (arguments 0)
    | .partitionRight => partitionRightTree (arguments 0)
  relationInterpretation := fun relation => nomatch relation
  relation_monotone := by intro relation; cases relation

def treeData : DataRealization grammar treeModel where
  carrierEquiv := fun _ =>
    { toFun := fun value => value
      invFun := fun value => value
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor_agrees := by
    intro constructor arguments
    rfl

@[simp] theorem declaration_function (p : Pass) :
    (declaration p).function = Fn.inr p := rfl

theorem recursiveSortEq (p : Pass) :
    (declaration p).recursiveSort = Kind.witness := rfl

def candidateTree (p : Pass)
    (tree : Data.Tree grammar.grammar (declaration p).recursiveSort) :
    Data.Tree grammar.grammar Kind.witness :=
  cast (congrArg (Data.Tree grammar.grammar) (recursiveSortEq p)) tree

theorem tree_cast_node {source target : Kind} (same : source = target)
    (constructor : grammar.ConstructorAt source)
    (children : (index : Fin (grammar.grammar.fields constructor).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields constructor)[index]) :
    cast (congrArg (Data.Tree grammar.grammar) same)
        (Data.Tree.node constructor children) =
      Data.Tree.node
        ({ val := constructor.val,
           property := constructor.property.trans same } :
            grammar.ConstructorAt target)
        children := by
  cases same
  rfl

theorem candidateTree_node (p : Pass)
    (constructor : grammar.ConstructorAt (declaration p).recursiveSort)
    (children : (index : Fin (grammar.grammar.fields constructor).length) ->
      Data.Tree grammar.grammar (grammar.grammar.fields constructor)[index]) :
    candidateTree p (Data.Tree.node constructor children) =
      Data.Tree.node
        ({ val := constructor.val,
           property := constructor.property.trans (recursiveSortEq p) } :
            grammar.ConstructorAt Kind.witness)
        children := by
  unfold candidateTree
  exact tree_cast_node (recursiveSortEq p) constructor children

def evalCandidate (p : Pass)
    (tree : Data.Tree grammar.grammar (declaration p).recursiveSort) :
    Data.Tree grammar.grammar p.result :=
  evalTreePass p (candidateTree p tree)

theorem evalTreePass_satisfies (p : Pass) :
    (declaration p).SatisfiesEquations (checked p).strict
      ((declaration p).modelHelpers treeData) (fun _ => evalCandidate p) := by
  cases p <;>
    intro parameters constructor children <;>
    cases constructor with
    | mk node result =>
      cases node
      next => cases result
      next =>
        cases result
        dsimp only [evalCandidate]
        rw [candidateTree_node, evalTreePass_empty]
        dsimp only [selectOutput, checked, strict, at0, at1, at2, at4,
          FunctionDefinition.evaluateStrict, FunctionDefinition.modelHelpers,
          treeData, treeModel]
        simp only [treeNil, treeLeaf]
        congr 1
        funext index
        exact Fin.elim0 index
      next =>
        cases result
        dsimp only [evalCandidate]
        rw [candidateTree_node, evalTreePass_keep]
        dsimp only [selectOutput, checked, strict, at0, at1, at2, at4,
          FunctionDefinition.evaluateStrict, FunctionDefinition.modelHelpers,
          treeData, treeModel]
        first
        | rfl
        | simp only [treeCons]
          congr 1
          funext index
          split
          next =>
            exact (TreeEnv.extendPrefix_inPrefix
              (pre := grammar.grammar.fields keepNode)
              children parameters (0 : Fin 2)).symm
          next =>
            simp only [FunctionDefinition.evaluateStrict, evalTreePass,
              selectOutput, candidateTree]
            rfl
      next =>
        cases result
        dsimp only [evalCandidate]
        rw [candidateTree_node, evalTreePass_swap]
        dsimp only [selectOutput, checked, strict, at0, at1, at2, at4,
          FunctionDefinition.evaluateStrict, FunctionDefinition.modelHelpers,
          treeData, treeModel]
        first
        | rfl
        | simp only [treeCons]
          congr 1
          funext index
          split
          next =>
            first
            | exact (TreeEnv.extendPrefix_inPrefix
                (pre := grammar.grammar.fields swapNode)
                children parameters (0 : Fin 3)).symm
            | exact (TreeEnv.extendPrefix_inPrefix
                (pre := grammar.grammar.fields swapNode)
                children parameters (1 : Fin 3)).symm
          next =>
            simp only [FunctionDefinition.evaluateStrict]
            congr 1
            funext index
            split
            next =>
              first
              | exact (TreeEnv.extendPrefix_inPrefix
                  (pre := grammar.grammar.fields swapNode)
                  children parameters (0 : Fin 3)).symm
              | exact (TreeEnv.extendPrefix_inPrefix
                  (pre := grammar.grammar.fields swapNode)
                  children parameters (1 : Fin 3)).symm
            next =>
              simp only [FunctionDefinition.evaluateStrict,
                evalTreePass, selectOutput, candidateTree]
              rfl
      next =>
        cases result
        dsimp only [evalCandidate]
        rw [candidateTree_node, evalTreePass_trans]
        dsimp only [selectOutput, checked, strict, at0, at1, at2, at4,
          FunctionDefinition.evaluateStrict, FunctionDefinition.modelHelpers,
          treeData, treeModel]
        first
        | rfl
        | simp only [treeBranch]
          congr 1
          funext index
          split <;>
            simp only [FunctionDefinition.evaluateStrict, evalTreePass,
              selectOutput, candidateTree]
          all_goals try rfl
      next => cases result
      next => cases result
      next => cases result
      next => cases result
      next => cases result
      next => cases result
      next => cases result

theorem evalTreePass_eq_run (p : Pass)
    (parameters : TreeEnv grammar.grammar
      (declaration p).plan.parameterSorts)
    (tree : Data.Tree grammar.grammar .witness) :
    evalTreePass p tree =
      (declaration p).run (checked p).strict
        ((declaration p).modelHelpers treeData) parameters tree :=
  (declaration p).unique (checked p).strict
    ((declaration p).modelHelpers treeData) (fun _ => evalTreePass p)
    (evalTreePass_satisfies p) tree parameters

def passRealization (p : Pass) : (declaration p).EquationRealization treeModel where
  checked := (checked p).strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change arguments (0 : Fin 1) = tree at recursiveAgree
    change evalTreePass p (arguments (0 : Fin 1)) =
      (declaration p).run (checked p).strict
        ((declaration p).modelHelpers treeData) parameters tree
    rw [recursiveAgree]
    exact evalTreePass_eq_run p parameters tree

theorem projectionSatisfies (p : BranchProjection) :
    (projectionDeclaration p).SatisfiesEquations (projectionChecked p).strict
      ((projectionDeclaration p).modelHelpers treeData)
      (fun _ => evalBranchProjection p) := by
  cases p <;>
    intro parameters constructor children <;>
    cases constructor with
    | mk node result =>
      cases node
      next => cases result
      next => cases result
      next => cases result
      next => cases result
      next => cases result
      next =>
        cases result
        dsimp only [evalBranchProjection]
        dsimp only [projectionChecked, projectionStrict, projectionRhs,
          projectionDeclaration, projectionPlan, projectionCall,
          FunctionDefinition.evaluateStrict, FunctionDefinition.modelHelpers,
          treeData, treeModel]
        simp only [treeNil, treeLeaf]
        congr 1
        funext index
        exact Fin.elim0 index
      next =>
        cases result
        dsimp only [evalBranchProjection]
        dsimp only [projectionChecked, projectionStrict, projectionRhs,
          projectionDeclaration, projectionPlan, projectionCall,
          FunctionDefinition.evaluateStrict, FunctionDefinition.modelHelpers,
          treeData, treeModel]
        first
        | rfl
        | simp only [TreeEnv.extendPrefix_inPrefix]
      next => cases result
      next => cases result
      next => cases result
      next => cases result
      next => cases result

theorem evalBranchProjection_eq_run (p : BranchProjection)
    (parameters : TreeEnv grammar.grammar
      (projectionDeclaration p).plan.parameterSorts)
    (tree : Data.Tree grammar.grammar .joins) :
    evalBranchProjection p tree =
      (projectionDeclaration p).run (projectionChecked p).strict
        ((projectionDeclaration p).modelHelpers treeData) parameters tree :=
  (projectionDeclaration p).unique (projectionChecked p).strict
    ((projectionDeclaration p).modelHelpers treeData)
    (fun _ => evalBranchProjection p) (projectionSatisfies p) tree parameters

def projectionRealization (p : BranchProjection) :
    (projectionDeclaration p).EquationRealization treeModel where
  checked := (projectionChecked p).strict
  data := treeData
  call_agrees := by
    intro arguments tree parameters recursiveAgree _
    change arguments (0 : Fin 1) = tree at recursiveAgree
    change evalBranchProjection p (arguments (0 : Fin 1)) =
      (projectionDeclaration p).run (projectionChecked p).strict
        ((projectionDeclaration p).modelHelpers treeData) parameters tree
    rw [recursiveAgree]
    exact evalBranchProjection_eq_run p parameters tree

def entryDefinition : FamilyEntry -> FunctionDefinition grammar
  | .pass pass => declaration pass
  | .projection projection => projectionDeclaration projection

theorem entryFunction_entryDefinition (entry : FamilyEntry) :
    (entryDefinition entry).function = entryFunction entry := by
  cases entry <;> rfl

def entryDefinition_checked (entry : FamilyEntry) :
    CheckedDefinition rank (entryDefinition entry) := by
  cases entry with
  | pass pass => exact checked pass
  | projection projection => exact projectionChecked projection

theorem entryDefinition_disjoint (entry : FamilyEntry) :
    (entryDefinition entry).DisjointHead := by
  cases entry with
  | pass pass => exact head_disjoint pass
  | projection projection => exact projection_head_disjoint projection

/-- All four permutation pass functions form one checked finite family. -/
def permutationFamily : DefinitionFamily grammar rank where
  size := 8
  definition := fun index => entryDefinition (entryOfIndex index)
  checked := fun index => entryDefinition_checked (entryOfIndex index)
  disjoint := fun index => entryDefinition_disjoint (entryOfIndex index)
  distinct := by
    intro left right equal
    apply entryOfIndex_injective
    apply entryFunction_injective
    rw [<- entryFunction_entryDefinition, <- entryFunction_entryDefinition]
    exact equal

def entryRealization (entry : FamilyEntry) :
    (entryDefinition entry).EquationRealization treeModel := by
  cases entry with
  | pass pass => exact passRealization pass
  | projection projection => exact projectionRealization projection

theorem entryRealization_data (entry : FamilyEntry) :
    (entryRealization entry).data = treeData := by
  cases entry <;> rfl

def branchProjectionValue {V : List Kind} (projection : BranchProjection)
    (left right : Expr V ctx)
    (actual expected : Expr V .joins) : Expr V projection.result :=
  match projection with
  | .left => left
  | .right => right
  | .actual => actual
  | .expected => expected

theorem subst_projectionCall {V W : List Kind} (sigma : Sub sig V W)
    (projection : BranchProjection) (tree : Expr V .joins) :
    Term.subst sigma (projectionCall projection tree) =
      projectionCall projection (Term.subst sigma tree) := by
  unfold projectionCall
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem rename_nil {V W : List Kind} (rho : Ren V W) :
    Term.rename rho (nil (V := V)) = nil (V := W) := by
  unfold nil
  rw [Term.rename]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem subst_nil {V W : List Kind} (sigma : Sub sig V W) :
    Term.subst sigma (nil (V := V)) = nil (V := W) := by
  unfold nil
  rw [Term.subst]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem subst_leaf {V W : List Kind} (sigma : Sub sig V W) :
    Term.subst sigma (leaf (V := V)) = leaf (V := W) := by
  unfold leaf
  rw [Term.subst]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem rename_empty_closed (formula : Form sig []) :
    Form.rename (fun sort entry => False.elim (Var.empty sort entry)) formula =
      formula := by
  have same :
      Form.rename (fun sort entry => False.elim (Var.empty sort entry)) formula =
        Form.rename (Ren.identity []) formula := by
    apply Form.rename_congr
    intro sort entry
    cases entry
  exact same.trans (Form.rename_identity formula)

private theorem open_perm_head {V : List Kind} (w : Expr V .witness) :
    Form.openBinder w
      (valid (.var (.head (V := V) Kind.witness))
        (Term.rename (Ren.weaken Kind.witness) (nil (V := V)))
        (Term.rename (Ren.weaken Kind.witness) (nil (V := V)))) =
      valid w (nil (V := V)) (nil (V := V)) := by
  unfold Form.openBinder valid
  simp only [Form.subst, subst_call]
  have renameOpen : Term.subst (Sub.head Kind.witness w)
      (Term.rename (Ren.weaken Kind.witness) (nil (V := V))) = nil (V := V) :=
    Term.open_weaken Kind.witness w (nil (V := V))
  rw [renameOpen]
  simp only [Sub.head, Term.subst]

theorem subst_branch {V W : List Kind} (sigma : Sub sig V W)
    (left right : Expr V ctx) (actual expected : Expr V .joins) :
    Term.subst sigma (branch left right actual expected) =
      branch (Term.subst sigma left) (Term.subst sigma right)
        (Term.subst sigma actual) (Term.subst sigma expected) := by
  unfold branch
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl
  | Fin.mk 3 _ => rfl

theorem subst_trans {V W : List Kind} (sigma : Sub sig V W)
    (middle : Expr V ctx) (left right : Expr V .witness) :
    Term.subst sigma (trans middle left right) =
      trans (Term.subst sigma middle) (Term.subst sigma left)
        (Term.subst sigma right) := by
  unfold trans
  erw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

theorem projection_branch_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (projection : BranchProjection)
    (left right : Expr V ctx) (actual expected : Expr V .joins) :
    JointDerives permutationFamily mode H
      (.eq (projectionCall projection (branch left right actual expected))
        (branchProjectionValue projection left right actual expected)) := by
  let constructor : grammar.ConstructorAt .joins :=
    { val := .branch, property := rfl }
  let fields : (field : Fin (grammar.grammar.fields constructor).length) ->
      Term sig V (grammar.grammar.fields constructor)[field] :=
    fun | Fin.mk 0 _ => left | Fin.mk 1 _ => right
        | Fin.mk 2 _ => actual | Fin.mk 3 _ => expected
  let emptyParameters : (parameter : Fin 0) -> Term sig V
      (projectionDeclaration projection).plan.parameterSorts[parameter] :=
    fun index => nomatch index
  let sigma : Sub sig ((projectionDeclaration projection).fieldScope constructor) V :=
    (projectionDeclaration projection).instanceSub constructor fields emptyParameters
  cases projection with
  | left =>
      have opened := JointDerives.equationInstance (family := permutationFamily)
        (mode := mode) (H := H) (V := V) (4 : Fin 8) constructor fields emptyParameters
      change JointDerives permutationFamily mode H
        (.eq
          (Term.subst sigma ((projectionDeclaration .left).equationLeft constructor))
          (Term.subst sigma (((projectionDeclaration .left).equation constructor).right))) at opened
      have recursiveTerm : Term.subst sigma
          ((projectionDeclaration .left).recursiveArgumentTerm constructor) =
          branch left right actual expected := by
        rw [FunctionDefinition.recursiveArgumentTerm, Term.subst_cast]
        case same => rfl
        rw [cast_eq]
        unfold Form.constructorTerm branch
        simp only [Term.subst]
        congr 1
        funext field
        change Sub.ofScope
          (grammar.grammar.fields constructor ++ [])
          (Sub.appendTerms (grammar.grammar.fields constructor) []
            fields emptyParameters)
          (grammar.grammar.fields constructor)[field]
          (Var.inPrefix (V := []) (grammar.grammar.fields constructor) field) = _
        match field with
        | Fin.mk 0 _ =>
            rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 1 _ =>
            rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 2 _ =>
            rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 3 _ =>
            rw [Sub.ofScope_appendTerms_inPrefix]
      have leftTerm : Term.subst sigma
          ((projectionDeclaration .left).equationLeft constructor) =
          projectionCall .left (branch left right actual expected) := by
        unfold FunctionDefinition.equationLeft
        rw [ArgumentPlan.callTerm_subst]
        rw [recursiveTerm]
        unfold projectionCall ArgumentPlan.callTerm ArgumentPlan.callArgument
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ => rfl
      have rightTerm : Term.subst sigma
          (((projectionDeclaration .left).equation constructor).right) = left := by
        change Term.subst sigma (projectionRhs .left constructor) = left
        dsimp only [sigma, FunctionDefinition.instanceSub, projectionRhs,
          projectionDeclaration, field, Term.subst, Sub.ofScope,
          Sub.appendTerms]
        rfl
      rw [leftTerm, rightTerm] at opened
      exact opened
  | right =>
      have opened := JointDerives.equationInstance (family := permutationFamily)
        (mode := mode) (H := H) (V := V) (5 : Fin 8) constructor fields emptyParameters
      change JointDerives permutationFamily mode H
        (.eq
          (Term.subst sigma ((projectionDeclaration .right).equationLeft constructor))
          (Term.subst sigma (((projectionDeclaration .right).equation constructor).right))) at opened
      have recursiveTerm : Term.subst sigma
          ((projectionDeclaration .right).recursiveArgumentTerm constructor) =
          branch left right actual expected := by
        rw [FunctionDefinition.recursiveArgumentTerm, Term.subst_cast]
        case same => rfl
        rw [cast_eq]
        unfold Form.constructorTerm branch
        simp only [Term.subst]
        congr 1
        funext field
        change Sub.ofScope
          (grammar.grammar.fields constructor ++ [])
          (Sub.appendTerms (grammar.grammar.fields constructor) []
            fields emptyParameters)
          (grammar.grammar.fields constructor)[field]
          (Var.inPrefix (V := []) (grammar.grammar.fields constructor) field) = _
        match field with
        | Fin.mk 0 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 1 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 2 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 3 _ => rw [Sub.ofScope_appendTerms_inPrefix]
      have leftTerm : Term.subst sigma
          ((projectionDeclaration .right).equationLeft constructor) =
          projectionCall .right (branch left right actual expected) := by
        unfold FunctionDefinition.equationLeft
        rw [ArgumentPlan.callTerm_subst]
        rw [recursiveTerm]
        unfold projectionCall ArgumentPlan.callTerm ArgumentPlan.callArgument
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ => rfl
      have rightTerm : Term.subst sigma
          (((projectionDeclaration .right).equation constructor).right) = right := by
        change Term.subst sigma (projectionRhs .right constructor) = right
        dsimp only [sigma, FunctionDefinition.instanceSub, projectionRhs,
          projectionDeclaration, field, Term.subst, Sub.ofScope,
          Sub.appendTerms]
        rfl
      rw [leftTerm, rightTerm] at opened
      exact opened
  | actual =>
      have opened := JointDerives.equationInstance (family := permutationFamily)
        (mode := mode) (H := H) (V := V) (6 : Fin 8) constructor fields emptyParameters
      change JointDerives permutationFamily mode H
        (.eq
          (Term.subst sigma ((projectionDeclaration .actual).equationLeft constructor))
          (Term.subst sigma (((projectionDeclaration .actual).equation constructor).right))) at opened
      have recursiveTerm : Term.subst sigma
          ((projectionDeclaration .actual).recursiveArgumentTerm constructor) =
          branch left right actual expected := by
        rw [FunctionDefinition.recursiveArgumentTerm, Term.subst_cast]
        case same => rfl
        rw [cast_eq]
        unfold Form.constructorTerm branch
        simp only [Term.subst]
        congr 1
        funext field
        change Sub.ofScope
          (grammar.grammar.fields constructor ++ [])
          (Sub.appendTerms (grammar.grammar.fields constructor) []
            fields emptyParameters)
          (grammar.grammar.fields constructor)[field]
          (Var.inPrefix (V := []) (grammar.grammar.fields constructor) field) = _
        match field with
        | Fin.mk 0 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 1 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 2 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 3 _ => rw [Sub.ofScope_appendTerms_inPrefix]
      have leftTerm : Term.subst sigma
          ((projectionDeclaration .actual).equationLeft constructor) =
          projectionCall .actual (branch left right actual expected) := by
        unfold FunctionDefinition.equationLeft
        rw [ArgumentPlan.callTerm_subst]
        rw [recursiveTerm]
        unfold projectionCall ArgumentPlan.callTerm ArgumentPlan.callArgument
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ => rfl
      have rightTerm : Term.subst sigma
          (((projectionDeclaration .actual).equation constructor).right) = actual := by
        change Term.subst sigma (projectionRhs .actual constructor) = actual
        dsimp only [sigma, FunctionDefinition.instanceSub, projectionRhs,
          projectionDeclaration, field, Term.subst, Sub.ofScope,
          Sub.appendTerms]
        rfl
      rw [leftTerm, rightTerm] at opened
      exact opened
  | expected =>
      have opened := JointDerives.equationInstance (family := permutationFamily)
        (mode := mode) (H := H) (V := V) (7 : Fin 8) constructor fields emptyParameters
      change JointDerives permutationFamily mode H
        (.eq
          (Term.subst sigma ((projectionDeclaration .expected).equationLeft constructor))
          (Term.subst sigma (((projectionDeclaration .expected).equation constructor).right))) at opened
      have recursiveTerm : Term.subst sigma
          ((projectionDeclaration .expected).recursiveArgumentTerm constructor) =
          branch left right actual expected := by
        rw [FunctionDefinition.recursiveArgumentTerm, Term.subst_cast]
        case same => rfl
        rw [cast_eq]
        unfold Form.constructorTerm branch
        simp only [Term.subst]
        congr 1
        funext field
        change Sub.ofScope
          (grammar.grammar.fields constructor ++ [])
          (Sub.appendTerms (grammar.grammar.fields constructor) []
            fields emptyParameters)
          (grammar.grammar.fields constructor)[field]
          (Var.inPrefix (V := []) (grammar.grammar.fields constructor) field) = _
        match field with
        | Fin.mk 0 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 1 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 2 _ => rw [Sub.ofScope_appendTerms_inPrefix]
        | Fin.mk 3 _ => rw [Sub.ofScope_appendTerms_inPrefix]
      have leftTerm : Term.subst sigma
          ((projectionDeclaration .expected).equationLeft constructor) =
          projectionCall .expected (branch left right actual expected) := by
        unfold FunctionDefinition.equationLeft
        rw [ArgumentPlan.callTerm_subst]
        rw [recursiveTerm]
        unfold projectionCall ArgumentPlan.callTerm ArgumentPlan.callArgument
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ => rfl
      have rightTerm : Term.subst sigma
          (((projectionDeclaration .expected).equation constructor).right) = expected := by
        change Term.subst sigma (projectionRhs .expected constructor) = expected
        dsimp only [sigma, FunctionDefinition.instanceSub, projectionRhs,
          projectionDeclaration, field, Term.subst, Sub.ofScope,
          Sub.appendTerms]
        rfl
      rw [leftTerm, rightTerm] at opened
      exact opened

private theorem open_projectionCall {V : List Kind}
    (projection : BranchProjection) (tree : Expr V .joins) :
    Term.openBinder tree
        (projectionCall projection (.var (.head (V := V) .joins))) =
      projectionCall projection tree := by
  unfold projectionCall Term.openBinder
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

/-- Equality of branch-shaped trees is reflected by every checked projection.
This is the field-recovery step needed for the reverse direction of
transitive matching. -/
theorem branchProjection_eq {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (projection : BranchProjection)
    {left right left' right' : Expr V ctx}
    {actual expected actual' expected' : Expr V .joins}
    (same : JointDerives permutationFamily mode H
      (.eq (branch left right actual expected)
        (branch left' right' actual' expected'))) :
    JointDerives permutationFamily mode H
      (.eq
        (branchProjectionValue projection left right actual expected)
        (branchProjectionValue projection left' right' actual' expected')) := by
  have projected := JointDerives.eqCongr
    (projectionCall projection (.var (.head (V := V) .joins))) same
  rw [open_projectionCall, open_projectionCall] at projected
  have first := projection_branch_equation (mode := mode) (H := H)
    projection left right actual expected
  have second := projection_branch_equation (mode := mode) (H := H)
    projection left' right' actual' expected'
  exact JointDerives.eqTrans (JointDerives.eqSymm first)
    (JointDerives.eqTrans projected second)

theorem branch_left_eq {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    {left left' right right' : Expr V ctx}
    {actual actual' expected expected' : Expr V .joins}
    (same : JointDerives permutationFamily mode H
      (.eq (branch left right actual expected)
        (branch left' right' actual' expected'))) :
    JointDerives permutationFamily mode H (.eq left left') :=
  branchProjection_eq .left same

theorem branch_right_eq {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    {left left' right right' : Expr V ctx}
    {actual actual' expected expected' : Expr V .joins}
    (same : JointDerives permutationFamily mode H
      (.eq (branch left right actual expected)
        (branch left' right' actual' expected'))) :
    JointDerives permutationFamily mode H (.eq right right') :=
  branchProjection_eq .right same

theorem branch_actual_eq {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    {left left' right right' : Expr V ctx}
    {actual actual' expected expected' : Expr V .joins}
    (same : JointDerives permutationFamily mode H
      (.eq (branch left right actual expected)
        (branch left' right' actual' expected'))) :
    JointDerives permutationFamily mode H (.eq actual actual') :=
  branchProjection_eq .actual same

theorem branch_expected_eq {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    {left left' right right' : Expr V ctx}
    {actual actual' expected expected' : Expr V .joins}
    (same : JointDerives permutationFamily mode H
      (.eq (branch left right actual expected)
        (branch left' right' actual' expected'))) :
    JointDerives permutationFamily mode H (.eq expected expected') :=
  branchProjection_eq .expected same

/-- Each displayed constructor clause is a joint theorem with no remaining
equation hypotheses. -/
theorem passClauseJoint {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (pass : Pass)
    (node : grammar.ConstructorAt .witness) :
    JointDerives permutationFamily mode H
      ((declaration pass).equationFormulaAt V node) := by
  cases pass with
  | source =>
      exact JointDerives.equation (family := permutationFamily) (V := V)
        (0 : Fin 8) node
  | target =>
      exact JointDerives.equation (family := permutationFamily) (V := V)
        (1 : Fin 8) node
  | actual =>
      exact JointDerives.equation (family := permutationFamily) (V := V)
        (2 : Fin 8) node
  | expected =>
      exact JointDerives.equation (family := permutationFamily) (V := V)
        (3 : Fin 8) node

/-- The checked source equation at a transitive witness. -/
theorem trans_source_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (middle : Expr V ctx)
    (left right : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .source (trans middle left right)) (call .source left)) := by
  let constructor : grammar.ConstructorAt .witness :=
    { val := .trans, property := rfl }
  let sigma : Sub sig [ctx, .witness, .witness] V :=
    Sub.ofScope [ctx, .witness, .witness]
      (fun | Fin.mk 0 _ => middle | Fin.mk 1 _ => left | Fin.mk 2 _ => right)
  have raw := passClauseJoint (mode := mode) (V := V) (H := H)
    .source constructor
  change JointDerives permutationFamily mode H
    ((declaration .source).equationFormulaAt V constructor) at raw
  unfold FunctionDefinition.equationFormulaAt at raw
  rw [Form.rename_empty_eq_subst_empty V
    ((declaration .source).equationFormula constructor)] at raw
  have opened := JointDerives.openQuantifiedEquation
    sigma ((declaration .source).equationBody constructor) raw
  have leftTerm : Term.subst sigma
      ((declaration .source).equationLeft constructor) =
      call .source (trans middle left right) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
    erw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        erw [Term.subst]
        congr 1
        funext field
        match field with
        | Fin.mk 0 _ => rfl
        | Fin.mk 1 _ => rfl
        | Fin.mk 2 _ => rfl
  have rightTerm : Term.subst sigma
      (((declaration .source).equation constructor).right) =
      call .source left := by
    change Term.subst sigma (transResult (field [ctx, .witness, .witness] 0)
      (field [ctx, .witness, .witness] 1)
      (field [ctx, .witness, .witness] 2) .source) = _
    simp only [transResult, subst_call]
    rfl
  rw [<- leftTerm, <- rightTerm]
  exact opened

/-- The checked target equation at a transitive witness. -/
theorem trans_target_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (middle : Expr V ctx)
    (left right : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .target (trans middle left right)) (call .target right)) := by
  let constructor : grammar.ConstructorAt .witness :=
    { val := .trans, property := rfl }
  let sigma : Sub sig [ctx, .witness, .witness] V :=
    Sub.ofScope [ctx, .witness, .witness]
      (fun | Fin.mk 0 _ => middle | Fin.mk 1 _ => left | Fin.mk 2 _ => right)
  have raw := passClauseJoint (mode := mode) (V := V) (H := H)
    .target constructor
  change JointDerives permutationFamily mode H
    ((declaration .target).equationFormulaAt V constructor) at raw
  unfold FunctionDefinition.equationFormulaAt at raw
  rw [Form.rename_empty_eq_subst_empty V
    ((declaration .target).equationFormula constructor)] at raw
  have opened := JointDerives.openQuantifiedEquation
    sigma ((declaration .target).equationBody constructor) raw
  have leftTerm : Term.subst sigma
      ((declaration .target).equationLeft constructor) =
      call .target (trans middle left right) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
    erw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        erw [Term.subst]
        congr 1
        funext field
        match field with
        | Fin.mk 0 _ => rfl
        | Fin.mk 1 _ => rfl
        | Fin.mk 2 _ => rfl
  have rightTerm : Term.subst sigma
      (((declaration .target).equation constructor).right) =
      call .target right := by
    change Term.subst sigma (transResult (field [ctx, .witness, .witness] 0)
      (field [ctx, .witness, .witness] 1)
      (field [ctx, .witness, .witness] 2) .target) = _
    simp only [transResult, subst_call]
    rfl
  rw [<- leftTerm, <- rightTerm]
  exact opened

/-- The checked actual tree equation at a transitive witness. -/
theorem trans_actual_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (middle : Expr V ctx)
    (left right : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .actual (trans middle left right))
        (branch (call .target left) (call .source right)
          (call .actual left) (call .actual right))) := by
  let constructor : grammar.ConstructorAt .witness :=
    { val := .trans, property := rfl }
  let sigma : Sub sig [ctx, .witness, .witness] V :=
    Sub.ofScope [ctx, .witness, .witness]
      (fun | Fin.mk 0 _ => middle | Fin.mk 1 _ => left | Fin.mk 2 _ => right)
  have raw := passClauseJoint (mode := mode) (V := V) (H := H)
    .actual constructor
  change JointDerives permutationFamily mode H
    ((declaration .actual).equationFormulaAt V constructor) at raw
  unfold FunctionDefinition.equationFormulaAt at raw
  rw [Form.rename_empty_eq_subst_empty V
    ((declaration .actual).equationFormula constructor)] at raw
  have opened := JointDerives.openQuantifiedEquation
    sigma ((declaration .actual).equationBody constructor) raw
  have leftTerm : Term.subst sigma
      ((declaration .actual).equationLeft constructor) =
      call .actual (trans middle left right) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
    erw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        erw [Term.subst]
        congr 1
        funext field
        match field with
        | Fin.mk 0 _ => rfl
        | Fin.mk 1 _ => rfl
        | Fin.mk 2 _ => rfl
  have rightTerm : Term.subst sigma
      (((declaration .actual).equation constructor).right) =
      branch (call .target left) (call .source right)
        (call .actual left) (call .actual right) := by
    change Term.subst sigma (transResult (field [ctx, .witness, .witness] 0)
      (field [ctx, .witness, .witness] 1)
      (field [ctx, .witness, .witness] 2) .actual) = _
    simp only [transResult]
    rw [subst_branch]
    simp only [subst_call]
    rfl
  rw [<- leftTerm, <- rightTerm]
  exact opened

/-- The checked expected tree equation at a transitive witness. -/
theorem trans_expected_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (middle : Expr V ctx)
    (left right : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .expected (trans middle left right))
        (branch middle middle
          (call .expected left) (call .expected right))) := by
  let constructor : grammar.ConstructorAt .witness :=
    { val := .trans, property := rfl }
  let sigma : Sub sig [ctx, .witness, .witness] V :=
    Sub.ofScope [ctx, .witness, .witness]
      (fun | Fin.mk 0 _ => middle | Fin.mk 1 _ => left | Fin.mk 2 _ => right)
  have raw := passClauseJoint (mode := mode) (V := V) (H := H)
    .expected constructor
  change JointDerives permutationFamily mode H
    ((declaration .expected).equationFormulaAt V constructor) at raw
  unfold FunctionDefinition.equationFormulaAt at raw
  rw [Form.rename_empty_eq_subst_empty V
    ((declaration .expected).equationFormula constructor)] at raw
  have opened := JointDerives.openQuantifiedEquation
    sigma ((declaration .expected).equationBody constructor) raw
  have leftTerm : Term.subst sigma
      ((declaration .expected).equationLeft constructor) =
      call .expected (trans middle left right) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
    erw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        erw [Term.subst]
        congr 1
        funext field
        match field with
        | Fin.mk 0 _ => rfl
        | Fin.mk 1 _ => rfl
        | Fin.mk 2 _ => rfl
  have rightTerm : Term.subst sigma
      (((declaration .expected).equation constructor).right) =
      branch middle middle
        (call .expected left) (call .expected right) := by
    change Term.subst sigma (transResult (field [ctx, .witness, .witness] 0)
      (field [ctx, .witness, .witness] 1)
      (field [ctx, .witness, .witness] 2) .expected) = _
    simp only [transResult]
    rw [subst_branch]
    simp only [subst_call]
    rfl
  rw [<- leftTerm, <- rightTerm]
  exact opened

/-- Instantiate any pass equation at a common-head witness. -/
private theorem keepPassEquation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (pass : Pass)
    (a : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call pass (keep a w)) (keepResult a w pass)) := by
  let constructor : grammar.ConstructorAt .witness :=
    { val := .keep, property := rfl }
  let sigma : Sub sig [item, .witness] V :=
    Sub.ofScope [item, .witness]
      (fun | Fin.mk 0 _ => a | Fin.mk 1 _ => w)
  have raw := passClauseJoint (mode := mode) (V := V) (H := H)
    pass constructor
  change JointDerives permutationFamily mode H
    ((declaration pass).equationFormulaAt V constructor) at raw
  unfold FunctionDefinition.equationFormulaAt at raw
  rw [Form.rename_empty_eq_subst_empty V
    ((declaration pass).equationFormula constructor)] at raw
  have opened := JointDerives.openQuantifiedEquation
    sigma ((declaration pass).equationBody constructor) raw
  have leftTerm : Term.subst sigma
      ((declaration pass).equationLeft constructor) =
      call pass (keep a w) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call keep
    erw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        erw [Term.subst]
        congr 1
        funext field
        match field with
        | Fin.mk 0 _ => rfl
        | Fin.mk 1 _ => rfl
  have rightTerm : Term.subst sigma
      (((declaration pass).equation constructor).right) =
      keepResult a w pass := by
    change Term.subst sigma (keepResult (field [item, .witness] 0)
      (field [item, .witness] 1) pass) = _
    cases pass <;> simp only [keepResult, subst_cons, subst_call] <;> rfl
  rw [<- leftTerm, <- rightTerm]
  exact opened

theorem keep_source_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .source (keep a w)) (cons a (call .source w))) :=
  keepPassEquation .source a w

theorem keep_target_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .target (keep a w)) (cons a (call .target w))) :=
  keepPassEquation .target a w

theorem keep_actual_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .actual (keep a w)) (call .actual w)) :=
  keepPassEquation .actual a w

theorem keep_expected_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .expected (keep a w)) (call .expected w)) :=
  keepPassEquation .expected a w

/-- Instantiate any pass equation at an adjacent-swap witness. -/
private theorem swapPassEquation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (pass : Pass)
    (a b : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call pass (swap a b w)) (swapResult a b w pass)) := by
  let constructor : grammar.ConstructorAt .witness :=
    { val := .swap, property := rfl }
  let sigma : Sub sig [item, item, .witness] V :=
    Sub.ofScope [item, item, .witness]
      (fun | Fin.mk 0 _ => a | Fin.mk 1 _ => b | Fin.mk 2 _ => w)
  have raw := passClauseJoint (mode := mode) (V := V) (H := H)
    pass constructor
  change JointDerives permutationFamily mode H
    ((declaration pass).equationFormulaAt V constructor) at raw
  unfold FunctionDefinition.equationFormulaAt at raw
  rw [Form.rename_empty_eq_subst_empty V
    ((declaration pass).equationFormula constructor)] at raw
  have opened := JointDerives.openQuantifiedEquation
    sigma ((declaration pass).equationBody constructor) raw
  have leftTerm : Term.subst sigma
      ((declaration pass).equationLeft constructor) =
      call pass (swap a b w) := by
    unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call swap
    erw [Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        erw [Term.subst]
        congr 1
        funext field
        match field with
        | Fin.mk 0 _ => rfl
        | Fin.mk 1 _ => rfl
        | Fin.mk 2 _ => rfl
  have rightTerm : Term.subst sigma
      (((declaration pass).equation constructor).right) =
      swapResult a b w pass := by
    change Term.subst sigma (swapResult (field [item, item, .witness] 0)
      (field [item, item, .witness] 1)
      (field [item, item, .witness] 2) pass) = _
    cases pass <;> simp only [swapResult, subst_cons, subst_call] <;> rfl
  rw [<- leftTerm, <- rightTerm]
  exact opened

theorem swap_source_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a b : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .source (swap a b w))
        (cons a (cons b (call .source w)))) :=
  swapPassEquation .source a b w

theorem swap_target_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a b : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .target (swap a b w))
        (cons b (cons a (call .target w)))) :=
  swapPassEquation .target a b w

theorem swap_actual_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a b : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .actual (swap a b w)) (call .actual w)) :=
  swapPassEquation .actual a b w

theorem swap_expected_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a b : Expr V item) (w : Expr V .witness) :
    JointDerives permutationFamily mode H
      (.eq (call .expected (swap a b w)) (call .expected w)) :=
  swapPassEquation .expected a b w

/-- The internal reverse direction of `Witness.matches_trans`: validity of a
transitive witness recovers both child validities at the stored middle. -/
theorem trans_valid_decompose {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {middle xs ys : Expr V ctx}
    {left right : Expr V .witness}
    (proof : JointDerives permutationFamily mode H
      (valid (trans middle left right) xs ys)) :
    JointDerives permutationFamily mode H
      (.conj (valid left xs middle) (valid right middle ys)) := by
  have sourceTrans := JointDerives.conjElimLeft proof
  have targetTrans := (JointDerives.conjElimRight proof).conjElimLeft
  have joins := (JointDerives.conjElimRight proof).conjElimRight
  have sourceLeft : JointDerives permutationFamily mode H
      (.eq (call .source left) xs) :=
    JointDerives.eqTrans
      (JointDerives.eqSymm (trans_source_equation (mode := mode) (H := H)
        middle left right)) sourceTrans
  have targetRight : JointDerives permutationFamily mode H
      (.eq (call .target right) ys) :=
    JointDerives.eqTrans
      (JointDerives.eqSymm (trans_target_equation (mode := mode) (H := H)
        middle left right)) targetTrans
  have actualExpected : JointDerives permutationFamily mode H
      (.eq
        (branch (call .target left) (call .source right)
          (call .actual left) (call .actual right))
        (branch middle middle
          (call .expected left) (call .expected right))) :=
    JointDerives.eqTrans
      (JointDerives.eqSymm (trans_actual_equation (mode := mode) (H := H)
        middle left right))
      (JointDerives.eqTrans joins
        (trans_expected_equation (mode := mode) (H := H) middle left right))
  have targetLeft := branch_left_eq actualExpected
  have sourceRight := branch_right_eq actualExpected
  have actualLeft := branch_actual_eq actualExpected
  have actualRight := branch_expected_eq actualExpected
  exact JointDerives.conjIntro
    (JointDerives.conjIntro sourceLeft
      (JointDerives.conjIntro targetLeft actualLeft))
    (JointDerives.conjIntro sourceRight
      (JointDerives.conjIntro targetRight actualRight))

/-- One shared generated-tree realization interprets the whole family. -/
def permutationJoint : JointRealization permutationFamily treeModel where
  data := treeData
  equation := fun index => entryRealization (entryOfIndex index)
  common := fun index => entryRealization_data (entryOfIndex index)

def emptyWitnessTerm (V : List Kind) : Expr V .witness :=
  Form.constructorTerm (V := V) grammar Node.empty

private theorem subst_emptyWitness {V W : List Kind} (sigma : Sub sig V W) :
    Term.subst sigma (emptyWitnessTerm V) = emptyWitnessTerm W := by
  unfold emptyWitnessTerm Form.constructorTerm
  rw [Term.subst]
  congr 1
  funext index
  exact Fin.elim0 index

def emptyConstructor : grammar.ConstructorAt .witness :=
  { val := .empty, property := rfl }

/-- Instantiate one checked pass equation at the empty witness. -/
theorem basePassEquation {V : List Kind} (mode : RMode) (pass : Pass) :
    JointDerives permutationFamily mode []
      (.eq (call pass (emptyWitnessTerm V))
        (match pass with
         | .source | .target => nil
         | .actual | .expected => leaf)) := by
  cases pass with
  | source =>
      let constructor : grammar.ConstructorAt .witness :=
        { val := .empty, property := rfl }
      have raw := passClauseJoint (mode := mode) (V := V) (H := [])
        .source constructor
      change JointDerives permutationFamily mode []
        ((declaration .source).equationFormulaAt V constructor) at raw
      unfold FunctionDefinition.equationFormulaAt at raw
      rw [Form.rename_empty_eq_subst_empty V
        ((declaration .source).equationFormula constructor)] at raw
      let sigma : Sub sig [] V :=
        fun sort entry => False.elim (Var.empty sort entry)
      have opened := JointDerives.openQuantifiedEquation sigma
        ((declaration .source).equationBody constructor) raw
      have leftTerm : Term.subst sigma
          ((declaration .source).equationLeft constructor) =
          call .source (emptyWitnessTerm V) := by
        unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
        erw [Term.subst]
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ =>
            change Term.subst sigma (emptyWitnessTerm (V := [])) =
              emptyWitnessTerm V
            exact subst_emptyWitness sigma
      have rightTerm : Term.subst sigma
          (((declaration .source).equation constructor).right) = nil := by
        change Term.subst sigma (nil (V := [])) = nil (V := V)
        exact subst_nil sigma
      unfold FunctionDefinition.equationBody at opened
      dsimp only [Form.subst] at opened
      rw [leftTerm, rightTerm] at opened
      exact opened
  | target =>
      let constructor : grammar.ConstructorAt .witness :=
        { val := .empty, property := rfl }
      have raw := passClauseJoint (mode := mode) (V := V) (H := [])
        .target constructor
      change JointDerives permutationFamily mode []
        ((declaration .target).equationFormulaAt V constructor) at raw
      unfold FunctionDefinition.equationFormulaAt at raw
      rw [Form.rename_empty_eq_subst_empty V
        ((declaration .target).equationFormula constructor)] at raw
      let sigma : Sub sig [] V :=
        fun sort entry => False.elim (Var.empty sort entry)
      have opened := JointDerives.openQuantifiedEquation sigma
        ((declaration .target).equationBody constructor) raw
      have leftTerm : Term.subst sigma
          ((declaration .target).equationLeft constructor) =
          call .target (emptyWitnessTerm V) := by
        unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
        erw [Term.subst]
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ =>
            change Term.subst sigma (emptyWitnessTerm (V := [])) =
              emptyWitnessTerm V
            exact subst_emptyWitness sigma
      have rightTerm : Term.subst sigma
          (((declaration .target).equation constructor).right) = nil := by
        change Term.subst sigma (nil (V := [])) = nil (V := V)
        exact subst_nil sigma
      unfold FunctionDefinition.equationBody at opened
      dsimp only [Form.subst] at opened
      rw [leftTerm, rightTerm] at opened
      exact opened
  | actual =>
      let constructor : grammar.ConstructorAt .witness :=
        { val := .empty, property := rfl }
      have raw := passClauseJoint (mode := mode) (V := V) (H := [])
        .actual constructor
      change JointDerives permutationFamily mode []
        ((declaration .actual).equationFormulaAt V constructor) at raw
      unfold FunctionDefinition.equationFormulaAt at raw
      rw [Form.rename_empty_eq_subst_empty V
        ((declaration .actual).equationFormula constructor)] at raw
      let sigma : Sub sig [] V :=
        fun sort entry => False.elim (Var.empty sort entry)
      have opened := JointDerives.openQuantifiedEquation sigma
        ((declaration .actual).equationBody constructor) raw
      have leftTerm : Term.subst sigma
          ((declaration .actual).equationLeft constructor) =
          call .actual (emptyWitnessTerm V) := by
        unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
        erw [Term.subst]
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ =>
            change Term.subst sigma (emptyWitnessTerm (V := [])) =
              emptyWitnessTerm V
            exact subst_emptyWitness sigma
      have rightTerm : Term.subst sigma
          (((declaration .actual).equation constructor).right) = leaf := by
        change Term.subst sigma (leaf (V := [])) = leaf (V := V)
        exact subst_leaf sigma
      unfold FunctionDefinition.equationBody at opened
      dsimp only [Form.subst] at opened
      rw [leftTerm, rightTerm] at opened
      exact opened
  | expected =>
      let constructor : grammar.ConstructorAt .witness :=
        { val := .empty, property := rfl }
      have raw := passClauseJoint (mode := mode) (V := V) (H := [])
        .expected constructor
      change JointDerives permutationFamily mode []
        ((declaration .expected).equationFormulaAt V constructor) at raw
      unfold FunctionDefinition.equationFormulaAt at raw
      rw [Form.rename_empty_eq_subst_empty V
        ((declaration .expected).equationFormula constructor)] at raw
      let sigma : Sub sig [] V :=
        fun sort entry => False.elim (Var.empty sort entry)
      have opened := JointDerives.openQuantifiedEquation sigma
        ((declaration .expected).equationBody constructor) raw
      have leftTerm : Term.subst sigma
          ((declaration .expected).equationLeft constructor) =
          call .expected (emptyWitnessTerm V) := by
        unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
        erw [Term.subst]
        congr 1
        funext index
        match index with
        | Fin.mk 0 _ =>
            change Term.subst sigma (emptyWitnessTerm (V := [])) =
              emptyWitnessTerm V
            exact subst_emptyWitness sigma
      have rightTerm : Term.subst sigma
          (((declaration .expected).equation constructor).right) = leaf := by
        change Term.subst sigma (leaf (V := [])) = leaf (V := V)
        exact subst_leaf sigma
      unfold FunctionDefinition.equationBody at opened
      dsimp only [Form.subst] at opened
      rw [leftTerm, rightTerm] at opened
      exact opened

theorem jointEmptyValid {V : List Kind} :
    JointDerives permutationFamily .free []
      (valid (emptyWitnessTerm V) (nil (V := V)) (nil (V := V))) :=
  JointDerives.conjIntro (basePassEquation (V := V) .free .source)
    (JointDerives.conjIntro (basePassEquation (V := V) .free .target)
      (JointDerives.eqTrans (basePassEquation (V := V) .free .actual)
        (JointDerives.eqSymm (basePassEquation (V := V) .free .expected))))

theorem jointEmptyPerm :
    JointDerives permutationFamily .free [] (perm (V := []) nil nil) :=
  JointDerives.exIntro (sort := Kind.witness)
    (valid (.var (.head (V := []) Kind.witness))
      (Term.rename (Ren.weaken Kind.witness) (nil (V := [])))
      (Term.rename (Ren.weaken Kind.witness) (nil (V := []))))
    (emptyWitnessTerm []) (by
      rw [open_perm_head]
      exact jointEmptyValid (V := []))

/-! The following lemmas justify the finite composition used by the
permutation proofs. A closed equation for every cited clause is available in
any represented variable scope. Ordinary consumers can therefore work at that
scope and have every cited equation discharged in the joint judgment. -/

private abbrev rawEmpty (V : List Kind) : Sub sig [] V :=
  fun _ entry => nomatch entry

private abbrev closedMap (V : List Kind) : Sub sig [] V :=
  fun sort entry => False.elim (Var.empty sort entry)

theorem clauseDerivesAt {mode : RMode} {V : List Kind}
    (K : List (Form sig V)) (clause : Clause) :
    JointDerives permutationFamily mode K
      (Form.subst (closedMap V) clause.statement) := by
  have unrestricted : JointDerives permutationFamily mode []
      (Form.subst (closedMap V) clause.statement) := by
    unfold Clause.statement
    have raw := passClauseJoint (mode := mode) (V := V) (H := [])
      clause.pass clause.node
    change JointDerives permutationFamily mode []
      ((declaration clause.pass).equationFormulaAt V clause.node) at raw
    unfold FunctionDefinition.equationFormulaAt at raw
    rw [Form.rename_empty_eq_subst_empty V
      ((declaration clause.pass).equationFormula clause.node)] at raw
    exact raw
  induction K with
  | nil => exact unrestricted
  | cons formula rest induction => exact JointDerives.weaken induction

theorem dischargeClausesAt {mode : RMode} {V : List Kind}
    {K : List (Form sig V)} {clauses : List Clause} {goal : Form sig V}
    (proof : Derives sig mode
      (clauses.map (fun clause => Form.subst (closedMap V) clause.statement) ++
        K) goal) :
    JointDerives permutationFamily mode K goal := by
  induction clauses generalizing K goal with
  | nil => exact JointDerives.ofDerives proof
  | cons clause rest induction =>
      have body : Derives sig mode
          (rest.map (fun current =>
            Form.subst (closedMap V) current.statement) ++ K)
          (.imp (Form.subst (closedMap V) clause.statement) goal) :=
        Derives.impIntro proof
      exact JointDerives.impElim
        (induction body) (clauseDerivesAt (mode := mode) K clause)

/-- The common-head law in the joint judgment at any represented scope.
The proof cites all four pass definitions and discharges them without a
consumer hypothesis. -/
theorem jointKeepImpAt {V : List Kind} {H : List (Form sig V)}
    (a : Expr V item) (xs ys : Expr V ctx) :
    JointDerives permutationFamily .free H
      (.imp (perm xs ys) (perm (cons a xs) (cons a ys))) := by
  let equations : List (Form sig V) :=
    keepClauses.map (fun clause =>
      Form.subst (closedMap V) clause.statement)
  let total : List (Form sig V) := equations ++ (perm xs ys :: H)
  have clauses (pass : Pass) : Available .free total (keepClause pass) := by
    unfold Available
    change Derives sig .free total
      (Form.subst (rawEmpty V) (keepClause pass).statement)
    have maps : rawEmpty V = closedMap V := by
      funext sort entry
      cases entry
    rw [Form.subst_congr (rawEmpty V) (closedMap V)
      (by intro sort entry; exact congrFun (congrFun maps sort) entry)]
    apply Derives.hyp
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact Exists.intro (keepClause pass) (And.intro (by
      cases pass <;> simp [keepClauses, keepClause]) rfl)
  have premise : Derives sig .free total (perm xs ys) := by
    apply Derives.hyp
    exact List.mem_append_right _ (List.Mem.head H)
  have kept : Derives sig .free total
      (perm (cons a xs) (cons a ys)) :=
    perm_keep (m := .free) (H := total) (clauses := clauses) a premise
  exact JointDerives.impIntro
    (dischargeClausesAt (V := V) (K := perm xs ys :: H) kept)

theorem jointKeepApply {V : List Kind} {H : List (Form sig V)}
    (a : Expr V item) (xs ys : Expr V ctx)
    (proof : JointDerives permutationFamily .free H (perm xs ys)) :
    JointDerives permutationFamily .free H (perm (cons a xs) (cons a ys)) :=
  JointDerives.impElim (jointKeepImpAt (H := H) a xs ys) proof

/-- Any cited clause formula is available after shifting its closed statement
to an arbitrary represented scope. -/
private theorem availableShifted {V : List Kind}
    {K : List (Form sig V)} {clauses : List Clause} {clause : Clause}
    (member : List.Mem clause clauses) :
    Available .free
      (clauses.map (fun current =>
        Form.subst (closedMap V) current.statement) ++ K) clause := by
  unfold Available
  change Derives sig .free
    (clauses.map (fun current =>
      Form.subst (closedMap V) current.statement) ++ K)
    (Form.subst (rawEmpty V) clause.statement)
  have maps : rawEmpty V = closedMap V := by
    funext sort entry
    cases entry
  rw [Form.subst_congr (rawEmpty V) (closedMap V)
    (by intro sort entry; exact congrFun (congrFun maps sort) entry)]
  apply Derives.hyp
  apply List.mem_append_left
  exact List.mem_map.mpr (Exists.intro clause (And.intro member rfl))

theorem jointSwapImpAt {V : List Kind} {H : List (Form sig V)}
    (a b : Expr V item) (xs ys : Expr V ctx) :
    JointDerives permutationFamily .free H
      (.imp (perm xs ys)
        (perm (cons a (cons b xs)) (cons b (cons a ys)))) := by
  let equations : List (Form sig V) :=
    swapClauses.map (fun clause =>
      Form.subst (closedMap V) clause.statement)
  let total : List (Form sig V) := equations ++ (perm xs ys :: H)
  have clauses (pass : Pass) : Available .free total (swapClause pass) :=
    availableShifted (K := perm xs ys :: H)
      (by
        cases pass <;> repeat' first
          | exact List.Mem.head _
          | apply List.Mem.tail)
  have premise : Derives sig .free total (perm xs ys) := by
    apply Derives.hyp
    exact List.mem_append_right _ (List.Mem.head H)
  have swapped : Derives sig .free total
      (perm (cons a (cons b xs)) (cons b (cons a ys))) :=
    perm_swap (m := .free) (H := total) (clauses := clauses) a b premise
  exact JointDerives.impIntro
    (dischargeClausesAt (V := V) (K := perm xs ys :: H) swapped)

theorem jointSwapApply {V : List Kind} {H : List (Form sig V)}
    (a b : Expr V item) (xs ys : Expr V ctx)
    (proof : JointDerives permutationFamily .free H (perm xs ys)) :
    JointDerives permutationFamily .free H
      (perm (cons a (cons b xs)) (cons b (cons a ys))) :=
  JointDerives.impElim (jointSwapImpAt (H := H) a b xs ys) proof

theorem jointTransImpAt {V : List Kind} {H : List (Form sig V)}
    (xs middle ys : Expr V ctx) :
    JointDerives permutationFamily .free H
      (.imp (perm xs middle) (.imp (perm middle ys) (perm xs ys))) := by
  let equations : List (Form sig V) :=
    transClauses.map (fun clause =>
      Form.subst (closedMap V) clause.statement)
  let total : List (Form sig V) :=
    equations ++ (perm middle ys :: perm xs middle :: H)
  have clauses (pass : Pass) : Available .free total (transClause pass) :=
    availableShifted (K := perm middle ys :: perm xs middle :: H)
      (by
        cases pass <;> repeat' first
          | exact List.Mem.head _
          | apply List.Mem.tail)
  have rightProof : Derives sig .free total (perm middle ys) :=
    Derives.hyp (List.mem_append_right _ (List.Mem.head _))
  have leftProof : Derives sig .free total (perm xs middle) :=
    Derives.hyp (List.mem_append_right _ (.tail _ (.head _)))
  have composed : Derives sig .free total (perm xs ys) :=
    perm_trans (m := .free) (H := total) (clauses := clauses)
      leftProof rightProof
  exact JointDerives.impIntro (JointDerives.impIntro
    (dischargeClausesAt (V := V)
      (K := perm middle ys :: perm xs middle :: H) composed))

theorem jointTransApply {V : List Kind} {H : List (Form sig V)}
    {xs middle ys : Expr V ctx}
    (left : JointDerives permutationFamily .free H (perm xs middle))
    (right : JointDerives permutationFamily .free H (perm middle ys)) :
    JointDerives permutationFamily .free H (perm xs ys) :=
  JointDerives.impElim
    (JointDerives.impElim (jointTransImpAt (H := H) xs middle ys) left)
    right


private theorem symmetryRenameComp (pre : List Kind) (sort : Kind) :
    Ren.comp
        (Ren.lift ctx (Ren.lift ctx (Ren.weaken (V := pre) sort)))
        (Ren.comp (Ren.weaken (V := ctx :: pre) ctx)
          (Ren.weaken (V := pre) ctx)) =
      Ren.comp (Ren.weaken (V := ctx :: sort :: pre) ctx)
        (Ren.comp (Ren.weaken (V := sort :: pre) ctx)
          (Ren.weaken (V := pre) sort)) := by
  funext sort entry
  rfl

private def openSymSub {V : List Kind} (xs ys : Expr V ctx) :
    Sub sig (ctx :: ctx :: V) V :=
  fun _ entry =>
    match entry with
    | .head _ => ys
    | .tail _ first =>
        match first with
        | .head _ => xs
        | .tail _ older => .var older

@[simp] private theorem openSymSub_head {V : List Kind}
    (xs ys : Expr V ctx) :
    Term.subst (openSymSub xs ys)
      (Term.var (Var.head (V := ctx :: V) ctx)) = ys := rfl

@[simp] private theorem openSymSub_tail_head {V : List Kind}
    (xs ys : Expr V ctx) :
    Term.subst (openSymSub xs ys)
      (Term.var (.tail ctx (.head (V := V) ctx))) = xs := rfl

private theorem openSymSub_comp {V : List Kind} (xs ys : Expr V ctx) :
    Sub.comp (Sub.head ctx ys) (Sub.lift ctx (Sub.head ctx xs)) =
      openSymSub xs ys := by
  funext sort entry
  cases entry with
  | head _ => rfl
  | tail _ first =>
      cases first with
      | head _ =>
          simp only [Sub.comp, Sub.lift, Sub.head, openSymSub]
          exact Term.open_weaken ctx ys xs
      | tail _ older => rfl

private theorem openSymSub_lift_twice {V : List Kind}
    (xs ys : Expr V ctx) {sort : Kind} (t : Term sig V sort) :
    Term.subst (openSymSub xs ys)
      (Term.rename (Ren.weaken ctx)
        (Term.rename (Ren.weaken ctx) t)) = t := by
  induction t with
  | var x =>
      simp only [Term.subst, Term.rename, Ren.weaken, Var.weaken, openSymSub]
  | apply function arguments induction =>
      simp only [Term.subst, Term.rename]
      congr 1
      funext index
      exact induction index

private theorem openSymmetryInner {V : List Kind}
    (w : Term sig V .witness)
    (xs ys : Term sig V ctx) :
    Form.openBinder ys
      (Form.subst (Sub.lift ctx (Sub.head ctx xs))
        ((valid
          (Term.rename (Ren.weaken ctx)
            (Term.rename (Ren.weaken ctx) w))
          (.var (.tail ctx (.head (V := V) ctx)))
          (.var (.head (V := ctx :: V) ctx))).imp
        (perm
          (.var (.head (V := ctx :: V) ctx))
          (.var (.tail ctx (.head (V := V) ctx)))))) =
    Form.imp (valid w xs ys) (perm ys xs) := by
  unfold Form.openBinder
  rw [Form.subst_comp, openSymSub_comp]
  simp only [Form.subst, valid, perm, subst_call, openSymSub_lift_twice,
    Term.subst_lift_weaken, openSymSub_head, openSymSub_tail_head]
  dsimp only [Term.subst, Sub.lift]
  rfl

private def symmetryMotive {V : List Kind} :
    forall sort : Kind, Form sig (sort :: V)
  | .witness =>
      let x : Term sig (ctx :: ctx :: Kind.witness :: V) ctx :=
        .var (.tail ctx (.head (V := Kind.witness :: V) ctx))
      let y : Term sig (ctx :: ctx :: Kind.witness :: V) ctx :=
        .var (.head (V := ctx :: Kind.witness :: V) ctx)
      let w : Term sig (ctx :: ctx :: Kind.witness :: V) Kind.witness :=
        .var (.tail ctx (.tail ctx (.head (V := V) Kind.witness)))
      .all ctx (.all ctx (.imp (valid w x y) (perm y x)))
  | sort => .eq (.var (.head (V := V) sort)) (.var (.head (V := V) sort))

private theorem symmetryInstantiated (pre : List Kind)
    (w : Term sig (pre ++ []) .witness) :
    Form.instantiateUnder pre w (symmetryMotive (V := []) Kind.witness) =
      .all ctx (.all ctx
        (.imp
          (valid
            (Term.rename (Ren.weaken ctx)
              (Term.rename (Ren.weaken ctx) w))
            (.var (.tail ctx (.head (V := pre ++ []) ctx)))
            (.var (.head (V := ctx :: (pre ++ [])) ctx)))
          (perm
            (.var (.head (V := ctx :: (pre ++ [])) ctx))
            (.var (.tail ctx (.head (V := pre ++ []) ctx)))))) := by
  unfold Form.instantiateUnder
  rw [Form.openBinder_rename_lift]
  simp only [symmetryMotive, Form.subst, valid, perm, subst_call]
  rfl

private theorem openBinder_symmetryMotive {V : List Kind}
    (w : Term sig V Kind.witness) :
    Form.openBinder w (symmetryMotive (V := V) Kind.witness) =
      .all ctx (.all ctx
        (.imp
          (valid
            (Term.rename (Ren.weaken ctx)
              (Term.rename (Ren.weaken ctx) w))
            (.var (.tail ctx (.head (V := V) ctx)))
            (.var (.head (V := ctx :: V) ctx)))
          (perm
            (.var (.head (V := ctx :: V) ctx))
            (.var (.tail ctx (.head (V := V) ctx)))))) := by
  unfold Form.openBinder symmetryMotive
  simp only [Form.subst, valid, perm, subst_call]
  rfl

private theorem rename_symmetryMotive {V W : List Kind} (rho : Ren V W)
    (sort : Kind) :
    Form.rename (Ren.lift sort rho) (symmetryMotive (V := V) sort) =
      symmetryMotive (V := W) sort := by
  cases sort with
  | witness =>
      dsimp only [symmetryMotive]
      simp only [Form.rename, rename_valid, rename_perm, Term.rename,
        Ren.lift]
  | _ =>
      dsimp only [symmetryMotive]
      simp only [Form.rename, Term.rename, Ren.lift]

private theorem symmetryApplyAny {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    (w : Term sig V .witness)
    (ih : JointDerives permutationFamily mode H
      (Form.openBinder w (symmetryMotive (V := V) Kind.witness)))
    (xs ys : Term sig V ctx)
    (proof : JointDerives permutationFamily mode H (valid w xs ys)) :
    JointDerives permutationFamily mode H (perm ys xs) := by
  rw [openBinder_symmetryMotive] at ih
  have atX := JointDerives.allElim (body := _) xs ih
  have atY := JointDerives.allElim (body := _) ys atX
  rw [openSymmetryInner] at atY
  exact JointDerives.impElim atY proof

private theorem symmetryApply {mode : RMode} {pre : List Kind}
    {H : List (Form sig (pre ++ []))}
    (w : Term sig (pre ++ []) .witness)
    (ih : JointDerives permutationFamily mode H
      (Form.instantiateUnder pre w ((symmetryMotive (V := []) Kind.witness))))
    (xs ys : Term sig (pre ++ []) ctx)
    (proof : JointDerives permutationFamily mode H (valid w xs ys)) :
    JointDerives permutationFamily mode H (perm ys xs) := by
  rw [symmetryInstantiated pre w] at ih
  have atX := JointDerives.allElim (body := _) xs ih
  have atY := JointDerives.allElim (body := _) ys atX
  rw [openSymmetryInner] at atY
  exact JointDerives.impElim atY proof


theorem open_perm_left {V : List Kind} (a b : Expr V ctx) :
    Form.openBinder a
      (perm (.var (.head (V := V) ctx)) (Term.rename (Ren.weaken ctx) b)) =
    perm a b := by
  have aOpen : Term.subst (Sub.head ctx a)
      (Term.var (Var.head (V := V) ctx)) = a := rfl
  have bOpen : Term.subst (Sub.head ctx a)
      (Term.rename (Ren.weaken ctx) b) = b := Term.open_weaken ctx a b
  have weakened := Term.subst_lift_weaken .witness (Sub.head ctx a)
    (Term.rename (Ren.weaken ctx) b)
  unfold Form.openBinder perm valid
  simp only [Form.subst, subst_call, Sub.lift, Term.subst]
  rw [weakened]
  rw [Term.subst_lift_weaken .witness (Sub.head ctx a)
    (Term.var (Var.head (V := V) ctx))]
  simp only [aOpen, bOpen]

theorem open_perm_right {V : List Kind} (a b : Expr V ctx) :
    Form.openBinder b
      (perm (Term.rename (Ren.weaken ctx) a) (.var (.head (V := V) ctx))) =
    perm a b := by
  have bOpen : Term.subst (Sub.head ctx b)
      (Term.var (Var.head (V := V) ctx)) = b := rfl
  have aOpen : Term.subst (Sub.head ctx b)
      (Term.rename (Ren.weaken ctx) a) = a := Term.open_weaken ctx b a
  have weakened := Term.subst_lift_weaken .witness (Sub.head ctx b)
    (Term.rename (Ren.weaken ctx) a)
  unfold Form.openBinder perm valid
  simp only [Form.subst, subst_call, Sub.lift, Term.subst]
  rw [weakened]
  rw [Term.subst_lift_weaken .witness (Sub.head ctx b)
    (Term.var (Var.head (V := V) ctx))]
  simp only [aOpen, bOpen]

theorem perm_replace_left {family : DefinitionFamily grammar rank}
    {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {a b c : Expr V ctx}
    (equal : JointDerives family mode H (.eq a b))
    (proof : JointDerives family mode H (perm a c)) :
    JointDerives family mode H (perm b c) := by
  let slot : Form sig (ctx :: V) :=
    perm (.var (.head (V := V) ctx))
      (Term.rename (Ren.weaken ctx) c)
  have atLeft : JointDerives family mode H (Form.openBinder a slot) := by
    change JointDerives family mode H
      (Form.openBinder a
        (perm (.var (.head (V := V) ctx))
          (Term.rename (Ren.weaken ctx) c)))
    rw [open_perm_left]
    exact proof
  have replaced := JointDerives.eqReplace equal slot atLeft
  change JointDerives family mode H
    (Form.openBinder b
      (perm (.var (.head (V := V) ctx))
        (Term.rename (Ren.weaken ctx) c))) at replaced
  rwa [open_perm_left] at replaced

theorem perm_replace_right {family : DefinitionFamily grammar rank}
    {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {a b c : Expr V ctx}
    (equal : JointDerives family mode H (.eq b c))
    (proof : JointDerives family mode H (perm a b)) :
    JointDerives family mode H (perm a c) := by
  let slot : Form sig (ctx :: V) :=
    perm (Term.rename (Ren.weaken ctx) a) (.var (.head (V := V) ctx))
  have atRight : JointDerives family mode H (Form.openBinder b slot) := by
    change JointDerives family mode H
      (Form.openBinder b
        (perm (Term.rename (Ren.weaken ctx) a)
          (.var (.head (V := V) ctx))))
    rw [open_perm_right]
    exact proof
  have replaced := JointDerives.eqReplace equal slot atRight
  change JointDerives family mode H
    (Form.openBinder c
      (perm (Term.rename (Ren.weaken ctx) a)
        (.var (.head (V := V) ctx)))) at replaced
  rwa [open_perm_right] at replaced

private theorem weakenClosedAll {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {formula : Form sig V}
    (proof : JointDerives permutationFamily mode [] formula) :
    JointDerives permutationFamily mode H formula := by
  induction H with
  | nil => exact proof
  | cons formula rest induction =>
      exact JointDerives.weaken (extra := formula) induction

private theorem jointEmptyPermAt (V : List Kind) :
    JointDerives permutationFamily .free []
      (perm (V := V) (nil (V := V)) (nil (V := V))) := by
  have renamed := JointDerives.rename (family := permutationFamily)
    (V := []) (W := V)
    (fun sort entry => False.elim (Var.empty sort entry)) jointEmptyPerm
  simpa only [Form.renameList, rename_perm, rename_nil] using renamed

/-- If both displayed endpoints of a witness are empty, its validity gives
the symmetric empty permutation. This also handles witnesses whose pass
equations fix both endpoints to the empty context. -/
private theorem symmetricFromNil {V : List Kind}
    {H : List (Form sig V)} (w : Expr V .witness)
    (xs ys : Expr V ctx)
    (sourceNil : JointDerives permutationFamily .free H
      (.eq (call .source w) nil))
    (targetNil : JointDerives permutationFamily .free H
      (.eq (call .target w) nil))
    (validity : JointDerives permutationFamily .free H (valid w xs ys)) :
    JointDerives permutationFamily .free H (perm ys xs) := by
  have sourceEq := JointDerives.conjElimLeft validity
  have targetEq := JointDerives.conjElimLeft
    (JointDerives.conjElimRight validity)
  have xsNil := JointDerives.eqTrans (JointDerives.eqSymm sourceEq) sourceNil
  have ysNil := JointDerives.eqTrans (JointDerives.eqSymm targetEq) targetNil
  have base := weakenClosedAll (H := H) (jointEmptyPermAt V)
  have replacedLeft := perm_replace_left (family := permutationFamily)
    (mode := .free) (H := H) (JointDerives.eqSymm ysNil) base
  exact perm_replace_right (family := permutationFamily)
    (mode := .free) (H := H) (JointDerives.eqSymm xsNil) replacedLeft



private theorem rename_emptyWitness {V W : List Kind} (rho : Ren V W) :
    Term.rename rho (emptyWitnessTerm V) = emptyWitnessTerm W := by
  unfold emptyWitnessTerm Form.constructorTerm
  rw [Term.rename]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem rename_nil_term {V W : List Kind} (rho : Ren V W) :
    Term.rename rho (nil (V := V)) = nil (V := W) := by
  unfold nil
  rw [Term.rename]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem rename_symmetryInstantiated (pre : List Kind)
    (sort : Kind) (w : Term sig (pre ++ []) Kind.witness) :
    Form.rename (Ren.weaken sort)
      (Form.instantiateUnder pre w ((symmetryMotive (V := []) Kind.witness))) =
    Form.instantiateUnder (sort :: pre) (Term.rename (Ren.weaken sort) w)
      ((symmetryMotive (V := []) Kind.witness)) := by
  rw [symmetryInstantiated pre w]
  rw [symmetryInstantiated (sort :: pre) (Term.rename (Ren.weaken sort) w)]
  simp only [Form.rename, rename_valid, rename_perm, Term.rename_comp,
    Term.rename, Ren.lift]
  rw [symmetryRenameComp]

private theorem renameKeep {V W : List Kind} (rho : Ren V W)
    (a : Expr V item) (w : Expr V Kind.witness) :
    Term.rename rho (keep a w) =
      keep (Term.rename rho a) (Term.rename rho w) := by
  unfold keep
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem renameSwap {V W : List Kind} (rho : Ren V W)
    (a b : Expr V item) (w : Expr V Kind.witness) :
    Term.rename rho (swap a b w) =
      swap (Term.rename rho a) (Term.rename rho b) (Term.rename rho w) := by
  unfold swap
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

private theorem renameTrans {V W : List Kind} (rho : Ren V W)
    (m : Expr V ctx) (l r : Expr V Kind.witness) :
    Term.rename rho (PermutationTheory.trans m l r) =
      PermutationTheory.trans (Term.rename rho m) (Term.rename rho l) (Term.rename rho r) := by
  unfold PermutationTheory.trans
  rw [Term.rename]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

private theorem keepConstructorTerm {V : List Kind} :
    Form.constructorTerm (V := V) grammar Node.keep =
      keep (.var (.head (V := Kind.witness :: V) item))
        (.var (.tail item (.head (V := V) Kind.witness))) := by
  dsimp only [Form.constructorTerm, PermutationTheory.keep, fields]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem swapConstructorTerm {V : List Kind} :
    Form.constructorTerm (V := V) grammar Node.swap =
      swap (.var (.head (V := item :: Kind.witness :: V) item))
        (.var (.tail item (.head (V := Kind.witness :: V) item)))
        (.var (.tail item (.tail item (.head (V := V) Kind.witness)))) := by
  dsimp only [Form.constructorTerm, PermutationTheory.swap, fields]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

private theorem transConstructorTerm {V : List Kind} :
    Form.constructorTerm (V := V) grammar Node.trans =
      PermutationTheory.trans (.var (.head (V := Kind.witness :: Kind.witness :: V) ctx))
        (.var (.tail ctx (.head (V := Kind.witness :: V) Kind.witness)))
        (.var (.tail ctx (.tail Kind.witness (.head (V := V) Kind.witness)))) := by
  dsimp only [Form.constructorTerm, PermutationTheory.trans, fields]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl
  | Fin.mk 2 _ => rfl

private def identityMotive : forall sort : Kind, Form sig (sort :: [])
  | sort => .eq (.var (.head (V := []) sort)) (.var (.head (V := []) sort))

private theorem identityCase (constructor : grammar.Constructor) :
    JointDerives permutationFamily .free []
      (Form.inductionCase grammar identityMotive constructor) := by
  cases constructor with
  | original symbol =>
      cases symbol
      all_goals
        rw [Form.inductionCase_eq]
        simp [fields]
        repeat' apply JointDerives.allIntro
        repeat' apply JointDerives.impIntro
        unfold Form.instantiateUnder identityMotive Form.openBinder
        simp only [Form.subst, Form.rename, Term.subst, Term.rename]
        try exact JointDerives.eqRefl _
  | leaf =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder identityMotive Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename]
      exact JointDerives.eqRefl _
  | branch =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder identityMotive Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename]
      exact JointDerives.eqRefl _
  | empty =>
      rw [Form.inductionCase_eq]
      simp [fields]
      unfold Form.instantiateUnder identityMotive Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename]
      exact JointDerives.eqRefl _
  | keep =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder identityMotive Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename]
      exact JointDerives.eqRefl _
  | swap =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder identityMotive Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename]
      exact JointDerives.eqRefl _
  | trans =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder identityMotive Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename]
      exact JointDerives.eqRefl _
  | selectHere | selectThere | partEmpty | partLeft | partRight =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      unfold Form.instantiateUnder identityMotive Form.openBinder
      simp only [Form.subst, Form.rename, Term.subst, Term.rename]
      exact JointDerives.eqRefl _
theorem jointValidSymmetry :
    JointDerives permutationFamily .free []
      (.all Kind.witness ((symmetryMotive (V := []) Kind.witness))) := by
  apply JointDerives.induct (family := permutationFamily) (mode := .free) (H := [])
    (symmetryMotive (V := []))
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol
      all_goals exact identityCase _
  | leaf => exact identityCase _
  | branch => exact identityCase _
  | empty =>
      rw [Form.inductionCase_eq]
      simp [fields]
      change JointDerives permutationFamily .free []
        (Form.instantiateUnder (V := []) [] (emptyWitnessTerm (V := []))
          ((symmetryMotive (V := []) Kind.witness)))
      rw [symmetryInstantiated (pre := []) (w := emptyWitnessTerm (V := []))]
      apply JointDerives.allIntro
      apply JointDerives.allIntro
      apply JointDerives.impIntro
      let xs : Expr [ctx, ctx] ctx := .var (.tail ctx (.head (V := []) ctx))
      let ys : Expr [ctx, ctx] ctx := .var (.head (V := [ctx]) ctx)
      let w : Expr [ctx, ctx] Kind.witness :=
        Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) (emptyWitnessTerm (V := [])))
      have validity : JointDerives permutationFamily .free
          (valid w xs ys :: []) (valid w xs ys) :=
        JointDerives.hyp (List.Mem.head _)
      have sourceEq : JointDerives permutationFamily .free
          (valid w xs ys :: []) (.eq (call .source w) xs) :=
        JointDerives.conjElimLeft validity
      have targetEq : JointDerives permutationFamily .free
          (valid w xs ys :: []) (.eq (call .target w) ys) :=
        JointDerives.conjElimLeft (JointDerives.conjElimRight validity)
      have sourceNil : JointDerives permutationFamily .free
          (valid w xs ys :: []) (.eq (call .source w) nil) := by
        have equation := JointDerives.weaken (extra := valid w xs ys)
          (basePassEquation (V := [ctx, ctx]) .free .source)
        rw [<- rename_emptyWitness (rho := Ren.weaken ctx) (V := [ctx]),
          <- rename_emptyWitness (rho := Ren.weaken ctx) (V := [])] at equation
        exact equation
      have targetNil : JointDerives permutationFamily .free
          (valid w xs ys :: []) (.eq (call .target w) nil) := by
        have equation := JointDerives.weaken (extra := valid w xs ys)
          (basePassEquation (V := [ctx, ctx]) .free .target)
        rw [<- rename_emptyWitness (rho := Ren.weaken ctx) (V := [ctx]),
          <- rename_emptyWitness (rho := Ren.weaken ctx) (V := [])] at equation
        exact equation
      have xsNil : JointDerives permutationFamily .free
          (valid w xs ys :: []) (.eq xs nil) :=
        JointDerives.eqTrans (JointDerives.eqSymm sourceEq) sourceNil
      have ysNil : JointDerives permutationFamily .free
          (valid w xs ys :: []) (.eq ys nil) :=
        JointDerives.eqTrans (JointDerives.eqSymm targetEq) targetNil
      have base : JointDerives permutationFamily .free []
          (perm (nil (V := [ctx, ctx])) (nil (V := [ctx, ctx]))) := by
        have renamed := JointDerives.rename
          (family := permutationFamily) (V := []) (W := [ctx, ctx])
          (fun sort entry => False.elim (Var.empty sort entry)) jointEmptyPerm
        simpa only [Form.renameList, rename_perm, rename_nil_term] using renamed
      have replacedLeft := perm_replace_left (JointDerives.eqSymm ysNil)
        (JointDerives.weaken (extra := valid w xs ys) base)
      exact perm_replace_right (JointDerives.eqSymm xsNil) replacedLeft
  | keep =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      let a0 : Expr [item, Kind.witness] item :=
        .var (.head (V := [Kind.witness]) item)
      let w0 : Expr [item, Kind.witness] Kind.witness :=
        .var (.tail item (.head (V := []) Kind.witness))
      rw [keepConstructorTerm]
      change JointDerives permutationFamily .free _
        (Form.instantiateUnder [item, Kind.witness] (keep a0 w0)
          ((symmetryMotive (V := []) Kind.witness)))
      let Hfields : List (Form sig [item, Kind.witness]) :=
        Form.constructorHypothesis grammar (symmetryMotive (V := [])) Node.keep 1 ::
          Form.constructorHypothesis grammar (symmetryMotive (V := [])) Node.keep 0 ::
            Form.renameList (Ren.weaken item) (Form.renameList (Ren.weaken Kind.witness) [])
      have ih0 : JointDerives permutationFamily .free Hfields
          (Form.instantiateUnder [item, Kind.witness] w0
            ((symmetryMotive (V := []) Kind.witness))) :=
        JointDerives.hyp (family := permutationFamily) (mode := .free)
          (List.Mem.head _)
      have ih1 := JointDerives.rename (family := permutationFamily)
        (mode := .free) (Ren.weaken ctx) ih0
      rw [rename_symmetryInstantiated (pre := [item, Kind.witness])
        (sort := ctx) (w := w0)] at ih1
      have ih2 := JointDerives.rename (family := permutationFamily)
        (mode := .free) (Ren.weaken ctx) ih1
      let w1 : Expr [ctx, item, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx) w0
      rw [rename_symmetryInstantiated
        (pre := [ctx, item, Kind.witness]) (sort := ctx)
        (w := w1)] at ih2
      rw [symmetryInstantiated (pre := [item, Kind.witness]) (w := keep a0 w0)]
      apply JointDerives.allIntro
      apply JointDerives.allIntro
      apply JointDerives.impIntro
      let a2 : Expr [ctx, ctx, item, Kind.witness] item :=
        Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) a0)
      let w2 : Expr [ctx, ctx, item, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) w0)
      let xs : Expr [ctx, ctx, item, Kind.witness] ctx :=
        .var (.tail ctx (.head (V := [item, Kind.witness]) ctx))
      let ys : Expr [ctx, ctx, item, Kind.witness] ctx :=
        .var (.head (V := [ctx, item, Kind.witness]) ctx)
      let wKeep : Expr [ctx, ctx, item, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) (keep a0 w0))
      let H2 : List (Form sig [ctx, ctx, item, Kind.witness]) :=
        valid wKeep xs ys ::
          Form.renameList (Ren.weaken ctx)
            (Form.renameList (Ren.weaken ctx) Hfields)
      have validity : JointDerives permutationFamily .free H2 (valid wKeep xs ys) :=
        JointDerives.hyp (family := permutationFamily) (mode := .free)
          (List.Mem.head _)
      have sourceEq : JointDerives permutationFamily .free H2
          (.eq (call .source wKeep) xs) := JointDerives.conjElimLeft validity
      have targetEq : JointDerives permutationFamily .free H2
          (.eq (call .target wKeep) ys) :=
        JointDerives.conjElimLeft (JointDerives.conjElimRight validity)
      have joinsEq : JointDerives permutationFamily .free H2
          (.eq (call .actual wKeep) (call .expected wKeep)) :=
        JointDerives.conjElimRight (JointDerives.conjElimRight validity)
      have wKeepEq : wKeep = keep a2 w2 := by
        dsimp only [wKeep, a2, w2]
        rw [renameKeep, renameKeep]
      rw [wKeepEq] at sourceEq targetEq joinsEq
      have sourceEq' := keep_source_equation (mode := .free) (H := H2) a2 w2
      have targetEq' := keep_target_equation (mode := .free) (H := H2) a2 w2
      have actualEq' := keep_actual_equation (mode := .free) (H := H2) a2 w2
      have expectedEq' := keep_expected_equation (mode := .free) (H := H2) a2 w2
      have xsEq : JointDerives permutationFamily .free H2
          (.eq xs (cons a2 (call .source w2))) :=
        JointDerives.eqTrans (JointDerives.eqSymm sourceEq) sourceEq'
      have ysEq : JointDerives permutationFamily .free H2
          (.eq ys (cons a2 (call .target w2))) :=
        JointDerives.eqTrans (JointDerives.eqSymm targetEq) targetEq'
      have joinsW : JointDerives permutationFamily .free H2
          (.eq (call .actual w2) (call .expected w2)) :=
        JointDerives.eqTrans
          (JointDerives.eqTrans (JointDerives.eqSymm actualEq') joinsEq)
          expectedEq'
      have validW : JointDerives permutationFamily .free H2
          (valid w2 (call .source w2) (call .target w2)) :=
        JointDerives.conjIntro (JointDerives.eqRefl _)
          (JointDerives.conjIntro (JointDerives.eqRefl _) joinsW)
      have ih2W := JointDerives.weaken (extra := valid wKeep xs ys) ih2
      have tailPerm : JointDerives permutationFamily .free H2
          (perm (call .target w2) (call .source w2)) :=
        symmetryApply (pre := [ctx, ctx, item, Kind.witness]) w2 ih2W
          (call .source w2) (call .target w2) validW
      have keepPerm := jointKeepApply (H := H2) a2
        (call .target w2) (call .source w2) tailPerm
      have kept := perm_replace_left (JointDerives.eqSymm ysEq) keepPerm
      exact perm_replace_right (JointDerives.eqSymm xsEq) kept
  | swap =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      let a0 : Expr [item, item, Kind.witness] item :=
        .var (.head (V := [item, Kind.witness]) item)
      let b0 : Expr [item, item, Kind.witness] item :=
        .var (.tail item (.head (V := [Kind.witness]) item))
      let w0 : Expr [item, item, Kind.witness] Kind.witness :=
        .var (.tail item (.tail item (.head (V := []) Kind.witness)))
      rw [swapConstructorTerm]
      change JointDerives permutationFamily .free _
        (Form.instantiateUnder [item, item, Kind.witness]
          (swap a0 b0 w0) ((symmetryMotive (V := []) Kind.witness)))
      let Hfields : List (Form sig [item, item, Kind.witness]) :=
        Form.constructorHypothesis grammar (symmetryMotive (V := [])) Node.swap 2 ::
          Form.constructorHypothesis grammar (symmetryMotive (V := [])) Node.swap 1 ::
            Form.constructorHypothesis grammar (symmetryMotive (V := [])) Node.swap 0 ::
              Form.renameList (Ren.weaken item)
                (Form.renameList (Ren.weaken item)
                  (Form.renameList (Ren.weaken Kind.witness) []))
      have ih0 : JointDerives permutationFamily .free Hfields
          (Form.instantiateUnder [item, item, Kind.witness] w0
            ((symmetryMotive (V := []) Kind.witness))) :=
        JointDerives.hyp (family := permutationFamily) (mode := .free)
          (List.Mem.head _)
      have ih1 := JointDerives.rename (family := permutationFamily)
        (mode := .free) (Ren.weaken ctx) ih0
      rw [rename_symmetryInstantiated
        (pre := [item, item, Kind.witness]) (sort := ctx) (w := w0)] at ih1
      have ih2 := JointDerives.rename (family := permutationFamily)
        (mode := .free) (Ren.weaken ctx) ih1
      let w1 : Expr [ctx, item, item, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx) w0
      rw [rename_symmetryInstantiated
        (pre := [ctx, item, item, Kind.witness]) (sort := ctx)
        (w := w1)] at ih2
      rw [symmetryInstantiated (pre := [item, item, Kind.witness])
        (w := swap a0 b0 w0)]
      apply JointDerives.allIntro
      apply JointDerives.allIntro
      apply JointDerives.impIntro
      let a2 : Expr [ctx, ctx, item, item, Kind.witness] item :=
        Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) a0)
      let b2 : Expr [ctx, ctx, item, item, Kind.witness] item :=
        Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) b0)
      let w2 : Expr [ctx, ctx, item, item, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) w0)
      let xs : Expr [ctx, ctx, item, item, Kind.witness] ctx :=
        .var (.tail ctx (.head (V := [item, item, Kind.witness]) ctx))
      let ys : Expr [ctx, ctx, item, item, Kind.witness] ctx :=
        .var (.head (V := [ctx, item, item, Kind.witness]) ctx)
      let wSwap : Expr [ctx, ctx, item, item, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) (swap a0 b0 w0))
      let H2 : List (Form sig [ctx, ctx, item, item, Kind.witness]) :=
        valid wSwap xs ys ::
          Form.renameList (Ren.weaken ctx)
            (Form.renameList (Ren.weaken ctx) Hfields)
      have validity : JointDerives permutationFamily .free H2 (valid wSwap xs ys) :=
        JointDerives.hyp (family := permutationFamily) (mode := .free)
          (List.Mem.head _)
      have sourceEq : JointDerives permutationFamily .free H2
          (.eq (call .source wSwap) xs) := JointDerives.conjElimLeft validity
      have targetEq : JointDerives permutationFamily .free H2
          (.eq (call .target wSwap) ys) :=
        JointDerives.conjElimLeft (JointDerives.conjElimRight validity)
      have joinsEq : JointDerives permutationFamily .free H2
          (.eq (call .actual wSwap) (call .expected wSwap)) :=
        JointDerives.conjElimRight (JointDerives.conjElimRight validity)
      have wSwapEq : wSwap = swap a2 b2 w2 := by
        dsimp only [wSwap, a2, b2, w2]
        rw [renameSwap, renameSwap]
      rw [wSwapEq] at sourceEq targetEq joinsEq
      have sourceEq' := swap_source_equation (mode := .free) (H := H2) a2 b2 w2
      have targetEq' := swap_target_equation (mode := .free) (H := H2) a2 b2 w2
      have actualEq' := swap_actual_equation (mode := .free) (H := H2) a2 b2 w2
      have expectedEq' := swap_expected_equation (mode := .free) (H := H2) a2 b2 w2
      have xsEq : JointDerives permutationFamily .free H2
          (.eq xs (cons a2 (cons b2 (call .source w2)))) :=
        JointDerives.eqTrans (JointDerives.eqSymm sourceEq) sourceEq'
      have ysEq : JointDerives permutationFamily .free H2
          (.eq ys (cons b2 (cons a2 (call .target w2)))) :=
        JointDerives.eqTrans (JointDerives.eqSymm targetEq) targetEq'
      have joinsW : JointDerives permutationFamily .free H2
          (.eq (call .actual w2) (call .expected w2)) :=
        JointDerives.eqTrans
          (JointDerives.eqTrans (JointDerives.eqSymm actualEq') joinsEq)
          expectedEq'
      have validW : JointDerives permutationFamily .free H2
          (valid w2 (call .source w2) (call .target w2)) :=
        JointDerives.conjIntro (JointDerives.eqRefl _)
          (JointDerives.conjIntro (JointDerives.eqRefl _) joinsW)
      have ih2W := JointDerives.weaken (extra := valid wSwap xs ys) ih2
      have tailPerm : JointDerives permutationFamily .free H2
          (perm (call .target w2) (call .source w2)) :=
        symmetryApply (pre := [ctx, ctx, item, item, Kind.witness]) w2 ih2W
          (call .source w2) (call .target w2) validW
      have swapPerm := jointSwapApply (H := H2) b2 a2
        (call .target w2) (call .source w2) tailPerm
      have placed := perm_replace_left (JointDerives.eqSymm ysEq) swapPerm
      exact perm_replace_right (JointDerives.eqSymm xsEq) placed

  | trans =>
      rw [Form.inductionCase_eq]
      simp [fields]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      let m0 : Expr [ctx, Kind.witness, Kind.witness] ctx :=
        .var (.head (V := [Kind.witness, Kind.witness]) ctx)
      let l0 : Expr [ctx, Kind.witness, Kind.witness] Kind.witness :=
        .var (.tail ctx (.head (V := [Kind.witness]) Kind.witness))
      let r0 : Expr [ctx, Kind.witness, Kind.witness] Kind.witness :=
        .var (.tail ctx (.tail Kind.witness (.head (V := []) Kind.witness)))
      rw [transConstructorTerm]
      change JointDerives permutationFamily .free _
        (Form.instantiateUnder [ctx, Kind.witness, Kind.witness]
          (PermutationTheory.trans m0 l0 r0)
          ((symmetryMotive (V := []) Kind.witness)))
      let Hfields : List (Form sig [ctx, Kind.witness, Kind.witness]) :=
        Form.constructorHypothesis grammar (symmetryMotive (V := [])) Node.trans 2 ::
          Form.constructorHypothesis grammar (symmetryMotive (V := [])) Node.trans 1 ::
            Form.constructorHypothesis grammar (symmetryMotive (V := [])) Node.trans 0 ::
              Form.renameList (Ren.weaken ctx)
                (Form.renameList (Ren.weaken Kind.witness)
                  (Form.renameList (Ren.weaken Kind.witness) []))
      have ihRight0 : JointDerives permutationFamily .free Hfields
          (Form.instantiateUnder [ctx, Kind.witness, Kind.witness] r0
            ((symmetryMotive (V := []) Kind.witness))) :=
        JointDerives.hyp (family := permutationFamily) (mode := .free)
          (List.Mem.head _)
      have ihLeft0 : JointDerives permutationFamily .free Hfields
          (Form.instantiateUnder [ctx, Kind.witness, Kind.witness] l0
            ((symmetryMotive (V := []) Kind.witness))) :=
        JointDerives.hyp (family := permutationFamily) (mode := .free)
          (List.Mem.tail _ (List.Mem.head _))
      let l1 : Expr [ctx, ctx, Kind.witness, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx) l0
      let r1 : Expr [ctx, ctx, Kind.witness, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx) r0
      have ihLeft1 := JointDerives.rename (family := permutationFamily)
        (mode := .free) (Ren.weaken ctx) ihLeft0
      rw [rename_symmetryInstantiated
        (pre := [ctx, Kind.witness, Kind.witness]) (sort := ctx)
        (w := l0)] at ihLeft1
      have ihRight1 := JointDerives.rename (family := permutationFamily)
        (mode := .free) (Ren.weaken ctx) ihRight0
      rw [rename_symmetryInstantiated
        (pre := [ctx, Kind.witness, Kind.witness]) (sort := ctx)
        (w := r0)] at ihRight1
      have ihLeft2 := JointDerives.rename (family := permutationFamily)
        (mode := .free) (Ren.weaken ctx) ihLeft1
      rw [rename_symmetryInstantiated
        (pre := [ctx, ctx, Kind.witness, Kind.witness]) (sort := ctx)
        (w := l1)] at ihLeft2
      have ihRight2 := JointDerives.rename (family := permutationFamily)
        (mode := .free) (Ren.weaken ctx) ihRight1
      rw [rename_symmetryInstantiated
        (pre := [ctx, ctx, Kind.witness, Kind.witness]) (sort := ctx)
        (w := r1)] at ihRight2
      rw [symmetryInstantiated (pre := [ctx, Kind.witness, Kind.witness])
        (w := PermutationTheory.trans m0 l0 r0)]
      apply JointDerives.allIntro
      apply JointDerives.allIntro
      apply JointDerives.impIntro
      let m2 : Expr [ctx, ctx, ctx, Kind.witness, Kind.witness] ctx :=
        Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) m0)
      let l2 : Expr [ctx, ctx, ctx, Kind.witness, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) l0)
      let r2 : Expr [ctx, ctx, ctx, Kind.witness, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx) (Term.rename (Ren.weaken ctx) r0)
      let xs : Expr [ctx, ctx, ctx, Kind.witness, Kind.witness] ctx :=
        .var (.tail ctx (.head (V := [ctx, Kind.witness, Kind.witness]) ctx))
      let ys : Expr [ctx, ctx, ctx, Kind.witness, Kind.witness] ctx :=
        .var (.head (V := [ctx, ctx, Kind.witness, Kind.witness]) ctx)
      let wTrans : Expr [ctx, ctx, ctx, Kind.witness, Kind.witness] Kind.witness :=
        Term.rename (Ren.weaken ctx)
          (Term.rename (Ren.weaken ctx) (PermutationTheory.trans m0 l0 r0))
      let H2 : List (Form sig [ctx, ctx, ctx, Kind.witness, Kind.witness]) :=
        valid wTrans xs ys ::
          Form.renameList (Ren.weaken ctx)
            (Form.renameList (Ren.weaken ctx) Hfields)
      have validity : JointDerives permutationFamily .free H2 (valid wTrans xs ys) :=
        JointDerives.hyp (family := permutationFamily) (mode := .free)
          (List.Mem.head _)
      have wTransEq : wTrans = PermutationTheory.trans m2 l2 r2 := by
        dsimp only [wTrans, m2, l2, r2]
        rw [renameTrans, renameTrans]
      rw [wTransEq] at validity
      have decomposed := trans_valid_decompose (mode := .free) (H := H2) validity
      have leftValid : JointDerives permutationFamily .free H2
          (valid l2 xs m2) := JointDerives.conjElimLeft decomposed
      have rightValid : JointDerives permutationFamily .free H2
          (valid r2 m2 ys) := JointDerives.conjElimRight decomposed
      have ihLeft2W := JointDerives.weaken (extra := valid wTrans xs ys) ihLeft2
      have ihRight2W := JointDerives.weaken (extra := valid wTrans xs ys) ihRight2
      have leftSym : JointDerives permutationFamily .free H2 (perm m2 xs) :=
        symmetryApply (pre := [ctx, ctx, ctx, Kind.witness, Kind.witness])
          l2 ihLeft2W xs m2 leftValid
      have rightSym : JointDerives permutationFamily .free H2 (perm ys m2) :=
        symmetryApply (pre := [ctx, ctx, ctx, Kind.witness, Kind.witness])
          r2 ihRight2W m2 ys rightValid
      exact jointTransApply (H := H2) rightSym leftSym
  | selectHere | selectThere | partEmpty | partLeft | partRight =>
      exact identityCase _



private theorem jointWeakenAll {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} {formula : Form sig V}
    (proof : JointDerives permutationFamily mode [] formula) :
    JointDerives permutationFamily mode H formula := by
  induction H with
  | nil => exact proof
  | cons formula rest induction =>
      exact JointDerives.weaken (extra := formula) induction

theorem jointSymmetricFree {V : List Kind}
    {H : List (Form sig V)} {xs ys : Expr V ctx}
    (proof : JointDerives permutationFamily .free H (perm xs ys)) :
    JointDerives permutationFamily .free H (perm ys xs) := by
  let base : JointDerives permutationFamily .free H
      (.all Kind.witness (symmetryMotive (V := V) Kind.witness)) := by
    have lifted := JointDerives.rename (family := permutationFamily)
      (mode := .free) (V := []) (W := V)
      (fun sort entry => False.elim (Var.empty sort entry)) jointValidSymmetry
    change JointDerives permutationFamily .free
      (Form.renameList (fun sort entry => False.elim (Var.empty sort entry)) [])
      (Form.rename (fun sort entry => False.elim (Var.empty sort entry))
        (.all Kind.witness (symmetryMotive (V := []) Kind.witness))) at lifted
    rw [Form.rename] at lifted
    rw [rename_symmetryMotive
      (V := []) (W := V)
      (rho := fun sort entry => False.elim (Var.empty sort entry))] at lifted
    have closed : JointDerives permutationFamily .free []
        (.all Kind.witness (symmetryMotive (V := V) Kind.witness)) :=
      (by simpa only [Form.renameList] using lifted)
    exact jointWeakenAll closed
  let body : Form sig (Kind.witness :: V) :=
    valid (.var (.head (V := V) Kind.witness))
      (Term.rename (Ren.weaken Kind.witness) xs)
      (Term.rename (Ren.weaken Kind.witness) ys)
  unfold perm at proof
  refine JointDerives.exElim (sort := Kind.witness) (body := body)
    (perm ys xs) proof ?_
  rw [rename_perm]
  let w : Expr (Kind.witness :: V) Kind.witness :=
    .var (.head (V := V) Kind.witness)
  let xsW : Expr (Kind.witness :: V) ctx :=
    Term.rename (Ren.weaken Kind.witness) xs
  let ysW : Expr (Kind.witness :: V) ctx :=
    Term.rename (Ren.weaken Kind.witness) ys
  have validProof : JointDerives permutationFamily .free
      (body :: Form.renameList (Ren.weaken Kind.witness) H)
      (valid w xsW ysW) :=
    JointDerives.hyp (family := permutationFamily) (mode := .free)
      (List.Mem.head _)
  have liftedSym := JointDerives.rename (family := permutationFamily)
    (mode := .free) (V := V) (W := Kind.witness :: V)
    (Ren.weaken Kind.witness) base
  change JointDerives permutationFamily .free
    (Form.renameList (Ren.weaken Kind.witness) H)
    (Form.rename (Ren.weaken Kind.witness)
      (.all Kind.witness (symmetryMotive (V := V) Kind.witness))) at liftedSym
  rw [Form.rename] at liftedSym
  rw [rename_symmetryMotive
    (V := V) (W := Kind.witness :: V) (rho := Ren.weaken Kind.witness)] at liftedSym
  have branchSym := JointDerives.weaken (extra := body) liftedSym
  have allW := JointDerives.allElim (sort := Kind.witness)
    (body := symmetryMotive (V := Kind.witness :: V) Kind.witness)
    w branchSym
  exact symmetryApplyAny w allW xsW ysW validProof

theorem jointSymmetric (xs ys : Expr [] ctx) :
    JointDerives permutationFamily .free []
      (.imp (perm xs ys) (perm ys xs)) := by
  apply JointDerives.impIntro
  exact jointSymmetricFree (xs := xs) (ys := ys)
    (JointDerives.hyp (List.Mem.head _))

def symmetricPermLaw : Form sig [] :=
  let xs := field [ctx, ctx] 0
  let ys := field [ctx, ctx] 1
  .all ctx (.all ctx (.imp (perm xs ys) (perm ys xs)))

theorem jointSymmetricPerm :
    JointDerives permutationFamily .free [] symmetricPermLaw := by
  unfold symmetricPermLaw
  apply JointDerives.allIntro
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  exact jointSymmetricFree (JointDerives.hyp (List.Mem.head _))

@[simp] private theorem finRange_zero : List.finRange 0 = [] := rfl

@[simp] private theorem finRange_one : List.finRange 1 = [0] := rfl

@[simp] private theorem finRange_two : List.finRange 2 = [0, 1] := rfl

@[simp] private theorem finRange_three : List.finRange 3 = [0, 1, 2] := rfl

@[simp] private theorem finRange_four : List.finRange 4 = [0, 1, 2, 3] := rfl

private def contextReflexiveMotive :
    forall sort : Kind, Form sig (sort :: [])
  | .data .mode =>
      .eq (.var (.head (V := []) (Kind.data DataSort.mode)))
        (.var (.head (V := []) (Kind.data DataSort.mode)))
  | .data .label =>
      .eq (.var (.head (V := []) (Kind.data DataSort.label)))
        (.var (.head (V := []) (Kind.data DataSort.label)))
  | .data .formula =>
      .eq (.var (.head (V := []) (Kind.data DataSort.formula)))
        (.var (.head (V := []) (Kind.data DataSort.formula)))
  | .data .context =>
      perm (.var (.head (V := []) (Kind.data DataSort.context)))
        (.var (.head (V := []) (Kind.data DataSort.context)))
  | .witness =>
      .eq (.var (.head (V := []) Kind.witness))
        (.var (.head (V := []) Kind.witness))
  | .selection =>
      .eq (.var (.head (V := []) Kind.selection))
        (.var (.head (V := []) Kind.selection))
  | .partition =>
      .eq (.var (.head (V := []) Kind.partition))
        (.var (.head (V := []) Kind.partition))
  | .joins =>
      .eq (.var (.head (V := []) Kind.joins))
        (.var (.head (V := []) Kind.joins))

private theorem contextNilTerm_eq :
    Form.constructorTerm (V := []) grammar (Node.original .contextNil) = nil := by
  dsimp only [Form.constructorTerm, nil]
  congr 1
  funext index
  simp only [fields, List.map] at index
  exact Fin.elim0 index

private theorem open_perm_nil :
    Form.openBinder nil
      (perm (.var (.head (V := []) (Kind.data DataSort.context)))
        (.var (.head (V := []) (Kind.data DataSort.context)))) =
    perm nil nil := by
  unfold Form.openBinder perm valid
  simp only [Form.subst, subst_call, nil, Term.subst, Term.rename, Sub.lift,
    Sub.head, Ren.weaken, Var.weaken, Pass.result]

private theorem contextNilInstantiated :
    Form.instantiateUnder []
      (Form.constructorTerm (V := []) grammar (Node.original .contextNil))
      (contextReflexiveMotive
        (grammar.resultSort (Node.original .contextNil))) =
    perm nil nil := by
  have same : Ren.lift (Kind.data DataSort.context)
      (fun current entry => Var.under [] entry) =
      Ren.identity [Kind.data DataSort.context] := by
    funext sort entry
    cases entry with
    | head _ => rfl
    | tail _ older => cases older
  unfold Form.instantiateUnder
  change Form.openBinder
    (Form.constructorTerm (V := []) grammar (Node.original .contextNil))
    (Form.rename (Ren.lift (Kind.data DataSort.context)
      (fun current entry => Var.under [] entry))
      (perm (.var (.head (V := []) (Kind.data DataSort.context)))
        (.var (.head (V := []) (Kind.data DataSort.context))))) = perm nil nil
  rw [same, Form.rename_identity, contextNilTerm_eq]
  exact open_perm_nil

private theorem contextNilCase :
    JointDerives permutationFamily .free []
      (Form.inductionCase grammar contextReflexiveMotive
        (Node.original .contextNil)) := by
  rw [Form.inductionCase_eq]
  simp [sig, fields, Form.quantifyFields, List.map]
  rw [contextNilInstantiated]
  exact jointEmptyPerm

private theorem open_perm_context {V : List Kind} (a : Expr V ctx) :
    Form.openBinder a
      (perm (.var (.head (V := V) (Kind.data DataSort.context)))
        (.var (.head (V := V) (Kind.data DataSort.context)))) =
    perm a a := by
  unfold Form.openBinder perm valid
  simp only [Form.subst, subst_call]
  rw [Term.subst_lift_weaken]
  simp only [Sub.lift, Sub.head, Term.subst]

private theorem contextConsTerm_eq :
    Form.constructorTerm (V := []) grammar (Node.original .contextCons) =
      cons
        (.var (.head (V := [ctx]) item))
        (.var (.tail item (.head (V := []) ctx))) := by
  dsimp only [Form.constructorTerm, cons]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem contextConsInstantiated :
    Form.instantiateUnder [item, ctx]
      (Form.constructorTerm (V := []) grammar (Node.original .contextCons))
      (perm (.var (.head (V := []) ctx)) (.var (.head (V := []) ctx))) =
    perm
      (cons (.var (.head (V := [ctx]) item))
        (.var (.tail item (.head (V := []) ctx))))
      (cons (.var (.head (V := [ctx]) item))
        (.var (.tail item (.head (V := []) ctx)))) := by
  unfold Form.instantiateUnder
  rw [rename_perm]
  change Form.openBinder
    (Form.constructorTerm (V := []) grammar (Node.original .contextCons))
    (perm (.var (.head (V := [item, ctx]) ctx))
      (.var (.head (V := [item, ctx]) ctx))) = _
  rw [open_perm_context, contextConsTerm_eq]

private theorem contextConsTailHypothesis :
    Form.constructorHypothesis grammar contextReflexiveMotive
      (Node.original .contextCons)
      (Fin.mk 1 (by simp [fields]) : Fin (sig.functionArguments
        (grammar.function (Node.original .contextCons))).length) =
    perm (.var (.tail item (.head (V := []) ctx)))
      (.var (.tail item (.head (V := []) ctx))) := by
  unfold Form.constructorHypothesis Form.instantiateUnder
  change Form.openBinder
    (.var (.tail item (.head (V := []) ctx)))
    (Form.rename
      (Ren.lift ctx (fun unknown entry => Var.under [item, ctx] entry))
      (perm (.var (.head (V := []) ctx)) (.var (.head (V := []) ctx)))) =
    perm (.var (.tail item (.head (V := []) ctx)))
      (.var (.tail item (.head (V := []) ctx)))
  rw [rename_perm]
  change Form.openBinder
    (.var (.tail item (.head (V := []) ctx)))
    (perm (.var (.head (V := [item, ctx]) ctx))
      (.var (.head (V := [item, ctx]) ctx))) = _
  exact open_perm_context _

private theorem contextConsCase :
    JointDerives permutationFamily .free []
      (Form.inductionCase grammar contextReflexiveMotive
        (Node.original .contextCons)) := by
  rw [Form.inductionCase_eq]
  simp [sig, fields, Form.quantifyFields, List.map]
  apply JointDerives.allIntro
  apply JointDerives.allIntro
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  change JointDerives permutationFamily .free _
    (Form.instantiateUnder [item, ctx]
      (Form.constructorTerm (V := []) grammar (Node.original .contextCons))
      (perm (.var (.head (V := []) ctx)) (.var (.head (V := []) ctx))))
  rw [contextConsInstantiated]
  let a : Expr [item, ctx] item := .var (.head (V := [ctx]) item)
  let xs : Expr [item, ctx] ctx :=
    .var (.tail item (.head (V := []) ctx))
  let index : Fin (sig.functionArguments
      (grammar.function (Node.original .contextCons))).length :=
    Fin.mk 1 (by simp [fields])
  let H : List (Form sig [item, ctx]) :=
    Form.constructorHypothesis grammar contextReflexiveMotive
      (Node.original .contextCons) index ::
    Form.constructorHypothesis grammar contextReflexiveMotive
      (Node.original .contextCons) (Fin.mk 0 (by simp [fields])) ::
    Form.renameList (Ren.weaken item) (Form.renameList (Ren.weaken ctx) [])
  have ih0 : JointDerives permutationFamily .free H
      (Form.constructorHypothesis grammar contextReflexiveMotive
        (Node.original .contextCons) index) :=
    JointDerives.hyp (family := permutationFamily) (mode := .free)
      (List.Mem.head _)
  have ih : JointDerives permutationFamily .free H (perm xs xs) :=
    Eq.mp (congrArg (fun formula : Form sig [item, ctx] =>
      JointDerives permutationFamily .free H formula)
      (show Form.constructorHypothesis grammar contextReflexiveMotive
        (Node.original .contextCons) index = perm xs xs from
        contextConsTailHypothesis)) ih0
  exact jointKeepApply a xs xs (by simpa [H, index] using ih)

/-- Generated-tree induction using equations from several pass definitions.
The context sort uses the common-head law; every other sort has an equality
motive, so its constructor cases are immediate. -/
theorem jointContextReflexive :
    JointDerives permutationFamily .free []
      (.all (Kind.data DataSort.context)
        (perm (.var (.head (V := []) (Kind.data DataSort.context)))
          (.var (.head (V := []) (Kind.data DataSort.context))))) := by
  apply JointDerives.induct (family := permutationFamily) (mode := .free) (H := [])
    contextReflexiveMotive
  intro constructor
  cases constructor with
  | original symbol =>
      cases symbol with
      | contextNil => exact contextNilCase
      | contextCons => exact contextConsCase
      | _ =>
          rw [Form.inductionCase_eq]
          simp [sig, fields, Form.quantifyFields, List.map]
          repeat' apply JointDerives.allIntro
          repeat' apply JointDerives.impIntro
          exact JointDerives.eqRefl _
  | _ =>
      rw [Form.inductionCase_eq]
      simp [sig, fields, Form.quantifyFields, List.map]
      repeat' apply JointDerives.allIntro
      repeat' apply JointDerives.impIntro
      exact JointDerives.eqRefl _

theorem jointReflexive (xs : Expr [] ctx) :
    JointDerives permutationFamily .free [] (perm xs xs) := by
  rw [<- open_perm_context xs]
  exact JointDerives.allElim
    (body := contextReflexiveMotive (Kind.data DataSort.context)) xs
    jointContextReflexive

theorem clauseDerives {mode : RMode} (c : Clause) :
    JointDerives permutationFamily mode [] c.statement := by
  have proof := passClauseJoint (mode := mode) (V := []) (H := [])
    c.pass c.node
  have proof' : JointDerives permutationFamily mode []
      ((declaration c.pass).equationFormulaAt [] c.node) :=
    proof
  have same : (declaration c.pass).equationFormulaAt [] c.node = c.statement := by
    apply Eq.trans _ (Form.rename_identity c.statement)
    apply Form.rename_congr
    intro sort entry
    cases entry
  rw [same] at proof'
  exact proof'

/-- Embed an ordinary consumer of displayed permutation equations into the
joint judgment before those hypotheses are discharged. -/
theorem consumerDerives {mode : RMode} {cs : List Clause} {goal : Form sig []}
    (proof : Consumer mode cs goal) :
    JointDerives permutationFamily mode (cs.map Clause.statement) goal :=
  JointDerives.ofDerives proof

/-- Discharge every displayed permutation equation using implication
introduction and the checked equation theorem for its pass. -/
theorem dischargeClauses {mode : RMode} {cs : List Clause} {goal : Form sig []}
    (proof : Consumer mode cs goal) :
    JointDerives permutationFamily mode [] goal := by
  induction cs generalizing goal with
  | nil => exact JointDerives.ofDerives proof
  | cons clause rest induction =>
      have body : Consumer mode rest (.imp clause.statement goal) :=
        Derives.impIntro proof
      exact JointDerives.impElim (induction body) (clauseDerives clause)

theorem jointKeepPerm : JointDerives permutationFamily .free [] keepPermLaw :=
  dischargeClauses keep_perm_law

theorem jointSwapPerm : JointDerives permutationFamily .free [] swapPermLaw :=
  dischargeClauses swap_perm_law

theorem jointTransPerm : JointDerives permutationFamily .free [] transPermLaw :=
  dischargeClauses trans_perm_law

end Logic.Reasoning.Specification.Propositional.PermutationTheory
