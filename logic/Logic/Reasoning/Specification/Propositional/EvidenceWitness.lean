import Logic.Reasoning.Specification.Propositional.Selection

/-! Separate finite evidence for exact occurrence selection and ordered
two-way partitioning. These sorts are disjoint from permutation evidence.
The projection functions are total on generated data, but their meaningful
equations are stated only for constructors of the corresponding sort. -/

namespace Logic.Reasoning.Specification.Propositional

/-- A selected occurrence together with the order of every untouched
position before and after it. -/
inductive SelectionWitness (Item : Type) where
  | here (selected : Item) (residual : List Item)
  | there (head : Item) (rest : SelectionWitness Item)

namespace SelectionWitness

variable {Item : Type}

/-- The context before removal of the selected occurrence. -/
def source : SelectionWitness Item -> List Item
  | .here selected residual => selected :: residual
  | .there head rest => head :: rest.source

/-- The selected entry. -/
def selected : SelectionWitness Item -> Item
  | .here value _ => value
  | .there _ rest => rest.selected

/-- The ordered context left after removal. -/
def residual : SelectionWitness Item -> List Item
  | .here _ residual => residual
  | .there head rest => head :: rest.residual

/-- The displayed projection equations give an exact Lean selection. -/
theorem projections_select (w : SelectionWitness Item) :
    Select w.selected w.source w.residual := by
  induction w with
  | here selected residual => exact Select.here residual
  | there head rest induction => exact Select.there head induction

variable [DecidableEq Item]

/-- Executable comparison with one displayed selected occurrence. -/
def check (w : SelectionWitness Item) (item : Item)
    (source residual : List Item) : Bool :=
  decide (w.selected = item) && decide (w.source = source) &&
    decide (w.residual = residual)

theorem check_iff (w : SelectionWitness Item) (item : Item)
    (source residual : List Item) :
    w.check item source residual = true <->
      w.selected = item /\ w.source = source /\
        w.residual = residual := by
  simp [check, and_assoc]

theorem check_sound (w : SelectionWitness Item) (item : Item)
    (source residual : List Item) (valid : w.check item source residual = true) :
    Select item source residual := by
  rw [check_iff] at valid
  have selectedEq : w.selected = item := valid.1
  have sourceEq : w.source = source := valid.2.1
  have residualEq : w.residual = residual := valid.2.2
  cases selectedEq
  cases sourceEq
  cases residualEq
  exact w.projections_select

theorem exists_check_of_select {item : Item} {source residual : List Item}
    (selection : Select item source residual) :
    exists w : SelectionWitness Item, w.check item source residual = true := by
  induction selection with
  | here tail =>
      refine Exists.intro (SelectionWitness.here item tail) ?_
      simp [check, selected, SelectionWitness.source, SelectionWitness.residual]
  | there head inner induction =>
      cases induction with
      | intro w valid =>
          refine Exists.intro (SelectionWitness.there head w) ?_
          simp only [check, Bool.and_eq_true, decide_eq_true_eq] at valid
          rw [check_iff]
          simp [selected, SelectionWitness.source,
            SelectionWitness.residual, valid]

theorem exists_check_iff {item : Item} {source residual : List Item} :
    Select item source residual <->
      exists w : SelectionWitness Item, w.check item source residual = true := by
  constructor
  case mp => exact exists_check_of_select
  case mpr =>
      intro found
      cases found with
      | intro w valid =>
          exact w.check_sound item source residual valid

end SelectionWitness

/-- Finite routing of every source position to exactly one ordered output. -/
inductive PartitionWitness (Item : Type) where
  | empty
  | placeLeft (head : Item) (rest : PartitionWitness Item)
  | placeRight (head : Item) (rest : PartitionWitness Item)

namespace PartitionWitness

variable {Item : Type}

/-- The complete input context. -/
def source : PartitionWitness Item -> List Item
  | .empty => []
  | .placeLeft head rest => head :: rest.source
  | .placeRight head rest => head :: rest.source

/-- The ordered output that receives left-routed entries. -/
def left : PartitionWitness Item -> List Item
  | .empty => []
  | .placeLeft head rest => head :: rest.left
  | .placeRight _ rest => rest.left

/-- The ordered output that receives right-routed entries. -/
def right : PartitionWitness Item -> List Item
  | .empty => []
  | .placeLeft _ rest => rest.right
  | .placeRight head rest => head :: rest.right

theorem projections_part (w : PartitionWitness Item) :
    Part w.source w.left w.right := by
  induction w with
  | empty => exact Part.empty
  | placeLeft head rest induction => exact Part.left head induction
  | placeRight head rest induction => exact Part.right head induction

variable [DecidableEq Item]

/-- Executable comparison with a displayed three-way context snapshot. -/
def check (w : PartitionWitness Item) (source left right : List Item) : Bool :=
  decide (w.source = source) && decide (w.left = left) &&
    decide (w.right = right)

theorem check_iff (w : PartitionWitness Item) (source left right : List Item) :
    w.check source left right = true <->
      w.source = source /\ w.left = left /\ w.right = right := by
  simp [check, and_assoc]

theorem check_sound (w : PartitionWitness Item)
    (source left right : List Item) (valid : w.check source left right = true) :
    Part source left right := by
  rw [check_iff] at valid
  have sourceEq : w.source = source := valid.1
  have leftEq : w.left = left := valid.2.1
  have rightEq : w.right = right := valid.2.2
  cases sourceEq
  cases leftEq
  cases rightEq
  exact w.projections_part

theorem exists_check_of_part {source left right : List Item}
    (partition : Part source left right) :
    exists w : PartitionWitness Item, w.check source left right = true := by
  induction partition with
  | empty =>
      refine Exists.intro PartitionWitness.empty ?_
      rw [check_iff]
      exact And.intro rfl (And.intro rfl rfl)
  | left head inner induction =>
      cases induction with
      | intro w valid =>
          refine Exists.intro (PartitionWitness.placeLeft head w) ?_
          simp only [check, Bool.and_eq_true, decide_eq_true_eq] at valid
          rw [check_iff]
          simp [PartitionWitness.source, PartitionWitness.left,
            PartitionWitness.right, valid]
  | right head inner induction =>
      cases induction with
      | intro w valid =>
          refine Exists.intro (PartitionWitness.placeRight head w) ?_
          simp only [check, Bool.and_eq_true, decide_eq_true_eq] at valid
          rw [check_iff]
          simp [PartitionWitness.source, PartitionWitness.left,
            PartitionWitness.right, valid]

theorem exists_check_iff {source left right : List Item} :
    Part source left right <->
      exists w : PartitionWitness Item, w.check source left right = true := by
  constructor
  case mp => exact exists_check_of_part
  case mpr =>
      intro found
      cases found with
      | intro w valid =>
          exact w.check_sound source left right valid

end PartitionWitness

end Logic.Reasoning.Specification.Propositional
