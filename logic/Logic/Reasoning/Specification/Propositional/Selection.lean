import Logic.Reasoning.Specification.Propositional.PermutationWitness

/-! One-occurrence selection and ordered two-way partitions.

These definitions preserve every repeated occurrence. `Select` removes one
position and retains the order of the rest. `Part` routes every input
element to exactly one output while retaining the order within each output.
-/

namespace Logic.Reasoning.Specification.Propositional

inductive Select {Item : Type} (item : Item) :
    List Item -> List Item -> Prop where
  | here (tail : List Item) : Select item (item :: tail) tail
  | there {tail residual : List Item} (head : Item) :
      Select item tail residual ->
      Select item (head :: tail) (head :: residual)

namespace Select

theorem length {Item : Type} {item : Item} {source residual : List Item}
    (selection : Select item source residual) :
    source.length = residual.length + 1 := by
  induction selection with
  | here tail => rfl
  | there head selection induction =>
      simp only [List.length]
      omega

theorem perm {Item : Type} {item : Item} {source residual : List Item}
    (selection : Select item source residual) :
    List.Perm source (item :: residual) := by
  induction selection with
  | here tail => exact List.Perm.refl _
  | there head selection induction =>
      exact (List.Perm.cons head induction).trans
        (List.Perm.swap item head _)

theorem member {Item : Type} {item : Item} {source residual : List Item}
    (selection : Select item source residual) : List.Mem item source := by
  induction selection with
  | here tail => exact List.Mem.head tail
  | there head selection induction =>
      exact List.Mem.tail head induction

end Select

theorem select_of_member {Item : Type} {item : Item} {source : List Item}
    (member : List.Mem item source) :
    exists residual : List Item, Select item source residual := by
  induction member with
  | head tail => exact Exists.intro tail (Select.here tail)
  | tail head member induction =>
      cases induction with
      | intro residual selection =>
          exact Exists.intro (head :: residual) (Select.there head selection)

theorem select_iff_member {Item : Type} {item : Item} {source : List Item} :
    (exists residual : List Item, Select item source residual) <->
      List.Mem item source := by
  constructor
  case mp =>
      intro found
      cases found with
      | intro residual selection => exact selection.member
  case mpr => exact select_of_member

/-- Pull a selected occurrence backward through any permutation while
retaining a permutation between the two residual contexts. -/
theorem perm_pullback_selection {Item : Type}
    {source target residual : List Item} {item : Item}
    (permutation : List.Perm source target)
    (selection : Select item target residual) :
    exists sourceResidual : List Item,
      Select item source sourceResidual /\
        List.Perm sourceResidual residual := by
  have sourceMember : List.Mem item source :=
    permutation.mem_iff.mpr selection.member
  cases select_of_member sourceMember with
  | intro sourceResidual sourceSelection =>
      have forward : List.Perm source (item :: residual) :=
        permutation.trans selection.perm
      have cancellation : List.Perm (item :: sourceResidual)
          (item :: residual) :=
        sourceSelection.perm.symm.trans forward
      exact Exists.intro sourceResidual
        (And.intro sourceSelection (List.Perm.cons_inv cancellation))

/-- Ordered routing of every input position to exactly one of two outputs.
Relative order is retained independently in each output. -/
inductive Part {Item : Type} :
    List Item -> List Item -> List Item -> Prop where
  | empty : Part [] [] []
  | left {source left right : List Item} (head : Item) :
      Part source left right -> Part (head :: source) (head :: left) right
  | right {source left right : List Item} (head : Item) :
      Part source left right -> Part (head :: source) left (head :: right)

namespace Part

theorem cons_append_perm {Item : Type} (head : Item)
    (left right : List Item) :
    List.Perm (head :: (left ++ right)) (left ++ (head :: right)) := by
  induction left with
  | nil => exact List.Perm.refl _
  | cons current rest induction =>
      exact (List.Perm.swap current head (rest ++ right)).trans
        (List.Perm.cons current induction)

theorem perm {Item : Type} {source left right : List Item}
    (partition : Part source left right) :
    List.Perm source (left ++ right) := by
  induction partition with
  | empty => exact List.Perm.refl _
  | left head partition induction =>
      exact List.Perm.cons head induction
  | right head partition induction =>
      exact (List.Perm.cons head induction).trans
        (cons_append_perm head _ _)

end Part

theorem select_append {Item : Type} {item : Item}
    {front suffix residual : List Item}
    (selection : Select item (front ++ suffix) residual) :
    (exists frontResidual : List Item,
      Select item front frontResidual /\
        residual = frontResidual ++ suffix) \/
      (exists suffixResidual : List Item,
        Select item suffix suffixResidual /\
          residual = front ++ suffixResidual) := by
  induction front generalizing residual with
  | nil =>
      exact Or.inr (Exists.intro residual
        (And.intro selection rfl))
  | cons head rest induction =>
      cases selection with
      | here tail =>
          exact Or.inl (Exists.intro rest
            (And.intro (Select.here rest) rfl))
      | there headTail inner =>
          cases induction inner with
          | inl found =>
              cases found with
              | intro frontResidual found =>
                  cases found with
                  | intro frontSelection equality =>
                      exact Or.inl (Exists.intro (head :: frontResidual)
                        (And.intro (Select.there head frontSelection)
                          (by simp only [List.cons_append, equality])))
          | inr found =>
              cases found with
              | intro suffixResidual found =>
                  cases found with
                  | intro suffixSelection equality =>
                      exact Or.inr (Exists.intro suffixResidual
                        (And.intro suffixSelection
                          (by simp only [List.cons_append, equality])))

/-- Every ordered partition produces a permutation into the concatenation
of its two outputs. -/
theorem perm_to_part {Item : Type}
    {source left right : List Item}
    (permutation : List.Perm source (left ++ right)) :
    exists first second : List Item,
      Part source first second /\
        List.Perm left first /\ List.Perm right second := by
  induction source generalizing left right with
  | nil =>
      have emptyTarget : left ++ right = [] := permutation.nil_eq.symm
      have emptyParts := List.append_eq_nil_iff.mp emptyTarget
      cases emptyParts with
      | intro leftEmpty rightEmpty =>
          cases leftEmpty
          cases rightEmpty
          exact Exists.intro [] (Exists.intro []
            (And.intro Part.empty
              (And.intro (List.Perm.refl _) (List.Perm.refl _))))
  | cons head tail inductionHypothesis =>
      have headSelection : Select head (head :: tail) tail :=
        Select.here tail
      cases perm_pullback_selection permutation.symm headSelection with
      | intro selectedResidual found =>
          cases found with
          | intro splitSelection residualPermutation =>
              cases select_append splitSelection with
              | inl leftFound =>
                  cases leftFound with
                  | intro leftResidual leftFound =>
                      cases leftFound with
                      | intro leftSelection equality =>
                          have remainingPermutation :
                              List.Perm tail (leftResidual ++ right) := by
                            rw [equality] at residualPermutation
                            exact residualPermutation.symm
                          cases inductionHypothesis remainingPermutation with
                          | intro first restFound =>
                              cases restFound with
                              | intro second restFound =>
                                  cases restFound with
                                  | intro partition leftPermutation =>
                                      cases leftPermutation with
                                      | intro leftPermutation rightPermutation =>
                                          have leftToHead :
                                              List.Perm left (head :: leftResidual) :=
                                            leftSelection.perm
                                          have keepHead :
                                              List.Perm (head :: leftResidual)
                                                (head :: first) :=
                                            List.Perm.cons head leftPermutation
                                          exact Exists.intro (head :: first)
                                            (Exists.intro second
                                              (And.intro
                                                (Part.left head partition)
                                                (And.intro
                                                  (leftToHead.trans keepHead)
                                                  rightPermutation)))
              | inr rightFound =>
                  cases rightFound with
                  | intro rightResidual rightFound =>
                      cases rightFound with
                      | intro rightSelection equality =>
                          have remainingPermutation :
                              List.Perm tail (left ++ rightResidual) := by
                            rw [equality] at residualPermutation
                            exact residualPermutation.symm
                          cases inductionHypothesis remainingPermutation with
                          | intro first restFound =>
                              cases restFound with
                              | intro second restFound =>
                                  cases restFound with
                                  | intro partition leftPermutation =>
                                      cases leftPermutation with
                                      | intro leftPermutation rightPermutation =>
                                          have rightToHead :
                                              List.Perm right
                                                (head :: rightResidual) :=
                                            rightSelection.perm
                                          have keepHead :
                                              List.Perm (head :: rightResidual)
                                                (head :: second) :=
                                            List.Perm.cons head rightPermutation
                                          exact Exists.intro first
                                            (Exists.intro (head :: second)
                                              (And.intro
                                                (Part.right head partition)
                                                (And.intro leftPermutation
                                                  (rightToHead.trans keepHead))))

def selectionP : FormulaCode := FormulaCode.atom 3

def selectionQ : FormulaCode := FormulaCode.atom 4

theorem select_first_repeated_occurrence :
    Select selectionP [selectionP, selectionQ, selectionP]
      [selectionQ, selectionP] :=
  Select.here [selectionQ, selectionP]

theorem select_last_repeated_occurrence :
    Select selectionP [selectionP, selectionQ, selectionP]
      [selectionP, selectionQ] :=
  Select.there selectionP (Select.there selectionQ (Select.here []))

theorem ordered_partition_example :
    Part [permP, permQ, permR] [permP, permR] [permQ] :=
  Part.left permP (Part.right permQ (Part.left permR Part.empty))

theorem ordered_partition_gives_permutation :
    List.Perm [permP, permQ, permR]
      ([permP, permR] ++ [permQ]) :=
  ordered_partition_example.perm

theorem ordered_partition_with_empty_output :
    Part [permP, permP] [] [permP, permP] :=
  Part.right permP (Part.right permP Part.empty)

theorem ordered_partition_can_retain_every_position :
    Part [permP, permP] [permP, permP] [] :=
  Part.left permP (Part.left permP Part.empty)

/-- Unordered split evidence exists for `[r,p]` and `[q]`, while no ordered
partition routes the source `[p,q,r]` to those outputs. -/
theorem split_does_not_imply_ordered_partition :
    List.Perm [permP, permQ, permR]
        ([permR, permP] ++ [permQ]) /\
      Not (Part [permP, permQ, permR] [permR, permP] [permQ]) := by
  constructor
  case left => decide
  case right =>
      intro partition
      cases partition

end Logic.Reasoning.Specification.Propositional
