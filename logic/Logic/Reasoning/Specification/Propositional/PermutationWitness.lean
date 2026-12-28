import Logic.Reasoning.Specification.Propositional.Data

/-! Executable finite permutation evidence over the internal context data.

The evidence is unindexed data. Its local checker compares the supplied
source and target contexts. A transitive node stores its intermediate
context explicitly and checks both children against it. This module is the
Lean comparison target for the R encoding; it adds no R inference rule.
-/

namespace Logic.Reasoning.Specification.Propositional

/-- Finite evidence for empty, common-head, adjacent-swap and transitive
permutation steps. Repeated entries are not coalesced. -/
inductive Witness (Item : Type) where
  | empty
  | keep (head : Item) (rest : Witness Item)
  | swap (first second : Item) (rest : Witness Item)
  | trans (middle : List Item) (first second : Witness Item)

namespace Witness

/-- Check that the evidence sends the displayed source to the displayed
target. A transitive node checks both children against its stored middle. -/
def check {Item : Type} [DecidableEq Item] :
    Witness Item -> List Item -> List Item -> Bool
  | .empty, [], [] => true
  | .keep head rest, current :: source, targetHead :: target =>
      decide (current = head) && decide (targetHead = head) &&
        check rest source target
  | .swap first second rest,
      currentFirst :: currentSecond :: source,
      targetSecond :: targetFirst :: target =>
      decide (currentFirst = first) &&
        decide (currentSecond = second) &&
        decide (targetSecond = second) &&
        decide (targetFirst = first) &&
        check rest source target
  | .trans middle first second, source, target =>
      check first source middle && check second middle target
  | _, _, _ => false

/-- Evidence that a displayed context is unchanged. It is data, so the
checker can leave a suffix untouched after an adjacent swap. -/
def identityWitness {Item : Type} : List Item -> Witness Item
  | [] => .empty
  | head :: rest => .keep head (identityWitness rest)

theorem identityWitness_check {Item : Type} [DecidableEq Item]
    (source : List Item) :
    (identityWitness source).check source source = true := by
  induction source with
  | nil => rfl
  | cons head rest induction =>
      simp [identityWitness, check, induction]

theorem check_sound {Item : Type} [DecidableEq Item]
    (witness : Witness Item) {source target : List Item}
    (valid : witness.check source target = true) :
    List.Perm source target := by
  induction witness generalizing source target with
  | empty =>
      cases source <;> cases target <;> simp [check] at valid
      exact .nil
  | keep head rest induction =>
      cases source with
      | nil => simp [check] at valid
      | cons current sourceTail =>
          cases target with
          | nil => simp [check] at valid
          | cons targetHead targetTail =>
              simp only [check, Bool.and_eq_true, decide_eq_true_eq] at valid
              have currentEq : current = head := valid.1.1
              have targetEq : targetHead = head := valid.1.2
              have restValid : rest.check sourceTail targetTail = true := valid.2
              subst current
              subst targetHead
              exact .cons head (induction restValid)
  | swap first second rest induction =>
      cases source with
      | nil => simp [check] at valid
      | cons currentFirst sourceTail =>
          cases sourceTail with
          | nil => simp [check] at valid
          | cons currentSecond sourceRest =>
              cases target with
              | nil => simp [check] at valid
              | cons targetSecond targetTail =>
                  cases targetTail with
                  | nil => simp [check] at valid
                  | cons targetFirst targetRest =>
                      simp only [check, Bool.and_eq_true,
                        decide_eq_true_eq] at valid
                      have firstEq : currentFirst = first := valid.1.1.1.1
                      have secondEq : currentSecond = second :=
                        valid.1.1.1.2
                      have targetSecondEq : targetSecond = second :=
                        valid.1.1.2
                      have targetFirstEq : targetFirst = first := valid.1.2
                      have restValid :
                          rest.check sourceRest targetRest = true := valid.2
                      subst currentFirst
                      subst currentSecond
                      subst targetSecond
                      subst targetFirst
                      exact List.Perm.trans
                        (List.Perm.swap second first sourceRest)
                        (.cons second (.cons first (induction restValid)))
  | trans middle first second firstInduction secondInduction =>
      simp only [check, Bool.and_eq_true] at valid
      exact (firstInduction valid.1).trans (secondInduction valid.2)

theorem exists_check_of_perm {Item : Type} [DecidableEq Item]
    {source target : List Item} (permutation : List.Perm source target) :
    exists witness : Witness Item, witness.check source target = true :=
  match permutation with
  | .nil => Exists.intro .empty rfl
  | .cons head rest =>
      match exists_check_of_perm rest with
      | Exists.intro witness witnessValid =>
          Exists.intro (.keep head witness)
            (by simp [check, witnessValid])
  | .swap first second tail =>
      Exists.intro (.swap second first (identityWitness tail))
        (by simp [check, identityWitness_check tail])
  | @List.Perm.trans _ _ middle _ first second =>
      match exists_check_of_perm first, exists_check_of_perm second with
      | Exists.intro firstWitness firstValid,
          Exists.intro secondWitness secondValid =>
          Exists.intro (.trans middle firstWitness secondWitness)
            (by simp [check, firstValid, secondValid])

theorem perm_iff_exists_check {Item : Type} [DecidableEq Item]
    {source target : List Item} :
    List.Perm source target <->
      exists witness : Witness Item, witness.check source target = true := by
  constructor
  case mp => exact exists_check_of_perm
  case mpr =>
      intro found
      cases found with
      | intro witness valid =>
          exact check_sound witness valid

end Witness

def permP : FormulaCode := FormulaCode.atom 0

def permQ : FormulaCode := FormulaCode.atom 1

def permR : FormulaCode := FormulaCode.atom 2

def repeatedWitness : Witness FormulaCode :=
  .swap permP permQ (.keep permP .empty)

theorem repeatedWitness_is_valid :
    repeatedWitness.check [permP, permQ, permP] [permQ, permP, permP] = true :=
  rfl

theorem repeatedWitness_is_permutation :
    List.Perm [permP, permQ, permP] [permQ, permP, permP] :=
  repeatedWitness.check_sound repeatedWitness_is_valid

def equalEntryWitness : Witness FormulaCode :=
  .swap permP permP .empty

theorem equalEntryWitness_is_valid :
    equalEntryWitness.check [permP, permP] [permP, permP] = true :=
  rfl

theorem equal_entry_swap_is_permutation :
    List.Perm [permP, permP] [permP, permP] :=
  equalEntryWitness.check_sound equalEntryWitness_is_valid

theorem no_false_singleton_witness :
    Not (exists witness : Witness FormulaCode,
      witness.check [permP] [permQ] = true) := by
  intro found
  cases found with
  | intro witness valid =>
      have permutation := Witness.check_sound witness valid
      have equalLists : [permP] = [permQ] := permutation.singleton_eq
      have equalHeads : permP = permQ := by
        injection equalLists
      cases equalHeads

end Logic.Reasoning.Specification.Propositional
