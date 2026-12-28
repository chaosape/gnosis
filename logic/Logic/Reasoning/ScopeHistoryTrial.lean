/-! A finite trial of one shared declaration history and selected binding
lists.

This is data for a reasoning trial, not a new inference rule. A history is
ordered from oldest to newest. An ordinary variable may denote a nominal
name only when that name is declared strictly earlier. A binding retains
the variable's declaration position, its sort and the earlier nominal name
it denotes. A selected binding list checks this scope condition and the
absence of its key from the tail.
-/

namespace Logic.Reasoning.ScopeHistoryTrial

/-- Sorts used by the concrete history. -/
inductive RSort where
  | number
  | text
  deriving DecidableEq

/-- One declaration in an ordered history. -/
inductive Declaration where
  | variable (id : Nat) (sort : RSort)
  | nominal (name : Nat)
  deriving DecidableEq

/-- A declaration history, oldest first. -/
abbrev History := List Declaration

/-- ASCII membership predicate with direct recursive equations. -/
def Occurs {A : Type} (item : A) : List A -> Prop
  | [] => False
  | current :: rest => item = current \/ Occurs item rest

/-- A name declaration is fresh relative to a prefix when that prefix does
not already contain the same nominal declaration. -/
def FreshNominal (history : History) (name : Nat) : Prop :=
  Not (Occurs (Declaration.nominal name) history)

/-- A variable occurrence is resolved by an earlier ordinary declaration. -/
inductive Term where
  | variable (id : Nat) (sort : RSort)
  | nominal (name : Nat)
  deriving DecidableEq

/-- The declaration required by a term in a prefix. -/
def Term.required : Term -> Declaration
  | .variable id sort => .variable id sort
  | .nominal name => .nominal name

/-- A term is available in a prefix when its required declaration occurs
there. This is the support condition for a substitution value. -/
def Term.Available (history : History) (term : Term) : Prop :=
  Occurs term.required history

/-- A substitution targets the variable declared at `position` and gives it
a replacement term. The sort records the target declaration's type. -/
structure Substitution where
  position : Nat
  target : Nat
  sort : RSort
  value : Term

/-- Optional lookup by position in an oldest-first history. -/
def History.at? (history : History) : Nat -> Option Declaration
  | 0 => history.head?
  | index + 1 =>
      match history with
      | [] => none
      | _ :: rest => History.at? rest index

@[simp] theorem History.at?_zero (history : History) :
    History.at? history 0 = history.head? := by
  cases history <;> rfl

@[simp] theorem History.at?_succ (history : History) (index : Nat) :
    History.at? history (index + 1) =
      match history with
      | [] => none
      | _ :: rest => History.at? rest index := by
  cases history <;> rfl

/-- The declaration at the target position must be the named variable of the
same sort. Its replacement may mention only declarations in the strict
prefix before that position. The strictness rejects using a later fresh
name and also rejects a self-reference. -/
def Substitution.RespectsSupport (history : History)
    (substitution : Substitution) : Prop :=
  match history.at? substitution.position with
  | some (.variable id sort) =>
      id = substitution.target /\
      sort = substitution.sort /\
      substitution.value.Available (history.take substitution.position)
  | _ => False

/-- One entry of a binding context. The variable at `position` is the key;
`sort` is its assigned sort and `denotes` is an earlier nominal name. -/
structure Binding where
  position : Nat
  key : Nat
  sort : RSort
  denotes : Nat

/-- The declaration at the binding position is the key variable, and the
denoted nominal declaration occurs strictly before it. -/
def Binding.Scoped (history : History) (binding : Binding) : Prop :=
  match history.at? binding.position with
  | some (.variable key sort) =>
      key = binding.key /\
      sort = binding.sort /\
      Occurs (Declaration.nominal binding.denotes)
        (history.take binding.position)
  | _ => False

/-- A key is absent from the tail of a checked binding list. -/
def Binding.KeyAbsent (key : Nat) (tail : List Binding) : Prop :=
  forall binding, Occurs binding tail -> key = binding.key -> False

/-- A binding context is checked relative to one fixed history. Its entries
have unique keys, and each key and denoted name has the required scope.
Repeated sorts are allowed for distinct keys. -/
inductive BindingContext (history : History) : List Binding -> Prop where
  | nil : BindingContext history []
  | cons {binding : Binding} {tail : List Binding}
      (wellScoped : binding.Scoped history)
      (absent : Binding.KeyAbsent binding.key tail)
      (rest : BindingContext history tail) :
      BindingContext history (binding :: tail)

namespace BindingContext

theorem member_scoped {history : History} {bindings : List Binding}
    (context : BindingContext history bindings)
    {binding : Binding} (member : Occurs binding bindings) :
    binding.Scoped history := by
  induction context with
  | nil =>
      simp [Occurs] at member
  | cons headScoped _ _ restInduction =>
      simp only [Occurs] at member
      cases member with
      | inl equal =>
          subst binding
          exact headScoped
      | inr memberTail => exact restInduction memberTail

/-- A checked list is a partial function from keys to bindings. In
particular, two successful lookups of one key cannot return distinct
assigned sorts. -/
theorem lookup_unique {history : History} {bindings : List Binding}
    (context : BindingContext history bindings)
    {left right : Binding}
    (leftMember : Occurs left bindings)
    (rightMember : Occurs right bindings)
    (sameKey : left.key = right.key) :
    left = right := by
  induction context with
  | nil =>
      simp [Occurs] at leftMember
  | cons headScoped absent rest induction =>
      simp only [Occurs] at leftMember rightMember
      cases leftMember with
      | inl leftHead =>
          subst left
          cases rightMember with
          | inl rightHead =>
              subst right
              rfl
          | inr rightTail =>
              exact False.elim (absent right rightTail sameKey)
      | inr leftTail =>
          cases rightMember with
          | inl rightHead =>
              subst right
              exact False.elim (absent left leftTail sameKey.symm)
          | inr rightTail => exact induction leftTail rightTail

theorem lookup_sort_unique {history : History} {bindings : List Binding}
    (context : BindingContext history bindings)
    {left right : Binding}
    (leftMember : Occurs left bindings)
    (rightMember : Occurs right bindings)
    (sameKey : left.key = right.key) :
    left.sort = right.sort := by
  have equalBinding := context.lookup_unique leftMember rightMember sameKey
  subst equalBinding
  rfl

end BindingContext

/-- A branch carries the full shared history and a selected binding list. -/
structure Branch where
  history : History
  bindings : List Binding

/-- A split relates two branches that carry exactly the same full history.
The selected binding lists may differ. -/
inductive Split : Branch -> Branch -> Prop where
  | sameHistory (history : History)
      (leftBindings rightBindings : List Binding) :
      Split { history := history, bindings := leftBindings }
        { history := history, bindings := rightBindings }

theorem Split.left_history {left right : Branch} (split : Split left right) :
    left.history = right.history := by
  cases split
  rfl

theorem Split.right_is_shared {left right : Branch} {history : History}
    (split : Split left right) (leftHistory : left.history = history) :
    right.history = history := by
  rw [<- leftHistory]
  exact split.left_history.symm

/-- A branch refers to a nominal name when one of its selected bindings
denotes that name. -/
def Branch.UsesName (branch : Branch) (name : Nat) : Prop :=
  exists binding, Occurs binding branch.bindings /\ binding.denotes = name

/-- A branch contains a binding key. -/
def Branch.UsesKey (branch : Branch) (key : Nat) : Prop :=
  exists binding, Occurs binding branch.bindings /\ binding.key = key

/-! The concrete history contains the required ordinary variable `x`, fresh
nominal `n`, and later ordinary variable `y`. It also contains a second
later ordinary variable `z` so two distinct branch entries can refer to the
same earlier name without duplicating a key. -/

def x : Nat := 0
def n : Nat := 1
def y : Nat := 2
def z : Nat := 3

def fixedHistory : History :=
  [.variable x .number,
   .nominal n,
   .variable y .number,
   .variable z .number]

/-- The name was fresh immediately before its declaration. -/
theorem nominal_was_fresh_at_declaration :
    FreshNominal [.variable x .number] n := by
  simp [FreshNominal, Occurs, x, n]

/-- Once the declaration is in the full history, it is not globally fresh. -/
theorem nominal_is_not_globally_fresh :
    Not (FreshNominal fixedHistory n) := by
  simp [FreshNominal, Occurs, fixedHistory, x, n, y, z]

def laterReference : Substitution where
  position := 2
  target := y
  sort := .number
  value := .nominal n

/-- The strict prefix before the later variable contains the nominal name. -/
theorem later_reference_value_available :
    Term.Available (fixedHistory.take laterReference.position)
      (Term.nominal n) := by
  simp [laterReference, fixedHistory, Term.Available, Term.required,
    Occurs, x, n, y, z]

/-- A later ordinary variable may use the earlier nominal name. -/
theorem later_reference_respects_support :
    laterReference.RespectsSupport fixedHistory := by
  simp [laterReference, Substitution.RespectsSupport, fixedHistory,
    Term.Available, Term.required, Occurs, x, n, y, z]

def earlierReference : Substitution where
  position := 0
  target := x
  sort := .number
  value := .nominal n

/-- This is the exact scope premise that fails for the earlier variable. -/
theorem earlier_reference_value_unavailable :
    Not (Term.Available (fixedHistory.take earlierReference.position)
      (Term.nominal n)) := by
  simp [earlierReference, fixedHistory, Term.Available, Term.required,
    Occurs, x, n, y, z]

/-- Replacing the earlier variable `x` by the later nominal `n` fails the
strict-prefix support premise: the prefix before `x` is empty. -/
theorem earlier_reference_rejected :
    Not (earlierReference.RespectsSupport fixedHistory) := by
  simp [earlierReference, Substitution.RespectsSupport, fixedHistory,
    Term.Available, Term.required, Occurs, x, n, y, z]

def yBinding : Binding where
  position := 2
  key := y
  sort := .number
  denotes := n

def zBinding : Binding where
  position := 3
  key := z
  sort := .number
  denotes := n

theorem y_binding_scoped : yBinding.Scoped fixedHistory := by
  simp [yBinding, Binding.Scoped, Occurs, fixedHistory, x, n, y, z]

theorem z_binding_scoped : zBinding.Scoped fixedHistory := by
  simp [zBinding, Binding.Scoped, Occurs, fixedHistory, x, n, y, z]

theorem yContext : BindingContext fixedHistory [yBinding] :=
  .cons y_binding_scoped
    (by
      intro binding member
      cases member)
    .nil

theorem zContext : BindingContext fixedHistory [zBinding] :=
  .cons z_binding_scoped
    (by
      intro binding member
      cases member)
    .nil

/-- Two distinct variables of the same sort and the same earlier denoted
name may both occur in one checked context. -/
theorem distinct_keys_same_sort_and_name :
    (yBinding.key = zBinding.key -> False) /\
      yBinding.sort = zBinding.sort /\
      yBinding.denotes = zBinding.denotes /\
      BindingContext fixedHistory [yBinding, zBinding] := by
  exact And.intro (by decide)
    (And.intro rfl
      (And.intro rfl
        (BindingContext.cons y_binding_scoped
          (by
            intro binding member
            simp only [Occurs] at member
            cases member with
            | inl equal =>
                subst equal
                decide
            | inr impossible => cases impossible)
          zContext)))

def leftBranch : Branch := { history := fixedHistory, bindings := [yBinding] }
def rightBranch : Branch := { history := fixedHistory, bindings := [zBinding] }
def emptyBranch : Branch := { history := fixedHistory, bindings := [] }

theorem sharedReferenceSplit : Split leftBranch rightBranch :=
  .sameHistory fixedHistory [yBinding] [zBinding]

theorem localAbsenceSplit : Split leftBranch emptyBranch :=
  .sameHistory fixedHistory [yBinding] []

theorem branches_share_one_history :
    leftBranch.history = fixedHistory /\
      rightBranch.history = fixedHistory :=
  And.intro rfl rfl

theorem branches_are_split : Split leftBranch rightBranch :=
  sharedReferenceSplit

/-- Both branch entries denote the same earlier nominal name `n`. -/
theorem pair_branches_refer_to_same_earlier_name :
    leftBranch.UsesName n /\ rightBranch.UsesName n := by
  exact And.intro
    (Exists.intro yBinding (And.intro (by simp [leftBranch, Occurs]) rfl))
    (Exists.intro zBinding (And.intro (by simp [rightBranch, Occurs]) rfl))

/-- One selected binding list has no entry for `n`, while the left one
does. This is a property of the selected sublists only. -/
theorem name_absent_in_one_selection :
    Not (emptyBranch.UsesName n) /\ leftBranch.UsesName n := by
  exact And.intro
    (by
      intro found
      cases found with
      | intro binding rest =>
          cases rest with
          | intro member denotes =>
                  simp [emptyBranch, Occurs] at member)
    (pair_branches_refer_to_same_earlier_name).1

/-- A selected sublist can omit the key `y` even though `y` is declared in
the shared history. Local key lookup is not a freshness test. -/
theorem local_key_absence_is_not_global_declaration_absence :
    Not (rightBranch.UsesKey y) /\
      Occurs (Declaration.variable y .number) fixedHistory := by
  exact And.intro
    (by
      intro found
      cases found with
      | intro binding rest =>
          cases rest with
          | intro member key =>
              simp [rightBranch, Occurs] at member
              subst binding
              simp [zBinding, y, z] at key)
    (by simp [fixedHistory, Occurs, x, n, y, z])

/-- Absence of `n` from one selected binding list does not imply that the
declaration `n` is fresh in the shared history. -/
theorem local_lookup_does_not_prove_global_freshness :
    (forall binding, Occurs binding emptyBranch.bindings ->
      binding.denotes = n -> False) /\
      Not (FreshNominal fixedHistory n) := by
  exact And.intro
    (by
      intro binding member
      simp [emptyBranch, Occurs] at member)
    nominal_is_not_globally_fresh

end Logic.Reasoning.ScopeHistoryTrial
