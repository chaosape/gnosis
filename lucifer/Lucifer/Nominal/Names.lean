import Init

namespace Lucifer.Nominal

abbrev Name := Nat

def swap (a b n : Name) : Name :=
  if n = a then b else if n = b then a else n

@[simp] theorem swap_left (a b : Name) : swap a b a = b := by simp [swap]
@[simp] theorem swap_right (a b : Name) : swap a b b = a := by
  by_cases h : b = a <;> simp [swap, h]

@[simp] theorem swap_twice (a b n : Name) : swap a b (swap a b n) = n := by
  by_cases h : n = a
  . simp [h]
  by_cases k : n = b
  . simp [k]
  simp [swap, h, k]

abbrev Outside (a : Name) (names : List Name) := Not (List.Mem a names)

private theorem belowBound (xs : List Name) {a : Name} (h : List.Mem a xs) :
    a <= xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact Nat.le_max_left ..
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- One name avoiding all entries, including repeated entries. -/
theorem existsFresh (names : List Name) : Exists fun a => Outside a names :=
  .intro (names.foldr max 0 + 1) (fun h => Nat.not_succ_le_self _ (belowBound names h))

theorem outsideAppend {a : Name} {xs ys : List Name} :
    Outside a (xs ++ ys) <-> Outside a xs /\ Outside a ys := by
  change Not (Membership.mem (xs ++ ys) a) <-> _
  rw [List.mem_append, not_or]
  rfl

/-- The exception list is finite. Its order and multiplicity are immaterial. -/
def Cofinite (P : Name -> Prop) : Prop :=
  Exists fun exceptions : List Name => forall a, Outside a exceptions -> P a

def Supports (parameters : List Name) (P : Name -> Prop) : Prop :=
  forall a b, Outside a parameters -> Outside b parameters ->
    forall n, P (swap a b n) <-> P n

theorem cofinite_iff_fresh {S : List Name} {P : Name -> Prop} (h : Supports S P)
    {a : Name} (ha : Outside a S) : Cofinite P <-> P a := by
  constructor
  . intro co
    let .intro E he := co
    let .intro b hb := existsFresh (S ++ E)
    have both := outsideAppend.mp hb
    simpa using (h b a both.1 ha b).mpr (he b both.2)
  . intro p
    refine .intro S (fun b hb => ?_)
    simpa using (h a b ha hb a).mpr p

inductive Kind where
  | ordinary | fresh
  deriving DecidableEq

/-- Newest entry first. Each declaration here has the single name sort. -/
inductive Admissible : List Kind -> List Name -> Prop where
  | nil : Admissible [] []
  | ordinary {ks ns} (a : Name) : Admissible ks ns -> Admissible (.ordinary :: ks) (a :: ns)
  | fresh {ks ns} (a : Name) : Outside a ns -> Admissible ks ns -> Admissible (.fresh :: ks) (a :: ns)

theorem Admissible.rename {ks ns} (env : Admissible ks ns) (a b : Name) :
    Admissible ks (ns.map (swap a b)) := by
  induction env with
  | nil => exact .nil
  | ordinary n _ ih => exact .ordinary _ ih
  | fresh n hn _ ih =>
    refine .fresh _ (fun h => ?_) ih
    let .intro m (.intro hm eq) := List.mem_map.mp h
    have same := congrArg (swap a b) eq
    simp only [swap_twice] at same
    exact hn (same.subst hm)

end Lucifer.Nominal
