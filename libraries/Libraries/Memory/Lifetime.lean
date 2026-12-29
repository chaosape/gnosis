import Libraries.Memory.Heap

namespace Gnosis.Libraries.Memory

/-- State changes for the bounds argument. Reads and rejected requests
retain their input heap. The result-bearing operations are in Heap. -/
inductive Change (limit : Nat) : Heap -> Heap -> Prop where
  | unchanged (h) : Change limit h h
  | allocate {h t p n} (ok : malloc limit h n = some (t, p)) : Change limit h t
  | zero {h t p n w} (ok : calloc limit h n w = some (t, p)) : Change limit h t
  | store {h t p bs} (ok : write h p bs = some t) : Change limit h t
  | release {h t p} (ok : free h p = some t) : Change limit h t
  | resize {h t p q n} (ok : realloc limit h p n = some (t, q)) : Change limit h t

inductive Changes (limit : Nat) : Heap -> Heap -> Prop where
  | done (h) : Changes limit h h
  | cons {h u t} (head : Change limit h u) (tail : Changes limit u t) : Changes limit h t

/-- For each already issued identity, neither the number of accessible
bytes nor a retired allocation can grow back. -/
def Preserves (h t : Heap) :=
  h.length <= t.length /\
    forall id, id <= h.length -> lookup t id = none \/
      (lookup t id).map List.length = (lookup h id).map List.length

theorem Preserves.trans {h u t : Heap} (first : Preserves h u) (last : Preserves u t) :
    Preserves h t := by
  refine .intro (Nat.le_trans first.1 last.1) ?_
  intro id le
  cases last.2 id (Nat.le_trans le first.1) with
  | inl gone => exact .inl gone
  | inr same =>
    cases first.2 id le with
    | inl gone =>
      rw [gone] at same
      exact .inl (Option.map_eq_none_iff.mp same)
    | inr equal => exact .inr (same.trans equal)

theorem preserves_issue (h : Heap) (xs : Bytes) : Preserves h (issue h xs).1 := by
  refine .intro (by simp [issue]) ?_
  intro id priorId
  exact .inr (congrArg (Option.map List.length) (prior _ priorId))

theorem preserves_free {h t p} (ok : free h p = some t) : Preserves h t := by
  have result := retired ok
  refine .intro (Nat.le_of_eq result.2.1.symm) ?_
  intro id _
  by_cases same : p.id = id
  . subst id
    exact .inl result.1
  . exact .inr (congrArg (Option.map List.length) (result.2.2 _ same))

theorem Change.preserves {limit h t} (step : Change limit h t) : Preserves h t := by
  cases step with
  | unchanged => exact .intro (Nat.le_refl _) (fun _ _ => .inr rfl)
  | allocate ok =>
    unfold malloc at ok
    split at ok <;> cases ok
    exact preserves_issue _ _
  | zero ok =>
    let .intro a _ := Prod.mk.inj (calloc_exact.mp ok).2
    rw [a]
    exact preserves_issue _ _
  | release ok => exact preserves_free ok
  | resize ok =>
    let .intro _ (.intro old (.intro gone (.intro _ (.intro removed eq)))) := realloc_exact.mp ok
    let .intro first _ := Prod.mk.inj eq
    rw [first]
    exact (preserves_free removed).trans (preserves_issue _ _)
  | @store _ p _ ok =>
    let .intro src (.intro dst (.intro live (.intro hit
      (.intro _ (.intro size (.intro _ unmodified)))))) := write_safe ok
    have len : t.length = h.length := by
      let .intro _ (.intro _ (.intro _ (.intro _ eq))) := write_exact.mp ok
      rw [eq, List.length_set]
    refine .intro (Nat.le_of_eq len.symm) ?_
    intro id _
    by_cases same : p.id = id
    . subst id
      exact .inr (by simp [live, hit, size])
    . exact .inr (congrArg (Option.map List.length) (unmodified _ same))

theorem Changes.preserves {limit h t} (steps : Changes limit h t) : Preserves h t := by
  induction steps with
  | done => exact .intro (Nat.le_refl _) (fun _ _ => .inr rfl)
  | cons step _ ih => exact step.preserves.trans ih

theorem outside_after {limit h t p old bs}
    (starts : lookup h p.id = some old) (over : old.length < p.offset + bs.length)
    (steps : Changes limit h t) : write t p bs = none := by
  cases steps.preserves.2 p.id (issued starts).2 with
  | inl dead => exact (missing dead bs 0).1
  | inr eq =>
    cases hit : lookup t p.id with
    | none => exact (missing hit bs 0).1
    | some now =>
      rw [hit, starts] at eq
      exact outside hit (by rw [Option.some.inj eq]; exact over)

theorem stale_after {limit h t u p} (released : free h p = some t)
    (steps : Changes limit t u) : lookup u p.id = none := by
  let .intro _ (.intro (.intro _ live) _) := free_exact.mp released
  have gone := retired released
  have le := (issued live).2
  cases steps.preserves.2 p.id (by rw [gone.2.1]; exact le) with
  | inl dead => exact dead
  | inr same =>
    rw [gone.1] at same
    exact Option.map_eq_none_iff.mp same

end Gnosis.Libraries.Memory
