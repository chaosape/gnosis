import Libraries.Memory.Bytes

namespace Gnosis.Libraries.Memory

/-- Issued identities start at one. A retired identity stays in the
table as none. The table is a representation, not a context order. -/
abbrev Heap := List (Option Bytes)

structure Address where
  id : Nat
  offset : Nat := 0
  deriving DecidableEq, Repr

def lookup (h : Heap) : Nat -> Option Bytes
  | 0 => none
  | k + 1 => h[k]?.join

def next (h : Heap) : Address := { id := h.length + 1 }

def issue (h : Heap) (data : Bytes) : Prod Heap Address :=
  (h ++ [some data], next h)

def malloc (limit : Nat) (h : Heap) (size : Nat) : Option (Prod Heap Address) :=
  if size <= limit then some (issue h (List.replicate size none)) else none

/-- The product is computed with unbounded naturals, then checked against
the target's limit before constructing the payload. -/
def calloc (limit : Nat) (h : Heap) (count width : Nat) : Option (Prod Heap Address) :=
  if count * width <= limit then
    some (issue h (List.replicate (count * width) (some 0)))
  else none

def read (h : Heap) (p : Address) (n : Nat) : Option (List UInt8) := do
  let data <- lookup h p.id
  readBytes data p.offset n

def write (h : Heap) (p : Address) (vs : List UInt8) : Option Heap := do
  let old <- lookup h p.id
  let out <- writeBytes old p.offset vs
  pure (h.set (p.id - 1) (some out))

def free (h : Heap) (p : Address) : Option Heap := do
  if p.offset != 0 then none else
    let _ <- lookup h p.id
    pure (h.set (p.id - 1) none)

def resized (old : Bytes) (n : Nat) : Bytes :=
  old.take n ++ List.replicate (n - old.length) none

/-- Reallocation retires the old identity, even if hardware could reuse
the address. On failure the caller retains the original heap. -/
def realloc (limit : Nat) (h : Heap) (p : Address) (n : Nat) :
    Option (Prod Heap Address) := do
  if n > limit then none else
    let old <- lookup h p.id
    let retired <- free h p
    pure (issue retired (resized old n))

variable {h t : Heap} {p q : Address} {old out : Bytes} {bs : List UInt8}
  {id limit count width n : Nat}

theorem issued (live : lookup h id = some old) : 0 < id /\ id <= h.length := by
  cases id with
  | zero => cases live
  | succ i =>
    rw [lookup] at live
    cases hit : h[i]? with
    | none => simp [hit] at live
    | some v =>
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      omega

theorem fresh (h : Heap) : lookup h (next h).id = none := by
  simp [next, lookup]

theorem newBlock (h : Heap) (data : Bytes) :
    lookup (issue h data).1 (next h).id = some data := by
  simp [issue, next, lookup]

theorem prior (data : Bytes) (le : id <= h.length) :
    lookup (issue h data).1 id = lookup h id := by
  cases id with
  | zero => rfl
  | succ i =>
    simp only [lookup, issue]
    rw [List.getElem?_append_left (by omega)]

theorem update (live : lookup h id = some old) (v : Option Bytes) :
    lookup (h.set (id - 1) v) id = v := by
  have b := issued live
  cases id with
  | zero => omega
  | succ i =>
    simp only [lookup, Nat.add_sub_cancel, List.getElem?_set_self (by omega : i < h.length)]
    rfl

theorem other {j : Nat} (live : lookup h id = some old) (ne : Not (id = j))
    (v : Option Bytes) : lookup (h.set (id - 1) v) j = lookup h j := by
  have b := issued live
  cases j with
  | zero => rfl
  | succ k => simp only [lookup, List.getElem?_set_ne (by omega : Not (id - 1 = k))]

theorem write_exact :
    write h p bs = some t <->
      exists src dst, lookup h p.id = some src /\ Patch src p.offset bs dst /\
        t = h.set (p.id - 1) (some dst) := by
  simp [write, Option.bind_eq_some_iff, write_iff]
  simp only [eq_comm]

theorem write_safe (ok : write h p bs = some t) :
    exists src dst, lookup h p.id = some src /\ lookup t p.id = some dst /\
      p.offset + bs.length <= src.length /\ dst.length = src.length /\
      read t p bs.length = some bs /\
      forall j, Not (p.id = j) -> lookup t j = lookup h j := by
  let .intro src (.intro dst (.intro live (.intro patch eq))) := write_exact.mp ok
  subst t
  have wrote := write_iff.mpr patch
  have hit := update live (some dst)
  have bounds := write_bounds wrote
  refine .intro src (.intro dst (.intro live (.intro hit
    (.intro bounds.1 (.intro bounds.2 (.intro ?_ (fun j ne => other live ne _)))))))
  simp only [read, hit]
  exact read_write wrote

theorem outside (live : lookup h p.id = some old) (over : old.length < p.offset + bs.length) :
    write h p bs = none := by
  simp [write, live, writeBytes, Nat.not_le_of_lt over]

theorem missing (dead : lookup h p.id = none) (bs : List UInt8) (n : Nat) :
    write h p bs = none /\ read h p n = none /\ free h p = none := by
  simp [write, read, free, dead]

theorem free_exact :
    free h p = some t <-> p.offset = 0 /\ (exists data, lookup h p.id = some data) /\
      t = h.set (p.id - 1) none := by
  by_cases zero : p.offset = 0
  . cases hit : lookup h p.id <;> simp [free, hit, zero]
    exact eq_comm
  . simp [free, zero]

theorem retired (ok : free h p = some t) :
    lookup t p.id = none /\ t.length = h.length /\
    forall j, Not (p.id = j) -> lookup t j = lookup h j := by
  let .intro _ (.intro (.intro _ live) eq) := free_exact.mp ok
  subst t
  exact .intro (update live none) (.intro List.length_set (fun j ne => other live ne _))

theorem calloc_exact : calloc limit h count width = some (t, q) <->
    count * width <= limit /\ (t, q) = issue h (List.replicate (count * width) (some 0)) := by
  simp [calloc, eq_comm]

theorem zeroed (ok : calloc limit h count width = some (t, q)) :
    lookup h q.id = none /\ read t q (count * width) = some (List.replicate (count * width) 0) := by
  have eq := (calloc_exact.mp ok).2
  have left := congrArg Prod.fst eq
  have right := congrArg Prod.snd eq
  change t = _ at left
  change q = next h at right
  subst t q
  refine .intro (fresh h) ?_
  rw [read, newBlock]
  simp [next, readBytes, unpack_iff, initialized]

theorem resize_spec (old : Bytes) (n : Nat) :
    (resized old n).length = n /\ (resized old n).take (min n old.length) = old.take n := by
  constructor
  . simp [resized]
    omega
  . rw [resized, List.take_append_of_le_length (by simp), List.take_take]
    by_cases le : n <= old.length
    . simp [Nat.min_eq_left le]
    . have lt : old.length <= n := by omega
      simp [Nat.min_eq_right lt, Nat.min_eq_left lt, List.take_of_length_le lt]

theorem realloc_exact :
    realloc limit h p n = some (t, q) <->
    n <= limit /\ exists src gone, lookup h p.id = some src /\ free h p = some gone /\
      (t, q) = issue gone (resized src n) := by
  by_cases lt : limit < n
  . simp [realloc, lt, Nat.not_le_of_lt lt]
  . simp [realloc, lt, Nat.le_of_not_gt lt, Option.bind_eq_some_iff]
    simp only [eq_comm]

theorem realloc_safe (ok : realloc limit h p n = some (t, q)) :
    p.offset = 0 /\ q = next h /\ Not (p.id = q.id) /\ lookup t p.id = none /\
    exists src, lookup h p.id = some src /\ lookup t q.id = some (resized src n) /\
      (resized src n).length = n /\ (resized src n).take (min n src.length) = src.take n := by
  let .intro _ (.intro src (.intro gone (.intro live (.intro goneOk eq)))) := realloc_exact.mp ok
  have a := (retired goneOk)
  have oldBound := (issued live).2
  change (t, q) = (_, next gone) at eq
  cases Prod.mk.inj eq with
  | intro left right =>
    subst t q
    refine .intro (free_exact.mp goneOk).1 (.intro ?_ (.intro ?_ (.intro ?_
      (.intro src (.intro live (.intro (newBlock gone _) (resize_spec src n)))))))
    . simp [next, a.2.1]
    . simp [next, a.2.1]
      omega
    . exact (prior _ (show p.id <= gone.length by omega)).trans a.1

theorem read_exact :
    read h p n = some bs <->
      exists old, lookup h p.id = some old /\ p.offset + n <= old.length /\
        (old.drop p.offset).take n = initialized bs := by
  simp [read, readBytes, Option.bind_eq_some_iff, unpack_iff]

theorem read_safe (ok : read h p n = some bs) :
    bs.length = n /\ write h p bs = some h := by
  let .intro src (.intro live (.intro bound eq)) := read_exact.mp ok
  have len := congrArg List.length eq
  simp only [List.length_take, List.length_drop, initialized, List.length_map] at len
  have size : bs.length = n := by omega
  refine .intro size (write_exact.mpr (.intro src (.intro src (.intro live (.intro ?_ ?_)))))
  . apply (patch_iff ..).mpr
    refine .intro (by omega) ?_
    have width : (initialized bs).length = n := by simp [initialized, size]
    rw [splice, width, <- eq, List.append_assoc, <- List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  . cases p with
    | mk id off =>
      cases id with
      | zero => cases live
      | succ k =>
        change h = h.set k (some src)
        change h[k]?.join = some src at live
        cases present : h[k]? with
        | none => simp [present] at live
        | some b =>
          rw [present] at live
          have same : b = some src := live
          subst b
          have lt := (List.getElem?_eq_some_iff.mp present).choose
          apply List.ext_getElem?
          intro j
          by_cases eq : k = j
          . subst j
            rw [List.getElem?_set_self lt, present]
          . rw [List.getElem?_set_ne eq]

end Gnosis.Libraries.Memory
