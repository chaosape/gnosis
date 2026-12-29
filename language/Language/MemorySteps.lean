import Language.MemoryContext
import Language.MemoryLayout

namespace Gnosis.Language.Memory

open Gnosis.Libraries.Memory

open ProgramMachine.Linear (Context Atom Replace Unique)
open Gnosis.Libraries.Object

variable {h t : Heap} {p q : Address} {limit n count width : Nat}
  {xs ys : Bytes} {vs : List UInt8} {i j : Nat}

private theorem atIndex {base i : Nat} {h : Heap} {x : Option Bytes} {u v : Context}
    (hit : h[i]? = some x) (y : Option Bytes)
    (r : Replace u v (block (base + (i + 1)) x) (block (base + (i + 1)) y)) :
    Replace u v (blocks base h) (blocks base (h.set i y)) := by
  induction h generalizing base i with
  | nil => cases hit
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      subst a
      exact r.right (blocks (base + 1) rest)
    | succ k =>
      rw [show base + (k + 1 + 1) = base + 1 + (k + 1) by omega] at r
      exact (ih (base := base + 1) (i := k) hit r).left (block (base + 1) a)

theorem focus {id : Nat} {u v : Context}
    (live : lookup h id = some xs) (y : Option Bytes)
    (change : Replace u v (block id (some xs)) (block id y)) :
    Replace u v (context h) (context (h.set (id - 1) y)) := by
  have frontierEq : frontier (h.set (id - 1) y) = frontier h := by
    simp [frontier, next]
  rw [context, context, frontierEq]
  cases id with
  | zero => cases live
  | succ k =>
    have hit : h[k]? = some (some xs) := by
      rw [lookup] at live
      cases eq : h[k]? with
      | none => simp [eq] at live
      | some b => rw [eq] at live; exact congrArg some live
    rw [<- Nat.zero_add (k + 1)] at change
    exact (atIndex (base := 0) hit y change).left [frontier h]

theorem range_write (id : Nat) (ok : writeBytes xs i vs = some ys) :
    exists previous : Bytes, previous.length = vs.length /\
      Replace (region id i previous) (region id i (initialized vs))
        (block id (some xs)) (block id (some ys)) := by
  let .intro pre (.intro mid (.intro post
    (.intro offset (.intro size (.intro a b))))) := split_write ok
  have len := (write_bounds ok).2
  refine .intro mid (.intro size ?_)
  rw [block, block, len, a, b, region_append, region_append, region_append, region_append,
    offset, Nat.zero_add, size, show (initialized vs).length = vs.length from List.length_map _]
  exact (((Replace.exactChange _ _).right (region id (i + vs.length) post)).left
    (region id 0 pre)).left [extent id _]

/-- A successful write can consume exactly the affected byte facts,
reissuing the same positions. The allocation length and all other bytes
remain in the common frame, independently of context order. -/
theorem write_context (ok : write h p vs = some t) {g d : Context}
    (before : (context h).Perm g) (after : (context t).Perm d) :
    exists previous : Bytes, previous.length = vs.length /\
      Replace (region p.id p.offset previous) (region p.id p.offset (initialized vs)) g d := by
  let .intro old (.intro out (.intro live (.intro valid eq))) := write_exact.mp ok
  subst t
  let .intro prev (.intro len r) := range_write p.id (write_iff.mpr valid)
  exact .intro prev (.intro len ((focus live (some out) r).exchange before after))

theorem free_context (ok : free h p = some t) :
    exists old, lookup h p.id = some old /\
      Replace (block p.id (some old)) [] (context h) (context t) := by
  let .intro _ (.intro (.intro old live) eq) := free_exact.mp ok
  subst t
  exact .intro old (.intro live (focus live none (Replace.exactChange _ _)))

private theorem newLast (base : Nat) (h : Heap) (xs : Bytes) :
    blocks base (h ++ [some xs]) =
      blocks base h ++ block (base + (h.length + 1)) (some xs) := by
  induction h generalizing base with
  | nil => simp [blocks]
  | cons x rest ih =>
    simp only [List.cons_append, blocks, ih, List.length_cons, List.append_assoc]
    rw [show base + 1 + (rest.length + 1) = base + (rest.length + 1 + 1) by omega]

theorem issue_context (h : Heap) (xs : Bytes) :
    Replace [frontier h] (frontier (issue h xs).1 :: block (next h).id (some xs))
      (context h) (context (issue h xs).1) := by
  refine .intro (blocks 0 h) (.intro .rfl ?_)
  simp only [issue, context, next, newLast, Nat.zero_add, List.cons_append]
  exact .cons _ List.perm_append_comm

theorem malloc_context (ok : malloc limit h n = some (t, q)) :
    n <= limit /\ q = next h /\ lookup h q.id = none /\
      Replace [frontier h] (frontier t :: block q.id (some (List.replicate n none)))
        (context h) (context t) := by
  unfold malloc at ok
  split at ok
  . cases ok
    exact .intro (by assumption) (.intro rfl (.intro (fresh h) (issue_context h _)))
  . cases ok

theorem calloc_context (ok : calloc limit h count width = some (t, q)) :
    count * width <= limit /\ q = next h /\
      Replace [frontier h] (frontier t :: block q.id
        (some (List.replicate (count * width) (some 0)))) (context h) (context t) := by
  let .intro fits eq := calloc_exact.mp ok
  let .intro first second := Prod.mk.inj eq
  subst t q
  exact .intro fits (.intro rfl (issue_context h _))

theorem realloc_context (ok : realloc limit h p n = some (t, q)) :
    exists old gone, lookup h p.id = some old /\
      Replace (block p.id (some old)) [] (context h) (context gone) /\
      Replace [frontier gone] (frontier t :: block q.id (some (resized old n)))
        (context gone) (context t) := by
  let .intro _ (.intro old (.intro gone (.intro live (.intro removed eq)))) :=
    realloc_exact.mp ok
  let .intro prev (.intro same changed) := free_context removed
  rw [live] at same
  cases same
  let .intro first second := Prod.mk.inj eq
  subst t q
  exact .intro old (.intro gone (.intro live (.intro changed (issue_context gone _))))

theorem read_context (ok : read h p n = some vs) {g : Context}
    (owns : (context h).Perm g) :
    Replace (region p.id p.offset (initialized vs)) (region p.id p.offset (initialized vs)) g g := by
  let .intro _ (.intro _ (.intro frame (.intro _ post))) :=
    write_context (read_safe ok).2 owns owns
  exact .intro frame (.intro post post)

/-- A write is a labeled replacement checked against both finite SL
contexts. Its witnesses cannot silently add, drop or grow an allocation. -/
def Write (h : Heap) (g : Context) (p : Address) (bs : List UInt8) (t : Heap) (d : Context) :=
  (context h).Perm g /\ (context t).Perm d /\
  exists old out prev, lookup h p.id = some old /\ Patch old p.offset bs out /\
    t = h.set (p.id - 1) (some out) /\ prev.length = bs.length /\
    Replace (region p.id p.offset prev) (region p.id p.offset (initialized bs)) g d

theorem write_adequate {g d : Context} (pre : (context h).Perm g) (post : (context t).Perm d) :
    Write h g p vs t d <-> write h p vs = some t := by
  constructor
  . intro op
    let .intro old (.intro out (.intro _ (.intro live (.intro valid (.intro result _))))) := op.2.2
    exact write_exact.mpr (.intro old (.intro out (.intro live (.intro valid result))))
  . intro ok
    let .intro old (.intro out (.intro live (.intro valid result))) := write_exact.mp ok
    let .intro prev (.intro size r) := write_context ok pre post
    exact .intro pre (.intro post (.intro old (.intro out (.intro prev (.intro live
      (.intro valid (.intro result (.intro size r))))))))

theorem write_bound {g d : Context} (w : Write h g p vs t d) :
    Unique g /\ Unique d /\ exists bytes, lookup h p.id = some bytes /\
      p.offset + vs.length <= bytes.length := by
  let .intro old (.intro _ (.intro live (.intro _ (.intro bound _)))) :=
    write_safe ((write_adequate w.1 w.2.1).mp w)
  exact .intro (ProgramMachine.Linear.uniquePerm (unique_context h) w.1)
    (.intro (ProgramMachine.Linear.uniquePerm (unique_context t) w.2.1)
      (.intro old (.intro live bound)))

theorem typed_write {I : Type} {D : I -> Type} {i : I} (rep : Layout D) (x : D i)
    {g d : Context} (pre : (context h).Perm g) (post : (context t).Perm d)
    (ok : rep.store h p x = some t) :
    Write h g p (rep.emit x) t d /\ rep.load t p i (rep.emit x).length = some x :=
  .intro ((write_adequate pre post).mpr ok) (rep.store_load ok)

end Gnosis.Language.Memory
