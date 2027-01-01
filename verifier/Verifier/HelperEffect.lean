import Verifier.PoolInput

/-! Frame conditions for input. The same helper can run on different
allocations of sufficient size. Only a positive input reply can change
the bytes of a returned allocation. The separate read effect gives
the exact prefix, payload, history and untouched suffix. -/
namespace Gnosis.Verifier.Stream.Helpers
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO

def sized (h : List (Option Nat)) : StreamCall -> Bool
  | .mk .read [.i32 _,.i64 i,.i64 n] _ =>
    if i.toInt.toNat = 0 then false else match (h[i.toInt.toNat-1]?).join with
    | none => true
    | some size => n.toInt.toNat <= size
  | _ => true

def Fits (s : Device) (cs : Calls) := cs.all (sized (layout s.heap)) = true

def modifies (i : Nat) : StreamCall -> Bool
  | .mk .read [.i32 _,.i64 h,.i64 _] (.i64 r) => h.toInt.toNat == i && 0 < r.toInt.toNat
  | _ => false

structure ChangeSet (pre post : Handles) (cs : Calls) (s t : Device) : Prop where
  live : Owns t post
  gone : forall i, List.Mem i pre -> Not (List.Mem i post) -> lookup t.heap i = none
  same : forall i, (Not (List.Mem i pre) \/ (List.Mem i post /\ cs.any (modifies i) = false)) ->
    lookup t.heap i = lookup s.heap i
  sizes : forall i bytes, lookup t.heap i = some bytes ->
    exists old, lookup s.heap i = some old /\ old.length = bytes.length

def Updates (a : Handles) (cs : Calls) (b : Handles) :=
  forall limit (s : Device), Owns s a -> Fits s cs ->
    (forall src, exists t, Api.Path (Pool.Delivered src limit) s cs t) /\
    forall t, Api.Path (Statement.IO.Step limit) s cs t -> ChangeSet a b cs s t

variable {a b c : Handles} {xs ys : Calls} {s t u : Device}

theorem lengthAt (h : Heap) (i : Nat) (pos : 0 < i) :
    (layout h)[i-1]?.join = (lookup h i).map List.length := by
  cases i with
  | zero => omega
  | succ i =>
    simp only [layout,List.getElem?_map,lookup,Nat.add_sub_cancel]
    cases h[i]? <;> rfl

theorem ChangeSet.fits (delta : ChangeSet a b xs s t) (ok : Fits s ys) : Fits t ys := by
  apply List.all_eq_true.mpr
  intro e mem
  have prior := List.all_eq_true.mp ok e mem
  unfold sized at *
  split
  . rename_i call fd i n result
    simp only at prior
    by_cases pos : 0 < i.toInt.toNat
    . simp only [ite_eq_right (Nat.ne_of_gt pos)] at prior |-
      rw [lengthAt _ _ pos] at prior
      rw [lengthAt _ _ pos]
      cases hit : lookup t.heap i.toInt.toNat with
      | none => rfl
      | some bytes =>
        let .intro old (.intro earlier same) := delta.sizes _ _ hit
        simpa only [earlier,same,Option.map_some] using prior
    . rw [ite_eq_left (Nat.eq_zero_of_not_pos pos)] at prior
      contradiction
  . rfl

theorem Updates.pure (f : Frame a xs b) (quiet : xs.all (fun c => c.op != .read)) :
    Updates a xs b := by
  intro limit start owns _
  let .intro (.intro t path) all := f limit start owns
  refine .intro (fun _ => .intro t (Pool.withoutReads path quiet)) ?_
  intro final run
  have h := all final run
  refine .mk h.1 h.2.1 (fun i kept => h.2.2 i (kept.imp_right And.left)) ?_
  intro i bytes hit
  have unchanged : lookup final.heap i = lookup start.heap i := by
    by_cases mem : List.Mem i a
    . by_cases out : List.Mem i b
      . exact h.2.2 i (.inr out)
      . rw [h.2.1 i mem out] at hit
        contradiction
    . exact h.2.2 i (.inl mem)
  exact .intro bytes (.intro (unchanged.symm.trans hit) rfl)

theorem ChangeSet.thenStep (first : ChangeSet a b xs s t) (last : ChangeSet b c ys t u)
    (left : List.Subset b a) (right : List.Subset c b) : ChangeSet a c (xs ++ ys) s u := by
  refine .mk last.live ?_ ?_ ?_
  . intro i mem gone
    by_cases mid : List.Mem i b
    . exact last.gone i mid gone
    . rw [last.same i (.inl mid)]
      exact first.gone i mem mid
  . intro i kept
    cases kept with
    | inl absent =>
      rw [last.same i (.inl (fun m => absent (left m))),first.same i (.inl absent)]
    | inr h =>
      have both := h.2
      simp only [List.any_append,Bool.or_eq_false_iff] at both
      rw [last.same i (.inr (.intro h.1 both.2)),first.same i (.inr (.intro (right h.1) both.1))]
  . intro i bytes hit
    let .intro mid (.intro now len) := last.sizes _ _ hit
    let .intro old (.intro before size) := first.sizes _ _ now
    exact .intro old (.intro before (size.trans len))

theorem Updates.append (first : Updates a xs b) (last : Updates b ys c)
    (left : List.Subset b a) (right : List.Subset c b) : Updates a (xs ++ ys) c := by
  intro limit start owns sizes
  unfold Fits at sizes
  rw [List.all_append,Bool.and_eq_true_iff] at sizes
  let .intro someFirst allFirst := first limit start owns sizes.1
  constructor
  . intro src
    let .intro mid run := someFirst src
    have d := allFirst mid (Pool.plain run)
    let .intro final tail := (last limit mid d.live (d.fits sizes.2)).1 src
    exact .intro final (joinPath run tail)
  . intro final run
    let .intro mid (.intro path tail) := splitPath xs ys run
    have d := allFirst mid path
    exact d.thenStep ((last limit mid d.live (d.fits sizes.2)).2 _ tail) left right

theorem Updates.read {i n : Nat} {r : Int64} (fd : Int32)
    (member : List.Mem i a) (id : i < 2^63) (small : n < 2^63) (pos : 0 < n)
    (count : r.toInt.toNat <= n) (status : Status r.toInt.toNat r) :
    Updates a [input fd i n r] a := by
  intro limit start owns sizes
  let .intro old found := owns _ member
  have positive := (Memory.issued found).1
  have size : n <= old.length := by
    change [input fd i n r].all (sized (layout start.heap)) = true at sizes
    simp only [List.all_cons,List.all_nil,Bool.and_true,input,sized,
      Int64.toInt_ofNat_of_lt id,Int64.toInt_ofNat_of_lt small,Int.toNat_natCast,
      ite_eq_right (Nat.ne_of_gt positive),lengthAt _ _ positive,found,Option.map_some] at sizes
    exact of_decide_eq_true sizes
  constructor
  . intro src
    let .intro t step := Pool.deliver (s := start) (limit := limit) (r := r) src fd id small pos
      (.intro old (.intro found size)) count status
    exact .intro t (.cons step (.nil _))
  . intro final path
    cases path with
    | @cons _ _ mid _ _ step rest =>
      cases rest
      let .intro bs (.intro log (.intro wrote _)) := step.read id small
      let .intro data (.intro dst (.intro before (.intro after (.intro _ (.intro len
        (.intro _ unchanged)))))) := write_safe wrote
      refine .mk ?_ (fun _ m absent => False.elim (absent m)) ?_ ?_
      . intro j m
        by_cases eq : i = j
        . subst j
          exact .intro dst after
        . rw [unchanged j eq]
          exact owns j m
      . intro j kept
        by_cases eq : i = j
        . subst j
          have no : [input fd i n r].any (modifies i) = false :=
            kept.elim (fun h => False.elim (h member)) And.right
          simp only [List.any_cons,List.any_nil,Bool.or_false,input,modifies,
            Int64.toInt_ofNat_of_lt id,Int.toNat_natCast,beq_self_eq_true,Bool.true_and] at no
          let .intro payload (.intro src (.intro _ (.intro _ (.intro sizeEq
            (.intro _ (.intro _ (.intro _ (.intro live (.intro result _))))))))) := Pool.effect step id small
          have z : r.toInt.toNat = 0 := by
            have zero := of_decide_eq_false no
            omega
          have empty := List.length_eq_zero_iff.mp (sizeEq.trans z)
          rw [result,live,empty]
          simp [splice,initialized]
        . exact unchanged j eq
      . intro j bytes hit
        by_cases eq : i = j
        . subst j
          have equal := Option.some.inj (after.symm.trans hit)
          exact .intro data (.intro before (by rw [<- equal,len]))
        . rw [unchanged j eq] at hit
          exact .intro bytes (.intro hit rfl)

def Quiet (cs : Calls) := cs.all (fun c => c.op != .read) = true

structure Footprint (a : Handles) (cs : Calls) (b : Handles) : Prop where
  unchanged : Quiet cs -> Frame a cs b
  effect : Updates a cs b
  subset : List.Subset b a

open Symbolic.Resource (memory)

def Checked (pre : Slots) (ts : Schedule) (post : Slots) :=
  forall a, Legal (ids a pre) ->
    Footprint (ids a pre) ((instantiate a ts).filter memory) (ids a post)

private def staticEffect (post pre : Slots) (ts : Schedule) : Except String (PLift (Checked pre ts post)) := do
  let .up f <- checkFrame post pre ts
  if ok : supported ts /\ post.all pre.contains = true then
    return .up (by
      intro arg legal
      have quiet : Quiet ((instantiate arg ts).filter memory) := by
        rw [projection arg ts ok.1]
        unfold Quiet
        apply List.all_eq_true.mpr
        intro c m
        let .intro i (.intro _ eq) := List.mem_map.mp m
        subst c
        rfl
      refine .mk (fun _ => f arg legal) (.pure (f arg legal) quiet) ?_
      intro i m
      let .intro x (.intro mem eq) := List.mem_map.mp m
      exact List.mem_map.mpr (.intro x (.intro (List.contains_iff_mem.mp
        (List.all_eq_true.mp ok.2 _ mem)) eq)))
  throw "unexpected returned helper handle"

def checkEffects (post pre : Slots) : (ts : Schedule) -> Except String (PLift (Checked pre ts post))
  | .read fd x n r :: ts => do
    if h : Membership.mem pre x /\ 0 < n /\ n < 2^63 /\ r.toInt.toNat <= n /\
        (r = Int64.ofNat r.toInt.toNat \/ r.toInt.toNat = 0 /\ r = -1) then
      let .up next <- checkEffects post pre ts
      return .up (by
        intro arg legal
        have hit : List.Mem (x.read arg) (ids arg pre) :=
          List.mem_map_of_mem (f := Slot.read arg) h.1
        have bound := of_decide_eq_true
          (Bool.and_eq_true_iff.mp (List.all_eq_true.mp legal.2 _ hit)).2
        let .intro _ (.intro pos (.intro small (.intro count status))) := h
        have tail := next arg legal
        refine .mk (by intro q; contradiction) ?_ tail.subset
        exact (Updates.read fd hit bound small pos count status).append
          tail.effect (List.Subset.refl _) tail.subset)
    throw "helper streamRead needs an owned handle, positive request size and valid reply"
  | ts => staticEffect post pre ts

end Gnosis.Verifier.Stream.Helpers
