import Verifier.SymbolicEffects

/-! A helper receives a finite set of live identities. Its memory
projection can release any subset. All other heap entries retain
their exact bytes. The caller need not describe them to the helper. -/
namespace Gnosis.Verifier.Stream.Helpers
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO
open Statement.Buffers (release request)
open Symbolic.Resource (memory)

abbrev Handles := List Nat

def Owns (s : Device) (ids : Handles) :=
  forall i, List.Mem i ids -> exists old, lookup s.heap i = some old

def Delta (pre post : Handles) (s t : Device) :=
  Owns t post /\
  (forall i, List.Mem i pre -> Not (List.Mem i post) -> lookup t.heap i = none) /\
  forall i, (Not (List.Mem i pre) \/ List.Mem i post) -> lookup t.heap i = lookup s.heap i

def Frame (pre : Handles) (cs : Calls) (post : Handles) :=
  forall limit (s : Device), Owns s pre ->
    (exists t, Api.Path (Statement.IO.Step limit) s cs t) /\
    forall t, Api.Path (Statement.IO.Step limit) s cs t -> Delta pre post s t

variable {pre post : Handles} {cs : Calls} {i limit : Nat} {s t : Device}

theorem Frame.nil (eq : pre.Perm post) : Frame pre [] post := by
  intro limit s owns
  refine .intro (.intro s (.nil _)) ?_
  intro t path
  cases path
  exact .intro (fun i m => owns i (eq.mem_iff.mpr m))
    (.intro (fun _ m ne => False.elim (ne (eq.mem_iff.mp m))) (fun _ _ => rfl))

theorem liveRelease (small : i < 2^63) (live : exists old, lookup s.heap i = some old) :
    Statement.IO.Step limit s (release (Int64.ofNat i)) {s with heap := s.heap.set (i-1) none} := by
  refine .buffer (.free small ((Language.Memory.transition_iff .rfl .rfl).mpr ?_))
  have ok : Memory.free s.heap {id := i} = some (s.heap.set (i-1) none) := free_exact.mpr (.intro rfl (.intro live (Eq.refl _)))
  simp [Allocator.perform, ok]

theorem releaseEffect (small : i < 2^63)
    (step : Statement.IO.Step limit s (release (Int64.ofNat i)) t) :
    Memory.free s.heap {id := i} = some t.heap := by
  generalize eq : release (Int64.ofNat i) = c at step
  cases step with
  | receive | observe | send => cases eq
  | buffer act =>
    cases act with
    | alloc | refused => cases eq
    | @free _ _ j hj move =>
      have h := (Language.Memory.transition_iff .rfl .rfl).mp move
      simp only [Allocator.perform, Option.map_eq_some_iff, Prod.mk.injEq, and_true,
        exists_eq_right] at h
      have ids : Int64.ofNat i = Int64.ofNat j := by simpa [release] using eq
      have e := congrArg Int64.toInt ids
      rw [Int64.toInt_ofNat_of_lt small,Int64.toInt_ofNat_of_lt hj] at e
      rw [Int.ofNat_inj.mp e]
      exact h

theorem Frame.drop (small : i < 2^63) (mem : List.Mem i pre) (unique : pre.Nodup)
    (tail : Frame (pre.erase i) cs post) :
    Frame pre (release (Int64.ofNat i) :: cs) post := by
  intro limit s owns
  have left {t : Device} (hit : Statement.IO.Step limit s (release (Int64.ofNat i)) t) :
      Owns t (pre.erase i) := by
    intro j mj
    have ne : Not (i = j) := by
      intro eq
      subst j
      exact (List.Nodup.not_mem_erase unique) mj
    rw [(Memory.retired (releaseEffect small hit)).2.2 j ne]
    exact owns _ (List.mem_of_mem_erase mj)
  constructor
  . have step := liveRelease (limit := limit) small (owns i mem)
    let .intro t h := (tail limit _ (left step)).1
    exact .intro t (.cons step h)
  . intro u path
    cases path with
    | @cons _ _ v _ _ step rest =>
      let .intro returned (.intro consumed unchanged) := (tail limit _ (left step)).2 u rest
      have first := Memory.retired (releaseEffect small step)
      refine .intro returned (.intro ?_ ?_)
      . intro j mj absent
        by_cases same : j = i
        . subst j
          simpa [Int64.toInt_ofNat_of_lt small] using Statement.IO.retired step rest
        . exact consumed j ((List.mem_erase_of_ne same).mpr mj) absent
      . intro j keep
        have ne : Not (i = j) := by
          intro eq
          subst j
          cases keep with
          | inl missing => exact missing mem
          | inr out =>
            let .intro data hit := returned i out
            have gone := Statement.IO.retired step rest
            rw [Int64.toInt_ofNat_of_lt small, Int.toNat_natCast, hit] at gone
            contradiction
        rw [unchanged j (keep.imp_left (fun missing m => missing (List.mem_of_mem_erase m)))]
        exact first.2.2 j ne

/-- The same declaration may be used with several substitutions.
Only live, distinct, representable identities may be transferred. -/
abbrev Actuals := List (Prod String Nat)

inductive Slot where
  | fixed (id : Nat)
  | param (name : String)
  deriving DecidableEq

def Slot.read (a : Actuals) : Slot -> Nat
  | .fixed i => i
  | .param k => (a.lookup k).getD 0

abbrev Slots := List Slot

def ids (a : Actuals) (xs : Slots) := xs.map (Slot.read a)

def Legal (xs : Handles) := xs.Nodup /\ xs.all (fun i => 0 < i && i < 2^63) = true

inductive Action where
  | read (fd : Int32) (x : Slot) (n : Nat) (r : Int64)
  | drop (x : Slot)
  | service (c : StreamCall)
  deriving DecidableEq

def Action.call (a : Actuals) : Action -> StreamCall
  | .read fd x n r => input fd (x.read a) n r
  | .drop x => release (.ofNat (x.read a))
  | .service c => c

abbrev Schedule := List Action

def instantiate (a : Actuals) (ts : Schedule) := ts.map (Action.call a)

def Plan (pre : Slots) (ts : Schedule) (post : Slots) :=
  forall a, Legal (ids a pre) ->
    Frame (ids a pre) ((instantiate a ts).filter memory) (ids a post)

/-- Only the permutation and the ranges of the instantiated input
identities matter. No symbolic slot can be used twice. -/
theorem Frame.sequence {released : Handles}
    (permutation : pre.Perm (released ++ post)) (valid : Legal pre) :
    Frame pre (released.map (fun id => release (.ofNat id))) post := by
  induction released generalizing pre with
  | nil => exact .nil permutation
  | cons i more ih =>
    have hit := permutation.mem_iff.mpr (List.Mem.head _)
    apply Frame.drop _ hit valid.1
    . apply ih
      . simpa using permutation.erase i
      . exact .intro (valid.1.erase i) (List.all_eq_true.mpr
          (fun _ h => List.all_eq_true.mp valid.2 _ (List.mem_of_mem_erase h)))
    . exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid.2 i hit)).2

def releases : Schedule -> Slots
  | [] => []
  | .drop x :: rest => x :: releases rest
  | .service _ :: rest | .read .. :: rest => releases rest

def supported : Schedule -> Bool
  | [] => true
  | .drop _ :: rest => supported rest
  | .read .. :: _ => false
  | .service c :: rest => !memory c && supported rest

theorem projection (a : Actuals) (ts : Schedule) (ok : supported ts) :
    (instantiate a ts).filter memory =
      (ids a (releases ts)).map (fun i => release (.ofNat i)) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read => contradiction
    | drop r =>
      change (release _ :: instantiate a xs).filter memory = _ :: _
      exact congrArg (List.cons _) (ih ok)
    | service c =>
      have h := Bool.and_eq_true_iff.mp ok
      change (c :: instantiate a xs).filter memory = _
      rw [List.filter_cons_of_neg (by simp_all)]
      exact ih h.2

def checkFrame (post pre : Slots) (ts : Schedule) :
    Except String (PLift (Plan pre ts post)) := do
  if safe : supported ts then
    if ok : pre.Perm (releases ts ++ post) then
      return .up (by
        intro a legal
        rw [projection a ts safe]
        apply Frame.sequence _ legal
        simpa only [ids,List.map_append] using ok.map (Slot.read a))
    if !(releases ts).all (fun x => pre.contains x) then
      throw "helper cannot release unowned or retired handle"
    throw "helper leaves the wrong handles"
  throw "helper needs a release-only memory projection"

end Gnosis.Verifier.Stream.Helpers
