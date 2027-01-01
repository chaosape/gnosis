import Verifier.ControlSafety
import Verifier.BufferEffects

/-! Check every response to a request. A service may have unboundedly many
states. This checker needs finite branching only at the current request. -/
namespace Gnosis.Verifier.Stream.Statement.Finite
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object

variable {S : Type}

abbrev Moves (S : Type) := S -> StreamOp -> List Value -> List (Prod Value S)

structure Exact (moves : Moves S) (step : S -> StreamCall -> S -> Prop) : Prop where
  replies : forall s op xs v t, List.Mem (v,t) (moves s op xs) <-> step s (.mk op xs v) t
  typed : Request.Typed step

-- A conservative checker may reject a request by returning no rows.
-- Once it supplies any row, it must enumerate exactly the service replies.
structure Covers (moves : Moves S) (step : S -> StreamCall -> S -> Prop) : Prop where
  replies : forall s op xs, (moves s op xs).isEmpty = false ->
    forall v t, List.Mem (v,t) (moves s op xs) <-> step s (.mk op xs v) t
  typed : Request.Typed step

theorem Exact.covers {moves : Moves S} {step : S -> StreamCall -> S -> Prop}
    (model : Exact moves step) : Covers moves step :=
  .mk (fun s op xs _ => model.replies s op xs) model.typed

abbrev Heads (S : Type) := List (Prod (List (Prod String Value)) S)

structure Table (S : Type) where
  moves : Moves S
  allowed : S -> Bool
  heads : Heads S := []

def Table.request (d : Table S) (s : S) (op : StreamOp) (xs : List Value)
    (q : Value -> S -> Bool) :=
  let replies := d.moves s op xs
  !replies.isEmpty && replies.all (fun r => d.allowed r.2 && q r.1 r.2)

variable {d : Table S} {step : S -> StreamCall -> S -> Prop}
  {s : S} {op : StreamOp} {xs : List Value} {q : Value -> S -> Bool}

theorem request_safe (service : Covers d.moves step) (ok : d.request s op xs q = true) :
    Enabled step s op xs /\ forall v t, step s (.mk op xs v) t ->
      d.allowed t = true /\ q v t = true := by
  simp only [Table.request, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
  have same := service.replies s op xs ok.1
  refine .intro ?_ (fun v t hit => ok.2 (v,t) ((same v t).mpr hit))
  have someReply := ok.1
  cases h : d.moves s op xs with
  | nil => simp [h] at someReply
  | cons r rs => exact .intro r.1 (.intro r.2 ((same ..).mp (by rw [h]; exact .head _)))

theorem request_iff (service : Exact d.moves step) :
    d.request s op xs q = true <->
      Enabled step s op xs /\ forall v t, step s (.mk op xs v) t ->
        d.allowed t = true /\ q v t = true := by
  unfold Table.request
  simp only [Bool.and_eq_true, List.all_eq_true, <- service.replies]
  have enabled : (! (d.moves s op xs).isEmpty) = true <-> Enabled step s op xs := by
    unfold Enabled
    simp only [<- service.replies]
    cases d.moves s op xs with
    | nil => simp; intro _ _ h; cases h
    | cons pair tail =>
      cases pair
      exact .intro (fun _ => .intro _ (.intro _ (.head _))) (fun _ => rfl)
  rw [enabled]
  exact and_congr_right fun _ => .intro (fun all v t => all (v,t)) (fun all r => all r.1 r.2)

-- An independent check against the SL service, including every successor.
theorem request_sl {R : Api.Slots} {p : Api.Program R} {i : ApiEmbedding.Label R}
    {encode : S -> Data} (service : Exact d.moves step) (model : Agreement p i encode step) :
    d.request s op xs q = true <->
      ApiEmbedding.Proved (Request.possible p i (encode s) op xs) /\
      forall v t, ApiEmbedding.Proved
        (Request.atReply (Request.transition p i (encode s) op xs) v (encode t)) ->
          d.allowed t = true /\ q v t = true := by
  simp only [request_iff service, Request.possible_iff model, Request.transition_iff model]
  apply and_congr_left
  intro _
  constructor
  . rintro h
    let .intro v (.intro t hit) := h
    exact .intro v (.intro (service.typed hit) (.intro t hit))
  . rintro h
    let .intro v (.intro _ hit) := h
    exact .intro v hit

namespace Buffer
open Gnosis.Libraries.Memory
open Gnosis.Language.Memory (transition_iff)

-- The external integer is signed. Check the round trip before using a
-- magnitude. The issued identity also has to fit the result type.
private def decode (x : Int64) : Option Nat :=
  let n := x.toInt.toNat
  if n < 2^63 && Int64.ofNat n == x then some n else none

private theorem decode_ok {x : Int64} {n : Nat} :
    decode x = some n <-> n < 2^63 /\ Int64.ofNat n = x := by
  constructor
  . unfold decode
    dsimp only
    split
    . next h => intro eq; cases eq; simpa using h
    . intro eq; cases eq
  . intro h
    rw [<- h.2]
    simp [decode, Int64.toInt_ofNat_of_lt h.1, h.1]

private def allocate (limit : Nat) (h : Heap) (x : Int64) : Option (Prod Value Heap) := do
  let n <- decode x
  if 0 < n then
    let (t,addr) <- malloc limit h n
    if addr.id < 2^63 then some (.i64 (Int64.ofNat addr.id),t) else none
  else none

private def release (h : Heap) (x : Int64) : Option (Prod Value Heap) := do
  let id <- decode x
  let t <- free h {id}
  return (.unit,t)

def moves (limit : Nat) : Moves Heap
  | h, .newBuffer, [.i64 x] => (.i64 (-1),h) :: (allocate limit h x).toList
  | h, .freeBuffer, [.i64 x] => (release h x).toList
  | _, _, _ => []

variable {limit : Nat} {h t : Heap} {v : Value}

private theorem available {x : Int64} (hit : allocate limit h x = some (v,t)) :
    Buffers.Step limit h (.mk .newBuffer [.i64 x] v) t := by
  unfold allocate at hit
  cases input : decode x with
  | none => simp [input] at hit
  | some n =>
    have ok := decode_ok.mp input
    simp only [input, Option.bind_eq_bind, Option.bind_some] at hit
    split at hit
    next pos =>
      cases found : malloc limit h n with
      | none => simp [found] at hit
      | some pair =>
        cases pair with
        | mk u addr =>
          simp only [found, Option.bind_some] at hit
          split at hit
          next small =>
            cases hit
            rw [<- ok.2]
            apply Buffers.Access.alloc ok.1 small pos
            apply (transition_iff .rfl .rfl).mpr
            have zero : addr.offset = 0 := by
              unfold malloc at found
              split at found <;> cases found
              rfl
            simp [Allocator.perform, found, Allocator.allocated, <- zero]
          next => contradiction
    next => contradiction

private theorem released {x : Int64} (hit : release h x = some (v,t)) :
    Buffers.Step limit h (.mk .freeBuffer [.i64 x] v) t := by
  simp only [release, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
  let .intro id (.intro input (.intro u (.intro ok eq))) := hit
  cases eq
  rw [<- (decode_ok.mp input).2]
  exact .free (decode_ok.mp input).1 ((transition_iff .rfl .rfl).mpr (by simp [Allocator.perform, ok]))

theorem exact (limit : Nat) : Exact (moves limit) (Buffers.Step limit) where
  typed := Buffers.replyType
  replies := by
    intro h op xs v t
    constructor
    . intro hit
      change Membership.mem (moves limit h op xs) (v,t) at hit
      unfold moves at hit
      split at hit
      . rcases List.mem_cons.mp hit with eq | found
        . cases eq; exact .refused .rfl .rfl
        . exact available (by simpa using found)
      . exact released (by simpa using hit)
      . cases hit
    . intro hit
      generalize eq : StreamCall.mk op xs v = call at hit
      cases hit with
      | refused => cases eq; exact .head _
      | @alloc _ _ n id size handle pos run =>
        cases eq
        have small := decode_ok.mpr (And.intro size (Eq.refl (Int64.ofNat n)))
        have moved := (transition_iff .rfl .rfl).mp run
        simp only [Allocator.perform, Option.map_eq_some_iff] at moved
        let .intro pair (.intro success same) := moved
        cases pair
        cases same
        apply List.Mem.tail
        simp [allocate, small, pos, success, handle]
        exact .head _
      | @free _ _ id small run =>
        cases eq
        have input := decode_ok.mpr (And.intro small (Eq.refl (Int64.ofNat id)))
        have moved := (transition_iff .rfl .rfl).mp run
        simp only [Allocator.perform, Option.map_eq_some_iff] at moved
        let .intro u (.intro success eq) := moved
        cases eq
        simp [moves, release, input, success]
        exact .head _

-- An oversized allocation has only the refusal reply at the declared
-- limit, but a larger allocator may grant it. Reject the request before
-- considering its replies. No bound is needed on the number of refusals.
def checkedMoves (bound : Nat) (h : Heap) (op : StreamOp) (xs : List Value) :=
  match op, xs with
  | .newBuffer, [.i64 x] =>
    if x.toInt.toNat <= bound then moves bound h op xs else []
  | _, _ => moves bound h op xs

private theorem allocate_same {bound : Nat} {x : Int64} (size : x.toInt.toNat <= bound)
    (enough : bound <= limit) : allocate bound h x = allocate limit h x := by
  unfold allocate
  cases input : decode x with
  | none => rfl
  | some n =>
    have fits : n <= bound := by
      have eq : x.toInt.toNat = n := by
        have ok := decode_ok.mp input
        rw [<- ok.2, Int64.toInt_ofNat_of_lt ok.1]
        simp
      rw [eq] at size
      exact size
    simp [malloc, fits, Nat.le_trans fits enough]

theorem covers {bound : Nat} (enough : bound <= limit) :
    Covers (checkedMoves bound) (Buffers.Step limit) where
  typed := Buffers.replyType
  replies := by
    intro s op xs present v t
    rw [<- (exact limit).replies]
    suffices checkedMoves bound s op xs = moves limit s op xs by rw [this]
    unfold checkedMoves at *
    split
    . rename_i x
      split
      . next size => simp only [moves, allocate_same size enough]
      . next large => simp only [large, ite_false] at present; contradiction
    . next other =>
        unfold moves
        split
        . exact False.elim (other _ rfl rfl)
        all_goals rfl

theorem larger {bound : Nat} {cs : Calls} (enough : bound <= limit)
    (p : Api.Path (Buffers.Step bound) h cs t) : Api.Path (Buffers.Step limit) h cs t := by
  induction p with
  | nil => exact .nil _
  | cons a _ ih =>
    refine .cons ?_ ih
    cases a with
    | refused x y => exact .refused x y
    | free small run =>
      apply Buffers.Access.free small
      apply (transition_iff .rfl .rfl).mpr
      have ok := (transition_iff .rfl .rfl).mp run
      exact ok
    | alloc size handle pos run =>
      apply Buffers.Access.alloc size handle pos
      apply (transition_iff .rfl .rfl).mpr
      have ok := (transition_iff .rfl .rfl).mp run
      simp only [Allocator.perform, malloc] at ok
      simp only [Allocator.perform, malloc]
      split at ok
      . next fits => simpa [Nat.le_trans fits enough] using ok
      . contradiction

end Buffer
end Gnosis.Verifier.Stream.Statement.Finite
