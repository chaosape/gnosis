import Verifier.StreamControl

/-! Observable output at the stream interface. The acknowledged bytes
of a failed write can be a strict prefix. A diagnostic carries the
argument index. Formatting and delivery of diagnostics are external. -/
namespace Gnosis.Verifier.Stream.OutputTrace
open Gnosis.Language

abbrev Bytes := List UInt8

def decimal (v : Int64) : Bytes :=
  let digits := (Nat.toDigits 10 v.toInt.natAbs).map (fun c => c.toNat.toUInt8)
  if v.toInt < 0 then 45 :: digits else digits

theorem decimal_nonempty (v : Int64) : Not (decimal v = []) := by
  unfold decimal
  split <;> simp [Nat.toDigits_ne_nil]

-- A positive short write commits a nonempty prefix. A zero write
-- or a terminal error stops the request. Silent retries are elided.
inductive Send : Bytes -> Int32 -> Bytes -> Prop where
  | done : Send [] 0 []
  | error {b bs} : Send (b :: bs) (-1) []
  | progress {part rest r accepted} : Not (part = []) -> Send rest r accepted ->
      Send (part ++ rest) r (part ++ accepted)

def Outcome (bytes : Bytes) (r : Int32) (accepted : Bytes) :=
  (r = 0 /\ accepted = bytes) \/
  (r = -1 /\ exists tail, Not (tail = []) /\ bytes = accepted ++ tail)

variable {bs out : Bytes} {r : Int32}

theorem Send.exact : Send bs r out <-> Outcome bs r out := by
  constructor
  . intro h
    induction h with
    | done => exact .inl (.intro rfl rfl)
    | error => exact .inr (.intro rfl (.intro _ (.intro (by simp) rfl)))
    | progress _ _ ih =>
      rcases ih with success | failure
      . exact .inl (.intro success.1 (by rw [success.2]))
      . let .intro tail (.intro pos eq) := failure.2
        exact .inr (.intro failure.1 (.intro tail (.intro pos (by rw [eq, List.append_assoc]))))
  . intro h
    rcases h with success | failure
    . rw [success.1, success.2]
      by_cases empty : bs = []
      . rw [empty]; exact .done
      simpa using Send.progress empty Send.done
    . let .intro tail (.intro pos eq) := failure.2
      rw [failure.1, eq]
      have stop : Send tail (-1) [] := by cases tail <;> first | contradiction | exact .error
      by_cases empty : out = []
      . simpa [empty] using stop
      simpa using Send.progress empty stop

inductive Request where
  | offer (fd : Int32) (payload : Bytes) (status : Int32)
  | report (index : Int32)
  deriving DecidableEq

inductive Event where
  | accepted (fd : Int32) (bytes : Bytes)
  | report (index : Int32)
  deriving DecidableEq

def request : StreamCall -> Option Request
  | .mk .putByte [.i32 fd, .i64 b] (.i32 v) => some (.offer fd [b.toInt.toNat.toUInt8] v)
  | .mk .putInt [.i32 fd, .i64 n] (.i32 v) => some (.offer fd (decimal n) v)
  | .mk .report [.i32 i] .unit => some (.report i)
  | _ => none

def Good : StreamCall -> Prop
  | .mk .putByte [.i32 _, .i64 b] (.i32 v) => 0 <= b /\ b <= 255 /\ (v = 0 \/ v = -1)
  | .mk .putInt [.i32 _, .i64 _] (.i32 v) => v = 0 \/ v = -1
  | .mk .report [.i32 _] .unit => True
  | .mk .putByte _ _ | .mk .putInt _ _ | .mk .report _ _ => False
  | _ => True

def requests (cs : Calls) := cs.filterMap request

inductive Path (relation : Bytes -> Int32 -> Bytes -> Prop) :
    List Request -> List Event -> Prop where
  | nil : Path relation [] []
  | report {index qs es} : Path relation qs es ->
      Path relation (.report index :: qs) (.report index :: es)
  | offer {fd bytes r accepted qs es} : relation bytes r accepted -> Path relation qs es ->
      Path relation (.offer fd bytes r :: qs) (.accepted fd accepted :: es)

theorem Path.exact {qs : List Request} {es : List Event} :
    Path Send qs es <-> Path Outcome qs es := by
  constructor
  . intro path
    induction path with
    | nil => exact .nil
    | report _ ih => exact .report ih
    | offer step _ ih => exact .offer (Send.exact.mp step) ih
  . intro path
    induction path with
    | nil => exact .nil
    | report _ ih => exact .report ih
    | offer step _ ih => exact .offer (Send.exact.mpr step) ih

def complete : List Request -> Option (List Event)
  | [] => some []
  | .report i :: qs => (Event.report i :: .) <$> complete qs
  | .offer fd bytes v :: qs =>
    if v = 0 then (Event.accepted fd bytes :: .) <$> complete qs else none

theorem Path.complete {qs : List Request} {es expected : List Event}
    (path : Path Send qs es) (ok : OutputTrace.complete qs = some expected) :
    es = expected := by
  induction path generalizing expected with
  | nil => cases ok; rfl
  | report _ ih =>
    simp only [OutputTrace.complete, Functor.map, Option.map_eq_some_iff] at ok
    let .intro rest (.intro h eq) := ok
    rw [<- eq, ih h]
  | offer sent _ ih =>
    rcases Send.exact.mp sent with hit | bad
    . simp only [OutputTrace.complete, hit.1, ite_true, Functor.map, Option.map_eq_some_iff] at ok
      let .intro rest (.intro h eq) := ok
      rw [<- eq, ih h, hit.2]
    . simp [OutputTrace.complete, bad.1] at ok

def Valid (cs : Calls) := forall e, List.Mem e cs -> Good e

private theorem event {e : StreamCall} (ok : Good e) {qs : List Request} {es : List Event}
    (h : Path Send qs es) : exists log, Path Send ((request e).toList ++ qs) log := by
  unfold request
  split
  . rename_i fd b v
    rcases ok.2.2 with zero | bad
    . exact .intro _ (.offer (Send.exact.mpr (.inl (.intro zero rfl))) h)
    . rw [bad]; exact .intro _ (.offer .error h)
  . rename_i fd n v
    rcases ok with zero | bad
    . exact .intro _ (.offer (Send.exact.mpr (.inl (.intro zero rfl))) h)
    . exact .intro _ (.offer (Send.exact.mpr (.inr (.intro bad
        (.intro _ (.intro (decimal_nonempty n) (show decimal n = [] ++ decimal n from rfl)))))) h)
  . exact .intro _ (.report h)
  . exact .intro _ h

theorem Valid.possible {cs : Calls} (ok : Valid cs) : exists log, Path Send (requests cs) log := by
  induction cs with
  | nil => exact .intro [] .nil
  | cons e cs ih =>
    let .intro es h := ih (fun x m => ok x (.tail _ m))
    have step := event (ok e (.head _)) h
    cases eq : request e <;> simpa [requests, List.filterMap_cons, eq] using step

def Guarantee (cs : Calls) :=
  Valid cs /\ (exists log, Path Send (requests cs) log) /\
  (forall log, Path Send (requests cs) log <-> Path Outcome (requests cs) log) /\
  forall log expected, Path Send (requests cs) log ->
    complete (requests cs) = some expected -> log = expected

theorem Valid.guarantee {cs : Calls} (valid : Valid cs) : Guarantee cs :=
  .intro valid (.intro valid.possible (.intro (fun _ => Path.exact) (fun _ _ => Path.complete)))

end Gnosis.Verifier.Stream.OutputTrace
