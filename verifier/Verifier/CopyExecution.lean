import Verifier.CopySessionLaws
import Verifier.StreamRefinement

/-! Source execution for every finite stream session. The conclusion
mentions the executable interpreter and its supplied program. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

variable {block : Stmt} {cap count : Nat} {cs : Calls} {r : Result} {p : Program}

private theorem allocated (client : Reader p block) {index left : Nat} (path : Protocol.Sequence cap index left cs [release] r)
    (bound : cap < 2^63) (indices : index + left < 2^31)
    (start : (count = 0 /\ index = 0 /\ left = 1) \/
      (0 < count /\ index = 1 /\ left = count)) :
    Runs p (mainUsing block cap) (initial count) (allocate cap 1 :: cs)
      (.returned (.i32 (status r.failed))) [] := by
  let .intro j iterations := Protocol.Sequence.iteratesUsing client path bound indices count false
  apply Runs.bind (v := .i64 (Int64.ofNat cap)) (more := allocate cap 1 :: cs)
    (r := .returned (.i32 (status r.failed)))
  case he => exact .i64
  apply Runs.bind (v := .i64 1) (more := cs) (r := .returned (.i32 (status r.failed)))
  case he =>
    exact .call (.cons (.var rfl) .nil) rfl
  apply Runs.slot (v := .i32 0) (more := cs) (r := .returned (.i32 (status r.failed)))
  case check => rfl
  case he => exact .i32
  apply Runs.slot (v := .i32 (Int32.ofNat count)) (more := cs) (r := .returned (.i32 (status r.failed)))
  case check => rfl
  case he => exact .var rfl
  apply Runs.slot (v := .i32 0) (more := cs) (r := .returned (.i32 (status r.failed)))
  case check => rfl
  case he => exact .i32
  apply Runs.branch (b := false) (more := cs)
  case he => exact .lt64 (y := 1) (.var rfl) rfl
  refine Runs.seq ?_ (Runs.seq iterations.runs ?_)
  case refine_1 =>
    rcases start with (eq | pos)
    case inl =>
      let .intro eq (.intro i l) := eq
      subst count index left
      apply Runs.branch (b := true) (more := cs)
      case he => exact .eq32 (y := 0) (.var rfl) rfl
      apply Runs.assign (v := .i32 1)
      case update => rfl
      exact .i32
    case inr =>
      let .intro positiveCount (.intro i l) := pos
      subst index left
      have ne : Not (Int32.ofNat count = 0) := by
        have h := pos32 positiveCount (by omega)
        intro eq
        rw [eq, Int32.lt_iff_toInt_lt] at h
        omega
      apply Runs.branch (b := false) (more := cs)
      case he =>
        exact .eq32 (y := Int32.ofNat count) (.var rfl) (beq_eq_false_iff_ne.mpr ne)
      apply Runs.assign (v := .i32 1)
      case update => rfl
      exact .i32
  refine Runs.seq (Runs.discard (v := .unit) (rest := []) ?_) ?_
  case refine_1 =>
    exact .call (.cons (.var rfl) .nil) rfl
  apply Runs.ret
  exact .var rfl

/-- Independent comparison proof using the five layer-specific eliminators. -/
theorem Protocol.Admitted.bodyUsing (client : Reader p block)
    (session : Protocol.Admitted cap count cs r)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Runs p (mainUsing block cap) (initial count) cs (.returned (.i32 (status r.failed))) [] := by
  induction session using Protocol.sessionCases with
  | noMemory =>
    apply Runs.bind (v := .i64 (Int64.ofNat cap)) (more := [allocate cap (-1), report 0])
      (r := .returned (.i32 1))
    case he => exact .i64
    apply Runs.bind (v := .i64 (-1)) (more := [report 0]) (r := .returned (.i32 1))
    case he =>
      exact .call (.cons (.var rfl) .nil) rfl
    apply Runs.slot (v := .i32 0) (more := [report 0]) (r := .returned (.i32 1))
    case check => rfl
    case he => exact .i32
    apply Runs.slot (v := .i32 (Int32.ofNat count)) (more := [report 0]) (r := .returned (.i32 1))
    case check => rfl
    case he => exact .var rfl
    apply Runs.slot (v := .i32 0) (more := [report 0]) (r := .returned (.i32 1))
    case check => rfl
    case he => exact .i32
    apply Runs.branch (b := true) (more := [report 0])
    case he => exact .lt64 (y := -1) (.var rfl) rfl
    refine Runs.seq (Runs.discard (v := .unit) (rest := []) ?_) ?_
    case refine_1 =>
      exact .call (.cons .i32 .nil) rfl
    apply Runs.ret
    exact .i32
  | stdin zero inputs =>
    exact allocated client inputs bound (by decide) (.inl (.intro zero (.intro rfl rfl)))
  | files pos inputs =>
    exact allocated client inputs bound (by omega) (.inr (.intro pos (.intro rfl rfl)))

theorem Protocol.Admitted.bodyWithClient (client : PositiveRead p block)
    (session : Protocol.Admitted cap count cs r)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Runs p (mainWith block cap) (initial count) cs (.returned (.i32 (status r.failed))) [] :=
  Protocol.Admitted.bodyUsing client.reader session bound indices

theorem Protocol.Admitted.bodyByCases (session : Protocol.Admitted cap count cs r)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Runs p (mainBody cap) (initial count) cs (.returned (.i32 (status r.failed))) [] :=
  Protocol.Admitted.bodyWithClient referenceRead session bound indices

theorem Protocol.Admitted.body (session : Protocol.Admitted cap count cs r)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Runs p (mainBody cap) (initial count) cs (.returned (.i32 (status r.failed))) [] :=
  Control.body session bound indices

theorem Session.body (session : Session cap count cs r)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Runs p (mainBody cap) (initial count) cs (.returned (.i32 (status r.failed))) [] :=
  Protocol.Admitted.body session.proves bound indices

/-- The body is read from the selected function in the typed program.
The control proof and primitive execution share a single path. -/
def EntryPath (p : Program) (count : Nat) (cs : Calls) (code : Int32) :=
  exists body, lookupFunction p p.entry =
    some (.mk p.entry [("count", .i32)] .i32 body) /\
    Runs p body (initial count) cs (.returned (.i32 code)) []

theorem EntryPath.sound {code : Int32} (path : EntryPath p count cs code) :
    Executes p count cs code := by
  let .intro body (.intro entry run) := path
  let .intro m h := run.sound
  refine .intro m ?_
  intro f hf
  have step := h f hf
  unfold executeWithFuel
  simp only [entry, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ite_false, runBind]
  unfold initial at step
  simp only [List.zip, List.zipWith, List.map, step, runPure]

theorem Protocol.Admitted.entryPath (session : Protocol.Admitted cap count cs r) {body : Stmt}
    (entry : lookupFunction p p.entry =
      some (.mk p.entry [("count", .i32)] .i32 body))
    (control : SameControl (mainBody cap) body)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    EntryPath p count cs (status r.failed) :=
  .intro body (.intro entry ((session.body bound indices).transport control))

theorem Session.entryPath (session : Session cap count cs r) {body : Stmt}
    (entry : lookupFunction p p.entry =
      some (.mk p.entry [("count", .i32)] .i32 body))
    (control : SameControl (mainBody cap) body)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    EntryPath p count cs (status r.failed) :=
  Protocol.Admitted.entryPath session.proves entry control bound indices

theorem Session.executionOfEntry (session : Session cap count cs r)
    (entry : lookupFunction p p.entry =
      some (.mk p.entry [("count", .i32)] .i32 (mainBody cap)))
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Executes p count cs (status r.failed) :=
  (session.entryPath entry rfl bound indices).sound

theorem Session.execution (session : Session cap count cs r)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Executes (program cap) count cs (status r.failed) := by
  exact session.executionOfEntry rfl bound indices

end Gnosis.Verifier.Stream.Copy
