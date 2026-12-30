import Verifier.WriterCaller
import Language.Linking

/-! Imported writer contract and proof of its caller. The caller has
no access to the writer's code shape or implementation proof. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Imported
open Gnosis.Language
open Gnosis.Libraries.Memory

def target (name : String) : Target := .mk name "buffer" "n"
def result (pending : Data) : Int32 := if pending = [] then 0 else 1

structure Effect (t : Target) (body : Stmt) (cap : Nat)
    (bs : Data) (cs tail : Calls) (out pending : Data) : Prop where
  balance : out ++ pending = bs
  events : Writes cs tail pending
  control : forall p, Runs p body (t.frame (.i64 1) (.i64 (Int64.ofNat bs.length)))
    cs (.returned (.i32 (result pending))) tail
  borrow : forall h, Gnosis.Libraries.Memory.read h base bs.length = some bs -> forall a b,
    Path cap Authorized cs h a b tail h a (b ++ out)

structure Service (t : Target) (body : Stmt) : Prop where
  scope : Fragment true body
  effect : forall {cap : Nat} {bs : Data} {cs tail out pending}, bs.length <= cap -> cap < 2^63 ->
    Protocol.Drains 0 bs cs tail out pending -> Effect t body cap bs cs tail out pending

def onReturn : Stmt :=
  .ite (.unary .i32EqZero (.var "rc")) (.discard .unit)
    (.seq (.assign "status" (.i32Lit 1))
      (.seq (.assign "reading" (.boolLit false)) (.assign "left" (.i32Lit 1))))

def invoke (t : Target) (body : Stmt) : Stmt :=
  .invoke t (.var "buffer") (.var "n") "rc" body onReturn

def readCall (t : Target) (body : Stmt) : Stmt :=
  .bind "n" (.stream .read [.var "input", .var "buffer", .var "capacity"])
    (.seq (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (.seq (.assign "reading" (.unary .i64SgtZero (.var "n")))
        (.ite (.var "reading") (invoke t body) (.discard .unit))))

variable {t : Target} {body : Stmt} {p : Program} {z : Frame} {fd : Int32}
  {cs mid tail : Calls} {bs pending out : Data} {n : Int64}

private def saved (z : Frame) (fd : Int32) (b : Bool) (n : Int64) :=
  (z.reading fd b).bind "n" (.i64 n)

private theorem resume :
    Runs p onReturn ((saved z fd true n).bind "rc" (.i32 (result pending))) tail
      (.continued ((if pending = [] then saved z fd true n else saved z.abort fd false n).bind
        "rc" (.i32 (result pending)))) tail := by
  cases pending with
  | nil =>
    apply Runs.branch (b := true) (more := tail)
    case he => exact .eq32 (y := 0) (.var rfl) rfl
    exact Runs.discard .unit
  | cons a rest =>
    apply Runs.branch (b := false) (more := tail)
    case he => exact .eq32 (y := 1) (.var rfl) rfl
    let updated := ({z with bad := true} : Frame)
    refine Runs.seq (mid := (saved updated fd true n).bind "rc" (.i32 1))
      (more := tail) (Runs.assign .i32 rfl) ?_
    exact Runs.seq (mid := (saved updated fd false n).bind "rc" (.i32 1))
      (more := tail) (Runs.assign .bool rfl) (Runs.assign .i32 rfl)

private theorem iteration {w y : Frame} {active again : Bool}
    (test : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (saved z fd true n) cs (.continued (saved w fd true n)) mid)
    (gt : decide (0 < n) = active)
    (call : Runs p (if active then invoke t body else .discard .unit)
      (saved w fd active n) mid (.continued (saved y fd again n)) tail) :
    Runs p (readCall t body) (z.reading fd true) (receive z.cap fd n :: cs)
      (.continued (y.reading fd again)) tail := by
  apply Runs.bind (v := .i64 n) (more := cs) (r := .continued (saved y fd again n))
  case he => exact .call (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))) rfl
  refine Runs.seq test (Runs.seq (mid := saved w fd active n) (more := mid) ?_ ?_)
  . exact Runs.assign (.gt64 (y := n) (.var rfl) gt) rfl
  . exact Runs.branch (b := active) (.var rfl) call

theorem positiveRead (provider : Service t body) (pos : 0 < bs.length)
    (le : bs.length <= z.cap) (bound : z.cap < 2^63)
    (drain : Protocol.Drains 0 bs cs tail out pending) :
    Runs p (readCall t body) (z.reading fd true) (receive z.cap fd (Int64.ofNat bs.length) :: cs)
      (.continued (if pending = [] then z.reading fd true else z.abort.reading fd false)) tail := by
  have gt := positive pos (by omega)
  let len := Int64.ofNat bs.length
  have test : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (saved z fd true len) cs (.continued (saved z fd true len)) cs := by
    apply Runs.branch (b := false) (more := cs)
    case he =>
      exact .lt64 (y := len) (.var rfl) (decide_eq_false (by
        unfold len; rw [Int64.lt_iff_toInt_lt] at gt; rw [Int64.lt_iff_toInt_lt]; omega))
    exact Runs.discard .unit
  have call : Runs p (invoke t body) (saved z fd true len) cs
      (.continued (if pending = [] then saved z fd true len else saved z.abort fd false len)) tail := by
    apply Runs.invoke (left := .i64 1) (right := .i64 len) (c1 := cs) (c2 := cs) (c3 := tail)
      (val := .i32 (result pending))
      (r := .continued ((if pending = [] then saved z fd true len else saved z.abort fd false len).bind
        "rc" (.i32 (result pending)))) (.var rfl) (.var rfl)
    . exact (provider.effect le bound drain).control p
    . exact resume
  split at call
  . rename_i eq
    rw [ite_eq_left eq]
    exact iteration test (decide_eq_true gt) call
  . rename_i ne
    rw [ite_eq_right ne]
    exact iteration test (decide_eq_true gt) call

theorem reader (provider : Service t body) : Reader p (readCall t body) := by
  intro z fd cs tail r h bound
  induction h using Protocol.readInduction with
  | eof tail =>
    apply Iterates.step readingTest (mid := z.reading fd false) (more := tail)
    case tail => simp [Frame.update]; exact Iterates.done readingTest
    apply iteration (w := z) (mid := tail) (n := 0) (active := false) _ rfl
    . exact Runs.discard .unit
    . exact Runs.branch (b := false) (more := tail) (.lt64 (y := 0) (.var rfl) rfl)
        (Runs.discard .unit)
  | error tail =>
    let y := {z with bad := true}
    apply Iterates.step readingTest (mid := y.reading fd false) (more := tail)
    case tail => simp [Frame.update]; exact Iterates.done readingTest
    apply iteration (w := y) (mid := tail) (n := -1) (active := false) _ rfl
    . exact Runs.discard .unit
    . apply Runs.branch (b := true) (more := report (Int32.ofNat z.i) :: tail)
      case he => exact .lt64 (y := -1) (.var rfl) rfl
      refine Runs.seq (Runs.discard (v := .unit) (rest := tail) ?_) ?_
      case refine_1 => exact .call (.cons (.var rfl) .nil) rfl
      exact Runs.assign .i32 rfl
  | @abort bs cs tail out pending pos le ne drain =>
    have step := positiveRead (p := p) (z := z) (fd := fd) provider pos le bound drain
    rw [ite_eq_right ne] at step
    refine Iterates.step readingTest step ?_
    simp only [Frame.update, Bool.or_true, ite_true]
    exact Iterates.done readingTest
  | @more bs cs mid tail out r pos le drain _ ih =>
    have step := positiveRead (p := p) (z := z) (fd := fd) provider pos le bound drain
    rw [ite_eq_left rfl] at step
    exact Iterates.step readingTest step ih

/-- Resolve the hole in the actual open entry. This equality is over
the complete source tree, including the caller continuation. -/
def entryBody (t : Target) (f : Stmt) (cap : Nat) := mainUsing (readCall t f) cap

theorem fill (t : Target) (f : Stmt) (cap : Nat) :
    Linking.fill t f (entryBody t .unresolved cap) = entryBody t f cap := by
  simp [entryBody, mainUsing, filesUsing, handleUsing, loop, acquire, finish, failInput,
    readCall, invoke, onReturn, Linking.fill]

def Entry (p : Program) (t : Target) (body : Stmt) (cap : Nat) : Prop :=
  lookupFunction p p.entry =
    some (.mk p.entry [("count", .i32)] .i32 (entryBody t body cap))

variable {cap count : Nat}

theorem Entry.link (h : Entry p t .unresolved cap) (body : Stmt) :
    Entry (Linking.link p t body) t body cap := by
  have step := Linking.lookup h t body
  rw [Linking.install, fill] at step
  exact step

theorem Entry.supported (h : Entry p t body cap) (service : Service t body) : SupportedEntry p := by
  refine .intro _ (.intro h ?_)
  have scope := service.scope
  simp [entryBody, mainUsing, filesUsing, handleUsing, loop, acquire, finish, failInput,
    readCall, invoke, onReturn, hasPath, fileCond, Fragment, StreamOnly, StreamArgs, scope]

theorem Entry.execution (h : Entry p t body cap) (service : Service t body)
    (bound : cap < 2^63) : Execution p cap :=
  fun _ _ _ small session => .intro _ (.intro h
    (Protocol.Admitted.bodyUsing (reader service) session bound small))

theorem Entry.copy (h : Entry p t body cap) (service : Service t body) (bound : cap < 2^63)
    (small : count < 2147483647) {io} (session : Protocol.Admitted cap count cs io) :
    Copied p cap count cs io := by
  have borrow : Borrows cap Authorized := fun le drain => (service.effect le bound drain).borrow
  have mem := Protocol.Admitted.memoryWith borrow session authorize
  have path := h.execution service bound count cs io small session
  exact Copied.ofUniform (h.supported service) (UniformCopy.introduce session path session.descriptors
    (Resource.travel_iff.mpr (.intro session.safe mem)) session.accounted)

theorem Entry.boundary (h : Entry p t body cap) (service : Service t body) (bound : cap < 2^63)
    (small : count < 2147483647) {es u} (run : Environment.Run cap (.start count) es u) :
    Environment.Boundary p cap count es u :=
  run.boundary bound (h.supported service) (fun a => h.copy service bound small a.proves)

end Gnosis.Verifier.Stream.Copy.Writer.Imported
