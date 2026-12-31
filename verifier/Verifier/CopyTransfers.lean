import Libraries.Memory.Buffered
import Verifier.TransferReplay
import Verifier.StreamGuarantee

/-! Replay the copy protocol on concrete buffer states. Descriptor
ownership is checked on the identical, unfiltered call sequence. -/
namespace Gnosis.Verifier.Stream.Copy.Buffer
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory (lookup initialized read_exact write_safe)
open Gnosis.Libraries.Memory.Channel (view)
open Gnosis.Libraries.Memory.Channel.Access (Slice)
open Statement.IO

def Control (e : StreamCall) :=
  (exists i fd, e = openFile i fd) \/ (exists fd r, e = closeFile fd r) \/
    (exists i, e = report i)

def Action (limit : Nat) (s : Device) (e : StreamCall) (t : Device) :=
  Statement.IO.Step limit s e t \/ (t = s /\ Control e)

theorem agreement (limit : Nat) :
    Statement.Agreement (Libraries.Memory.Buffered.theory limit) Libraries.Memory.Buffered.stepSlot Libraries.Memory.Channel.code (Action limit) where
  injective := Libraries.Memory.Channel.code_inj
  transition := by
    intro s e t
    have steps := (Statement.IO.agreement limit).transition s e t
    rw [Effects.packet] at steps
    rw [Effects.packet, Libraries.Memory.Buffered.exact, steps]
    have op (i fd : Int32) : Libraries.Memory.Buffered.call 2 i fd = Primitive.call (openFile i fd) := rfl
    have cl (fd r : Int32) : Libraries.Memory.Buffered.call 5 fd r = Primitive.call (closeFile fd r) := rfl
    have diag (i : Int32) : Libraries.Memory.Buffered.diagnostic i = Primitive.call (report i) := rfl
    have inj (x : StreamCall) : Primitive.call e = Primitive.call x <-> e = x :=
      .intro Primitive.call_injective (congrArg _)
    simp only [op, cl, diag, inj, Action, Control, and_or_left, exists_or, <- and_assoc, exists_and_right, exists_eq_right]

variable {cap off : Nat} {i fd : Int32} {s t : Device} {cs tail : Calls} {bs out pending : Data}
  {r : Result}

/-- The abstract session permits arbitrary negative write errors.
The POSIX adapter and SL buffer API use the specific failure value -1. -/
def Canonical (cs : Calls) :=
  forall off n r, Membership.mem cs (send off n r) -> r <= 0 -> Status 0 r

theorem Canonical.skip {e : StreamCall} (h : Canonical (e :: cs)) : Canonical cs :=
  fun off n r hit => h off n r (.tail _ hit)

structure Segment (cap : Nat) (s : Device) (cs tail : Calls) (xs ys : Data) (t : Device) : Prop where
  path : exists used, cs = used ++ tail /\ Api.Path (Action cap) s used t
  live : Ready t 1 cap
  size : t.heap.length = s.heap.length
  reads : received t.history = received s.history ++ xs
  writes : accepted t.history = accepted s.history ++ ys

theorem Segment.remaining {xs ys} (a : Segment cap s cs tail xs ys t) (h : Canonical cs) :
    Canonical tail := by
  let .intro used (.intro eq _) := a.path
  subst cs
  exact fun off n r hit => h off n r (List.mem_append_right used hit)

theorem Segment.join {mid xs ys zs ws u} (a : Segment cap s cs mid xs ys t)
    (b : Segment cap t mid tail zs ws u) : Segment cap s cs tail (xs ++ zs) (ys ++ ws) u := by
  let .intro es (.intro eq p) := a.path
  let .intro ds (.intro val q) := b.path
  refine .mk (.intro (es ++ ds) (.intro (by rw [eq, val, List.append_assoc]) ?_)) b.live
    (b.size.trans a.size) (by rw [b.reads, a.reads, List.append_assoc])
    (by rw [b.writes, a.writes, List.append_assoc])
  exact joinPath p q

theorem empty (live : Ready s 1 cap) (cs : Calls) : Segment cap s cs cs [] [] s :=
  .mk (.intro [] (.intro rfl (.nil _))) live rfl (List.append_nil _).symm (List.append_nil _).symm

theorem Segment.control {e xs ys} (a : Segment cap s cs tail xs ys t) (event : Control e) :
    Segment cap s (e :: cs) tail xs ys t := by
  let .intro es (.intro eq path) := a.path
  exact .mk (.intro (e :: es) (.intro (by rw [eq]; rfl)
    (.cons (.inr (.intro rfl event)) path))) a.live a.size a.reads a.writes

private theorem advance {k : Nat} (hit : Slice s 1 off bs.length bs) (le : k <= bs.length) :
    Slice {s with history := .accepted 1 1 (bs.take k) :: s.history}
      1 (off+k) (bs.drop k).length (bs.drop k) := by
  let .intro old (.intro live (.intro bound val)) := read_exact.mp hit.2.2
  change off + bs.length <= old.length at bound
  have valid := hit.1
  rw [Slice, List.length_drop]
  refine .intro (by simp only [view]; omega) (.intro ?_ (read_exact.mpr
    (.intro old (.intro live (.intro (by change off+k+(bs.length-k) <= old.length; omega) ?_)))))
  . simpa only [view, List.drop_take, List.drop_drop] using congrArg (List.drop k) hit.2.1
  . simpa only [initialized, List.drop_take, List.drop_drop, List.map_drop] using
      congrArg (List.drop k) val

private theorem drain (d : Drain off bs cs tail out pending) (small : cap < 2^63)
    (live : Ready s 1 cap) (codes : Not (pending = []) -> Canonical cs) (bound : off + bs.length <= cap)
    (hit : Slice s 1 off bs.length bs) : exists t, Segment cap s cs tail [] out t := by
  induction d generalizing s with
  | done => exact .intro s (empty live _)
  | @stop off bs tail r pos bad =>
    have status := codes (by intro eq; subst bs; contradiction) off bs.length r (.head _) bad
    have step := Statement.IO.Step.send (limit := cap) (fd := 1) (by decide)
      (by omega) (by omega) pos (Nat.zero_le _) status hit
    exact .intro _ (.mk (.intro [send off bs.length r, report 0] (.intro rfl
      (.cons (.inl step) (.cons (.inr (.intro rfl (.inr (.inr (.intro _ rfl))))) (.nil _)))))
      live rfl (List.append_nil _).symm rfl)
  | @step off k bs cs tail out pending pos le _ ih =>
    have step := Statement.IO.Step.send (limit := cap) (fd := 1) (by decide)
      (by omega) (by omega) (by omega) le (.inl rfl) hit
    let .intro t later := ih (s := {s with history := .accepted 1 1 (bs.take k) :: s.history})
      live (fun h => (codes h).skip) (by rw [List.length_drop]; omega) (advance hit le)
    let .intro used (.intro eq trace) := later.path
    refine .intro t (.mk (.intro (_ :: used) (.intro (by rw [eq]; rfl)
      (.cons (.inl step) trace))) later.live later.size later.reads ?_)
    rw [later.writes, accepted, List.append_assoc]

private theorem chunk (live : Ready s 1 cap) (small : cap < 2^63) (pos : 0 < cap)
    (fd : Int32) (bs : Data) (fits : bs.length <= cap) {code : Int64} (ok : Status bs.length code)
    (cs : Calls) :
    exists t, Segment cap s (receive cap fd code :: cs) cs bs [] t /\ Slice t 1 0 bs.length bs := by
  let .intro t (.intro step (.intro ready (.intro size log))) := live.fill (limit := cap) (by decide) small pos fd bs fits ok
  have stored := (step.read (by decide) small)
  let .intro xs (.intro eq (.intro written _)) := stored
  rw [log] at eq
  cases eq
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro loaded _)))))) := write_safe written
  exact .intro t (.intro (.mk (.intro [_] (.intro rfl (.cons (.inl step) (.nil _)))) ready size
    (by simp [log, received]) (by simp [log, accepted]))
    (.intro (by simp [log, view]) (.intro (by simp [log, view]) loaded)))

private theorem diagnostic (i : Int32) : Control (report i) := .inr (.inr (.intro i rfl))

theorem reads (h : Reads cap i fd cs tail r) (pos : 0 < cap) (small : cap < 2^63)
    (live : Ready s 1 cap) (codes : r.stopped = true -> Canonical cs) :
    exists t, Segment cap s cs tail r.received r.accepted t := by
  induction h generalizing s with
  | eof tail =>
    let .intro t (.intro path _) := chunk live small pos fd [] (Nat.zero_le _) (code := 0) (.inl rfl) tail
    exact .intro t path
  | error tail =>
    let .intro t (.intro path _) := chunk live small pos fd [] (Nat.zero_le _) (code := -1)
      (.inr (.intro rfl rfl)) (report i :: tail)
    have last := (empty path.live tail).control (diagnostic i)
    exact .intro t (path.join last)
  | @abort bs cs tail out pending _ fits _ d =>
    let .intro t (.intro path hit) := chunk live small pos fd bs fits (.inl rfl) cs
    let .intro u sent := drain d small path.live (fun _ => (codes rfl).skip) (by simpa using fits) hit
    exact .intro u (by simpa using path.join sent)
  | @more bs cs mid tail out r _ fits d _ ih =>
    let .intro t (.intro path hit) := chunk live small pos fd bs fits (.inl rfl) cs
    let .intro u sent := drain d small path.live (fun bad => False.elim (bad rfl)) (by simpa using fits) hit
    let .intro w later := ih sent.live (fun eq => sent.remaining (codes eq).skip)
    exact .intro w (by simpa [Result.push] using path.join (sent.join later))

private theorem source (h : Input cap off cs tail r) (pos : 0 < cap) (small : cap < 2^63)
    (live : Ready s 1 cap) (codes : r.stopped = true -> Canonical cs) :
    exists t, Segment cap s cs tail r.received r.accepted t := by
  cases h with
  | stdin h => exact reads h pos small live codes
  | missing _ _ =>
    exact .intro _ (((empty live tail).control (diagnostic (Int32.ofNat off))).control (.inl (.intro _ (.intro _ rfl))))
  | @file _ _ _ _ fd _ _ h =>
    let .intro t path := reads h pos small live (fun eq => (codes eq).skip)
    have close : Control (closeFile fd 0) := .inr (.inl (.intro _ (.intro _ rfl)))
    have last := (empty path.live tail).control close
    exact .intro t (by simpa using
      (path.join last).control (e := openFile (Int32.ofNat off) fd) (.inl (.intro _ (.intro _ rfl))))
  | @closeError _ _ _ _ fd _ _ h =>
    let .intro t path := reads h pos small live (fun eq => (codes eq).skip)
    have close : Control (closeFile fd (-1)) := .inr (.inl (.intro _ (.intro _ rfl)))
    have last := ((empty path.live tail).control (diagnostic (Int32.ofNat off))).control close
    exact .intro t (by simpa [Result.fault] using
      (path.join last).control (e := openFile (Int32.ofNat off) fd) (.inl (.intro _ (.intro _ rfl))))

theorem inputs {n : Nat} (h : Inputs cap off n cs tail r) (pos : 0 < cap) (small : cap < 2^63)
    (live : Ready s 1 cap) (codes : r.stopped = true -> Canonical cs) :
    exists t, Segment cap s cs tail r.received r.accepted t := by
  induction h generalizing s with
  | done => exact .intro _ (empty live _)
  | stop one _ => exact source one pos small live codes
  | next one more _ ih =>
    let .intro t first := source one pos small live (by simp [more])
    let .intro u later := ih first.live (fun eq => first.remaining (codes eq))
    exact .intro u (first.join later)

private theorem allocateStep (pos : 0 < cap) (small : cap < 2^63) :
    Action cap {} (allocate cap 1) {heap := [some (List.replicate cap none)]} := by
  refine .inl (.buffer (.alloc small (id := 1) (by decide) pos
    ((Language.Memory.transition_iff .rfl .rfl).mpr ?_)))
  simp [Memory.Allocator.perform, Memory.malloc, Memory.issue, Memory.next,
    Memory.Allocator.allocated]

private theorem releaseStep (live : Ready s 1 cap) (size : s.heap.length = 1) :
    Action cap s release {s with heap := [none]} := by
  let .intro old (.intro hit _) := live
  have heap : s.heap = [some old] := by
    let .intro x eq := List.length_eq_one_iff.mp size
    rw [eq] at hit
    simp [lookup] at hit
    rw [eq, hit]
  refine .inl (.buffer (.free (id := 1) (by decide)
    ((Language.Memory.transition_iff .rfl .rfl).mpr ?_)))
  rw [heap]
  rfl

def Finished (cap : Nat) (cs : Calls) (r : Result) (t : Device) :=
  Api.Path (Action cap) {} cs t /\ (t.heap = [] \/ t.heap = [none]) /\
    received t.history = r.received /\ accepted t.history = r.accepted

private theorem allocated {n : Nat} (h : Inputs cap off n cs [release] r)
    (pos : 0 < cap) (small : cap < 2^63) (codes : r.stopped = true -> Canonical cs) :
    exists t, Finished cap (allocate cap 1 :: cs) r t := by
  let s : Device := {heap := [some (List.replicate cap none)]}
  have live : Ready s 1 cap := .intro _ (.intro rfl (by simp))
  let .intro t segment := inputs h pos small live codes
  let .intro used (.intro eq path) := segment.path
  subst cs
  refine .intro {t with heap := [none]} (.intro (.cons (allocateStep pos small) ?_)
    (.intro (.inr rfl) (.intro segment.reads segment.writes)))
  have last := releaseStep segment.live segment.size
  exact joinPath path (.cons last (.nil _))

theorem replay {n : Nat} (h : Session cap n cs r) (pos : 0 < cap) (small : cap < 2^63)
    (codes : r.stopped = true -> Canonical cs) : exists t, Finished cap cs r t := by
  cases h with
  | noMemory =>
    exact .intro {} (.intro (.cons (.inl (.buffer (.refused .rfl .rfl)))
      (.cons (.inr (.intro rfl (diagnostic _))) (.nil _))) (.intro (.inl rfl) (.intro rfl rfl)))
  | stdin _ trace | files _ trace => exact allocated trace pos small (fun eq => (codes eq).skip)

def Runs (cap : Nat) (s t : Device) :=
  Statement.WithEffects (Libraries.Memory.Buffered.theory cap) Libraries.Memory.Buffered.stepSlot
    (Libraries.Memory.Channel.code s) (Libraries.Memory.Channel.code t)

def OwnedAction (cap : Nat) (s : Device) (e : StreamCall) (t : Device) :=
  Owned cap s e t \/ (t = s /\ Control e)

theorem exact (cap : Nat) (s t : Device) (ty : Ty) (a : Stmt) (env : EvalEnv)
    (cs : Calls) (z : EvalResult) (rest : Calls) :
    Runs cap s t ty a env cs z rest <->
      Statement.Finishes ty a env cs z rest /\
      exists used, cs = used ++ rest /\ Api.Path (OwnedAction cap) s used t := by
  have eq : Action cap = OwnedAction cap := by
    funext x e y
    exact propext (or_congr owned Iff.rfl)
  rw [Runs, (agreement cap).exact, eq]

/-- One call sequence determines both checks. The statement and buffer
clauses run in one SL query. The descriptor query projects these same
calls. Only a retired slot or the original empty heap may remain. -/
structure Checked (p : Program) (cap n : Nat) (cs : Calls) (r : Result) (t : Device) : Prop where
  descriptors : Descriptors cs
  execution : exists fn, lookupFunction p p.entry = some fn /\ fn.params.length = 1 /\
    Runs cap {} t fn.result fn.body (Statement.parameters fn [.i32 (Int32.ofNat n)])
      cs (.returned (.i32 (status r.failed))) []
  released : t.heap = [] \/ t.heap = [none]
  input : received t.history = r.received
  output : accepted t.history = r.accepted
  balance : accepted t.history ++ r.pending = received t.history
  success : r.failed = false -> accepted t.history = received t.history

end Gnosis.Verifier.Stream.Copy.Buffer

namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

variable {p : Program} {contract : Specification} {cs : Calls} {r : Result} {cap n : Nat}

/-- The copy result and linked execution refer to exactly the same
program, argument count, requests, replies and transferred bytes. -/
theorem Copied.transfers (ok : Copied p cap n cs r) (pos : 0 < cap) (small : cap < 2^63)
    (codes : r.stopped = true -> Buffer.Canonical cs) :
    exists t, Buffer.Checked p cap n cs r t := by
  let .intro t (.intro steps (.intro closed (.intro input output))) := Buffer.replay ok.protocol.claim pos small codes
  let .intro fn (.intro found (.intro arity run)) := ok.statement
  refine .intro t (.mk ok.descriptors (.intro fn (.intro found (.intro arity
    ((Buffer.agreement cap).exact .. |>.mpr (.intro run (.intro cs
      (.intro (List.append_nil _).symm steps))))))) closed input output ?_ ?_)
  . rw [input, output, ok.balance]
  . intro good
    rw [input, output, ok.success good]

theorem VerifiedContract.transfers (v : VerifiedContract p contract) (bound : n < contract.limit)
    (path : Session contract.capacity n cs r) (codes : r.stopped = true -> Buffer.Canonical cs) :
    exists t, Buffer.Checked p contract.capacity n cs r t :=
  (v.copy bound path).transfers v.safeSizes.1 v.safeSizes.2.1 codes

/-- No restriction on the bytes, file boundaries or number of short
writes in a successful session. Every finite stdin is realizable. -/
theorem VerifiedContract.stdinTransfers (v : VerifiedContract p contract) (xs : Data) :
    exists cs t, Session contract.capacity 0 cs (copied xs) /\
      Buffer.Checked p contract.capacity 0 cs (copied xs) t := by
  let .intro cs path := Protocol.stdin v.safeSizes.1 xs
  let .intro t checked := v.transfers v.safeSizes.2.2.1 path.claim (by simp [copied])
  exact .intro cs (.intro t (.intro path.claim checked))

theorem VerifiedContract.fileTransfers (v : VerifiedContract p contract) (files : List Data)
    (nonempty : 0 < files.length) (count : files.length < contract.limit) :
    exists cs t, Session contract.capacity files.length cs (copied files.flatten) /\
      Buffer.Checked p contract.capacity files.length cs (copied files.flatten) t := by
  let .intro cs path := Protocol.files v.safeSizes.1 files nonempty
  let .intro t checked := v.transfers count path.claim (by simp [copied])
  exact .intro cs (.intro t (.intro path.claim checked))

end Gnosis.Verifier.Stream.Copy
