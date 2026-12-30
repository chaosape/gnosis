import Verifier.StreamGuarantee

/-! A borrowing writer in the current stream model. The caller owns
the allocation and its input descriptor. Only the writer reports a
failed output. Its cursor is private, including on an early exit. -/
namespace Gnosis.Verifier.Stream.Copy.Writer
open Gnosis.Language
open Gnosis.Libraries.Memory

def after (z : Frame) (fd : Int32) (n : Int64) (pending : Data) (cursor : Nat) : EvalEnv :=
  if pending = [] then z.writing fd n cursor 0
  else z.abort.writing fd n cursor 0 false

def Writes (cs tail : Calls) (pending : Data) : Prop :=
  exists writes : Calls, (forall c, List.Mem c writes -> c.op = .write) /\
    cs = writes ++ (if pending = [] then tail else report 0 :: tail)

structure Effect (p : Program) (block : Stmt) (cap : Nat)
    (bs : Data) (cs tail : Calls) (out pending : Data) : Prop where
  balance : out ++ pending = bs
  events : Writes cs tail pending
  control : forall (z : Frame) (fd : Int32), z.cap = cap -> exists cursor, Iterates p writeCond block
    (z.writing fd (Int64.ofNat bs.length) 0 (Int64.ofNat bs.length)) cs
    (after z fd (Int64.ofNat bs.length) pending cursor) tail
  borrow : forall h, read h base bs.length = some bs -> forall a b,
    Path cap Authorized cs h a b tail h a (b ++ out)

/-- The client supplies a readable slice to use the resource guarantee.
The evaluator and the byte accounting refer to the same reply sequence. -/
def Contract (p : Program) (block : Stmt) : Prop :=
  forall {cap : Nat} {bs : Data} {cs tail out pending}, bs.length <= cap -> cap < 2^63 ->
    Protocol.Drains 0 bs cs tail out pending -> Effect p block cap bs cs tail out pending

variable {p : Program} {d : Strategy} {off : Nat} {bs out pending : Data} {cs tail : Calls}

theorem accounting (h : Protocol.Drains off bs cs tail out pending) :
    out ++ pending = bs /\ Writes cs tail pending := by
  induction h using Protocol.drainInduction with
  | done => exact .intro rfl (.intro [] (.intro (by intro _ m; cases m) rfl))
  | @stop off bs tail r pos bad =>
    refine .intro rfl (.intro [send off bs.length r] (.intro ?_ ?_))
    . intro _ m
      cases m with
      | head => rfl
      | tail _ m => cases m
    . rw [ite_eq_right (show Not (bs = []) by intro e; simp [e] at pos)]
      rfl
  | @step off k bs cs tail out pending pos le _ ih =>
    let .intro eq (.intro ws (.intro writes events)) := ih
    refine .intro ?_ (.intro (send off bs.length (Int64.ofNat k) :: ws) (.intro ?_ ?_))
    . rw [List.append_assoc, eq, List.take_append_drop]
    . intro _ m
      cases m with
      | head => rfl
      | tail _ m => exact writes _ m
    . rw [events, List.cons_append]

private theorem iterates (ok : d.Laws p) (w : WriteInduction.Params)
    (h : Protocol.Drains off bs cs tail out pending)
    (bound : off + bs.length < 2^63) (inv : d.invariant w.n off bs.length) :
    exists cursor, Iterates p writeCond d.block
      (w.frame.writing w.fd w.n (d.cursor off) (Int64.ofNat bs.length)) cs
      (after w.frame w.fd w.n pending cursor) tail := by
  induction h using Protocol.drainInduction with
  | done off tail => exact .intro (d.cursor off) (Iterates.done (pendingTest rfl))
  | @stop off bs tail r pos bad =>
    refine .intro (d.cursor off) ?_
    rw [after, ite_eq_right (show Not (bs = []) by intro e; simp [e] at pos)]
    exact Iterates.step (pendingTest (decide_eq_true (positive pos (by omega))))
      (ok.blocked (w := w) bad bound inv) (Iterates.done (pendingTest rfl))
  | @step off k bs cs tail out pending pos le _ ih =>
    let .intro step next := ok.positive (w := w) (cs := cs) pos le bound inv
    let .intro cursor rest := ih (by rw [List.length_drop]; omega) next
    exact .intro cursor (Iterates.step (pendingTest (decide_eq_true
      (positive (by omega) (by omega)))) step rest)

theorem provider (ok : d.Laws p) : Contract p d.block := by
  intro cap bs cs tail out pending len bound drain
  let .intro balance events := accounting drain
  refine .mk balance events ?_ (fun _ hit => drain.path authorize (by omega) hit)
  intro z fd _
  have run := iterates ok (.mk z fd (Int64.ofNat bs.length)) drain (by omega) (ok.init _)
  rw [ok.zero] at run
  exact run

theorem Effect.execution {block : Stmt} {cap : Nat}
    (e : Effect p block cap bs cs tail out pending) (z : Frame) (fd : Int32) (eq : z.cap = cap) :
    exists cursor, Evaluates p (loop writeCond block)
      (z.writing fd (Int64.ofNat bs.length) 0 (Int64.ofNat bs.length)) cs
      (.continued (after z fd (Int64.ofNat bs.length) pending cursor)) tail := by
  let .intro cursor it := e.control z fd eq
  exact .intro cursor it.runs.sound

end Gnosis.Verifier.Stream.Copy.Writer
