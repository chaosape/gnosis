import Verifier.CopyProtocol
import Verifier.ReasonProof

/-! Structural induction over the observations of finite sessions.
There is no fixed invariant. The five obligations apply to any predicate
supplied by a client. Only the reduction of concrete sessions to these
cases depends on the stream protocol. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Verifier.Reason

structure Closed (P : Result -> Prop) : Prop where
  empty : P {}
  blocked : forall bs, P {received := bs, pending := bs, failed := true, stopped := true}
  emit : forall r bytes, P r -> P (r.push bytes bytes)
  fault : forall r, P r -> P r.fault
  join : forall a b, P a -> P b -> a.stopped = false -> P (a.thenDo b)

variable {P : Result -> Prop} {cs tail : Calls} {cap idx n : Nat}
  {i fd : Int32} {r : Result}

private def written (input output pending : Data) : Result :=
  {received := input, accepted := output, pending,
   failed := !pending.isEmpty, stopped := !pending.isEmpty}

private theorem Drain.induction {bs out pending : Data} (c : Closed P)
    (h : Drain idx bs cs tail out pending) : P (written bs out pending) := by
  induction h with
  | done => exact c.empty
  | @stop off bs tail r pos bad =>
    cases bs with
    | nil => cases pos
    | cons b rest => exact c.blocked (b :: rest)
  | @step off k bs cs tail out pending _ _ _ ih =>
    have step := c.emit _ (bs.take k) ih
    simp only [written, Result.push, List.take_append_drop] at step
    exact step

private theorem Reads.induction (c : Closed P) (h : Reads cap i fd cs tail r) : P r := by
  induction h with
  | eof => exact c.empty
  | error => exact c.fault _ c.empty
  | @abort bs cs tail out pending _ _ ne d =>
    have ok := d.induction c
    cases pending with
    | nil => exact False.elim (ne rfl)
    | cons => exact ok
  | more _ _ drain _ ih => exact c.join _ _ (drain.induction c) ih rfl

private theorem Input.induction (c : Closed P) (h : Input cap idx cs tail r) : P r := by
  cases h with
  | stdin reads | file _ _ reads => exact reads.induction c
  | missing => exact c.fault _ c.empty
  | closeError _ _ reads => exact c.fault _ (reads.induction c)

private theorem Inputs.induction (c : Closed P) (h : Inputs cap idx n cs tail r) : P r := by
  induction h with
  | done => exact c.empty
  | stop input _ => exact input.induction c
  | next input keep _ ih => exact c.join _ _ (input.induction c) ih keep

theorem Session.induction (c : Closed P) (h : Session cap n cs r) : P r := by
  cases h with
  | noMemory => exact c.fault _ c.empty
  | stdin _ inputs | files _ inputs => exact inputs.induction c

/-- A symbolic observation. Its fields can be filled with terms from
any of the induction cases or with arguments of a predicate definition. -/
structure View where
  received : Word
  accepted : Word
  pending : Word
  failed : Formula
  stopped : Formula

def View.vars (base : Nat) : View :=
  .mk (.var base) (.var (base+1)) (.var (base+2)) (.atom base) (.atom (base+1))

def View.substitution (s : View) : Substitution :=
  .mk (fun | 0 => s.received | 1 => s.accepted | _ => s.pending)
      (fun | 0 => s.failed | _ => s.stopped)

def Result.values (r : Result) : Assignment :=
  .mk (fun | 0 => r.received | 1 => r.accepted | _ => r.pending)
      (fun | 0 => r.failed = true | _ => r.stopped = true)

def Holds (p : Formula) (r : Result) := p.holds r.values

def View.represents (s : View) (r : Result) (v : Assignment) : Prop :=
  s.received.eval v = r.received /\ s.accepted.eval v = r.accepted /\
  s.pending.eval v = r.pending /\ (s.failed.holds v <-> r.failed = true) /\
  (s.stopped.holds v <-> r.stopped = true)

theorem View.agreement {s : View} {v : Assignment} (ok : s.represents r v)
    (p : Formula) : (p.subst s.substitution).holds v <-> Holds p r := by
  rw [Formula.subst_holds]
  have same : s.substitution.eval v = r.values := by
    let .intro a (.intro b (.intro c (.intro d e))) := ok
    unfold Substitution.eval Result.values
    congr 1
    . funext i; match i with
      | 0 => exact a
      | 1 => exact b
      | _+2 => exact c
    . funext i; cases i with
      | zero => exact propext d
      | succ => exact propext e
  rw [same]; rfl

namespace Cases

def start : View := .mk .nil .nil .nil .bot .bot
def blocked : View := .mk (.var 0) .nil (.var 0) truth truth
def prior := View.vars 0
def later := View.vars 3
def emit : View :=
  {prior with received := .append (.var 3) prior.received,
              accepted := .append (.var 3) prior.accepted}
def fault : View := {prior with failed := truth}
def join : View :=
  {later with received := .append prior.received later.received,
              accepted := .append prior.accepted later.accepted,
              failed := .disj prior.failed later.failed}

def two (a b : Result) : Assignment :=
  .mk (fun i => if i < 3 then a.values.bytes i else b.values.bytes (i-3))
      (fun i => if i < 3 then a.values.flag i else b.values.flag (i-3))

def running : Formula := .imp prior.stopped .bot

def left (p : Formula) := p.subst prior.substitution
def right (p : Formula) := p.subst later.substitution

def ih (p : Formula) : Context := [("ih", left p)]
def both (p : Formula) : Context :=
  [("prior", left p), ("later", right p), ("running", running)]

theorem streamLeft (p : Formula) (a b : Result) :
    (left p).holds (two a b) <-> Holds p a :=
  View.agreement (s := prior) (by exact .intro rfl (.intro rfl (.intro rfl (.intro .rfl .rfl)))) p

theorem streamRight (p : Formula) (a b : Result) :
    (right p).holds (two a b) <-> Holds p b :=
  View.agreement (s := later) (by exact .intro rfl (.intro rfl (.intro rfl (.intro .rfl .rfl)))) p

theorem validIH (p : Formula) (a b : Result) (ha : Holds p a) : Valid (two a b) (ih p) := by
  intro x hit
  cases List.mem_singleton.mp hit
  exact (streamLeft p a b).mpr ha

theorem validBoth (p : Formula) (a b : Result) (ha : Holds p a) (hb : Holds p b)
    (keep : a.stopped = false) : Valid (two a b) (both p) := by
  intro x hit
  cases hit with
  | head => exact (streamLeft p a b).mpr ha
  | tail _ rem => cases rem with
    | head => exact (streamRight p a b).mpr hb
    | tail _ last =>
      cases List.mem_singleton.mp last
      change a.stopped = true -> False
      simp [keep]
end Cases

structure Induction where
  empty : Evidence
  blocked : Evidence
  emit : Evidence
  fault : Evidence
  join : Evidence

open Cases in
structure Branches (p : Formula) : Prop where
  empty : Proves [] (p.subst start.substitution)
  blocked : Proves [] (p.subst Cases.blocked.substitution)
  emit : Proves (ih p) (p.subst Cases.emit.substitution)
  fault : Proves (ih p) (p.subst Cases.fault.substitution)
  join : Proves (both p) (p.subst Cases.join.substitution)

open Cases in
def Induction.check (d : Induction) (p : Formula) : Except String (PLift (Branches p)) := do
  let .up e <- (d.empty.check [] (p.subst start.substitution)).mapError (fun msg => "empty: " ++ msg)
  let .up b <- (d.blocked.check [] (p.subst Cases.blocked.substitution)).mapError (fun msg => "blocked: " ++ msg)
  let .up w <- (d.emit.check (ih p) (p.subst Cases.emit.substitution)).mapError (fun msg => "emit: " ++ msg)
  let .up f <- (d.fault.check (ih p) (p.subst Cases.fault.substitution)).mapError (fun msg => "fault: " ++ msg)
  let .up j <- (d.join.check (both p) (p.subst Cases.join.substitution)).mapError (fun msg => "join: " ++ msg)
  return .up (.mk e b w f j)

open Cases in
theorem Branches.closed {p : Formula} (checked : Branches p) : Closed (Holds p) := by
  constructor
  . have d := checked.empty.sound (Result.values {}) (by intro _ hit; cases hit)
    apply (View.agreement (s := start) (v := Result.values {}) _ p).mp d
    simp [View.represents, start, Word.eval, Formula.holds]
  . intro bs
    let v := Result.values {received := bs}
    have d := checked.blocked.sound v (by intro _ hit; cases hit)
    apply (View.agreement (s := Cases.blocked) (v := v) _ p).mp d
    simp [View.represents, Cases.blocked, Word.eval, Formula.holds, truth, v, Result.values]
  . intro a bs ha
    let b : Result := {received := bs}
    have d := checked.emit.sound _ (validIH p a b ha)
    apply (View.agreement (s := Cases.emit) (v := two a b) _ p).mp d
    exact .intro rfl (.intro rfl (.intro rfl (.intro .rfl .rfl)))
  . intro a ha
    have d := checked.fault.sound _ (validIH p a {} ha)
    apply (View.agreement (s := Cases.fault) (v := two a {}) _ p).mp d
    exact .intro rfl (.intro rfl (.intro rfl (.intro (by simp [Cases.fault, truth,
      Formula.holds, Result.fault]) .rfl)))
  . intro a b ha hb keep
    have d := checked.join.sound _ (validBoth p a b ha hb keep)
    apply (View.agreement (s := Cases.join) (v := two a b) _ p).mp d
    refine .intro rfl (.intro rfl (.intro rfl (.intro ?_ .rfl)))
    exact Bool.or_eq_true_iff.symm

end Gnosis.Verifier.Stream.Copy
