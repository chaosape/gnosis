import Verifier.OutputAgreement
import Verifier.SymbolicOutput
import Verifier.ArgumentEffects

/-! Three disjoint service projections of one statement execution. Each
call needs a destination. The projections preserve order, and all three
SL queries use data from the same trace, including the parser prefix. -/
namespace Gnosis.Verifier.Stream.ServiceTrace
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory Gnosis.Libraries.Object
open Symbolic.Resource Statement.IO
open Gnosis.Libraries.Arguments (View)

def probe (e : StreamCall) := e.op == .argByte

def Routed (cs : Calls) := forall e, List.Mem e cs ->
  memory e = true \/ probe e = true \/ (OutputTrace.request e).isSome = true

def Access (argv : View) (cs : Calls) :=
  ApiEmbedding.quoted (Effects.theory Arguments.theory Arguments.stepSlot) Effects.path
    (.fork (Arguments.code argv) (.fork (Embedded.calls (cs.filter probe))
      (.fork (Embedded.calls []) (Arguments.code argv))))

def Buffer (limit : Nat) (cs : Calls) (u : Device) :=
  ApiEmbedding.quoted (Effects.theory (Transfers.theory limit) Transfers.stepSlot) Effects.path
    (.fork (Channel.code {}) (.fork (Embedded.calls (cs.filter memory))
      (.fork (Embedded.calls []) (Channel.code u))))

def LinkedBy (route : Calls -> Prop) (argv : View) (limit : Nat) (cs : Calls) (u : Device) (d : Data) :=
  route cs /\ Access argv cs /\ Buffer limit cs u /\
    OutputTrace.Permitted (OutputTrace.requests cs) d

abbrev Linked := LinkedBy Routed

theorem access (argv : View) (cs : Calls) :
    Access argv cs <-> Statement.Argv.Checks argv (cs.filter probe) := by
  rw [Access, ApiEmbedding.quoted_iff, Api.adequate]
  change Effects.Checks _ _ _ _ _ _ <-> _
  rw [Statement.Argv.agreement.paths]
  simp [Statement.Argv.allowed]

theorem buffer (limit : Nat) (cs : Calls) (u : Device) :
    Buffer limit cs u <-> Transfer limit cs u := by
  rw [Buffer, ApiEmbedding.quoted_iff, Api.adequate]
  rfl

def CompleteBy (route : Calls -> Prop) (argv : View) (limit : Nat) (cs : Calls) (xs : List UInt8) :=
  forall pre, Statement.Argv.Checks argv pre ->
    (exists u d, LinkedBy route argv limit (pre ++ cs) u d) /\
    (forall u d, LinkedBy route argv limit (pre ++ cs) u d <->
      Transfer limit cs u /\ exists log, d = OutputTrace.encode log /\
        OutputTrace.Path OutputTrace.Send (OutputTrace.requests cs) log) /\
    forall u d, LinkedBy route argv limit (pre ++ cs) u d ->
      Clear u /\ received u.history = xs /\
      exists log, d = OutputTrace.encode log /\
        OutputTrace.Path OutputTrace.Outcome (OutputTrace.requests cs) log

abbrev Complete := CompleteBy Routed

private theorem silent {argv : View} {pre : Calls} (ok : Statement.Argv.Checks argv pre) :
    pre.filter memory = [] /\ OutputTrace.requests pre = [] := by
  induction pre with
  | nil => exact .intro rfl rfl
  | cons e pre ih =>
    let .intro i (.intro k eq) := ok _ (.head _)
    subst e
    exact ih (fun x h => ok x (.tail _ h))

theorem compose {route : Calls -> Prop} {argv : View} {limit : Nat} {cs : Calls} {xs : List UInt8}
    (joint : forall pre, Statement.Argv.Checks argv pre -> route (pre ++ cs))
    (args : forall e, List.Mem e cs -> e.op = .argByte -> Statement.Argv.Valid argv e)
    (output : OutputTrace.Guarantee cs) (used : Accounted limit cs xs) :
    CompleteBy route argv limit cs xs := by
  intro pre checked
  have all := joint pre checked
  have valid : Access argv (pre ++ cs) := by
    apply (access ..).mpr
    intro e hit
    let .intro m test := List.mem_filter.mp hit
    exact (List.mem_append.mp m).elim (checked e) (fun h => args e h (beq_iff_eq.mp test))
  let .intro mem out := silent checked
  have same (u : Device) : Transfer limit (pre ++ cs) u = Transfer limit cs u := by
    simp [Transfer, List.filter_append, mem]
  have logEq : OutputTrace.requests (pre ++ cs) = OutputTrace.requests cs := by
    unfold OutputTrace.requests at *
    rw [List.filterMap_append, out, List.nil_append]
  have exactLink (u : Device) (d : Data) : LinkedBy route argv limit (pre ++ cs) u d <->
      Transfer limit cs u /\ exists log, d = OutputTrace.encode log /\
        OutputTrace.Path OutputTrace.Send (OutputTrace.requests cs) log := by
    rw [LinkedBy, buffer, same, logEq, OutputTrace.decode]
    simp only [all, valid, true_and, OutputTrace.Path.exact]
  refine .intro ?_ (.intro exactLink ?_)
  . let .intro u (.intro run _) := used.1
    let .intro log path := output.2.1
    exact .intro u (.intro _ ((exactLink ..).mpr (.intro run (.intro log (.intro rfl path)))))
  intro u d h
  let .intro run (.intro log (.intro eq path)) := (exactLink ..).mp h
  let .intro clear bytes := used.2 u run
  exact .intro clear (.intro bytes (.intro log (.intro eq (OutputTrace.Path.exact.mp path))))

theorem complete {argv : View} {limit : Nat} {cs : Calls} {xs : List UInt8}
    (route : Routed cs)
    (args : forall e, List.Mem e cs -> e.op = .argByte -> Statement.Argv.Valid argv e)
    (output : OutputTrace.Guarantee cs) (used : Accounted limit cs xs) :
    Complete argv limit cs xs := by
  refine compose ?_ args output used
  intro pre checked
  have all : Routed (pre ++ cs) := by
    intro e hit
    rcases List.mem_append.mp hit with h | h
    . let .intro i (.intro k eq) := checked e h
      rw [eq]
      exact .inr (.inl rfl)
    exact route e h
  exact all

end Gnosis.Verifier.Stream.ServiceTrace

namespace Gnosis.Verifier.Stream.Symbolic.Resource
open Gnosis.Language ServiceTrace

private theorem initial {e : StreamCall} {cs : Calls}
    (one : memory e = true \/ probe e = true \/ (OutputTrace.request e).isSome = true)
    (tail : Routed cs) : Routed (e :: cs) := by
  intro a mem
  cases mem with
  | head => exact one
  | tail _ h => exact tail _ h

theorem Safe.routed {cap : Nat} {st : Stage} {t : Trace} (ok : Safe cap st t)
    (w : World) (block : w.segment.filter memory = w.segment) : Routed (calls w t) := by
  induction ok with
  | done => exact fun _ h => nomatch h
  | admitCall valid _ ih =>
    unfold other at valid
    split at valid
    all_goals try contradiction
    all_goals apply initial _ ih
    all_goals try first | exact .inr (.inl rfl) | exact .inr (.inr rfl)
    split at valid <;> first | exact .inr (.inr rfl) | contradiction
  | new _ ih | refuse _ ih | drop _ _ ih => exact initial (.inl rfl) ih
  | use _ ih =>
    intro e mem
    cases List.mem_append.mp mem with
    | inr h => exact ih _ h
    | inl h =>
      rw [<- block] at h
      exact .inl (List.mem_filter.mp h).2

end Gnosis.Verifier.Stream.Symbolic.Resource
