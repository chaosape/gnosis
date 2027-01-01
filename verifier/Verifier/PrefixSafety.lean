import Verifier.StatementEffects
import Verifier.Scripted

/-! Safety of a computation at an arbitrary finite interpreter depth.
An operation must be enabled before a reply is chosen. Every allowed
reply must preserve safety, including every possible successor state.
No fixed trace, evaluation success or termination assumption is needed. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Libraries
open Primitive (Success)

inductive Limit : String -> Prop where
  | stmt : Limit "statement fuel exhausted"
  | expr : Limit "expression fuel exhausted"
  | args : Limit "argument evaluation fuel exhausted"
  | loop : Limit "loop fuel exhausted"

variable {S A B : Type} {step : S -> StreamCall -> S -> Prop}
  {inv : S -> Prop} {s t : S} {m : Eval A} {post : A -> S -> Prop}

def Enabled (step : S -> StreamCall -> S -> Prop) (s : S) (op : StreamOp)
    (args : List Value) := exists v t, step s (.mk op args v) t

/-- Finite interaction trees indexed by the actual interpreter action.
The invariant holds before each request, at a cutoff, and on return.
Operation preconditions cannot be discharged by an empty response set. -/
inductive Safe (step : S -> StreamCall -> S -> Prop) (inv : S -> Prop)
    (post : A -> S -> Prop) : S -> Eval A -> Prop where
  | done {s x} : inv s -> post x s -> Safe step inv post s (pure x)
  | limit {s msg} : inv s -> Limit msg -> Safe step inv post s (failEval msg)
  | request {s op args} {k : Value -> Eval A} :
      inv s -> Enabled step s op args ->
      (forall v t, step s (.mk op args v) t -> valueOfType op.signature.result v = true) ->
      (forall v t, step s (.mk op args v) t -> Safe step inv post t (k v)) ->
      Safe step inv post s (receive op args >>= k)

namespace Safe

theorem invariant (h : Safe step inv post s m) : inv s := by
  cases h <;> assumption

theorem bind {q : B -> S -> Prop} {k : A -> Eval B}
    (h : Safe step inv post s m)
    (next : forall x u, inv u -> post x u -> Safe step inv q u (k x)) :
    Safe step inv q s (m >>= k) := by
  induction h with
  | done start ret => rw [pure_bind]; exact next _ _ start ret
  | limit start cut => exact .limit start cut
  | request start enabled typed _ ih =>
    rw [bind_assoc]
    exact .request start enabled typed ih

theorem consequence {q : A -> S -> Prop} (h : Safe step inv post s m)
    (next : forall x u, inv u -> post x u -> q x u) : Safe step inv q s m := by
  have go := h.bind (k := pure) (q := q) fun x u hu hx => .done hu (next x u hu hx)
  simpa using go

theorem mapInvariant {j : S -> Prop} (h : Safe step inv post s m)
    (convert : forall u, inv u -> j u) : Safe step j post s m := by
  induction h with
  | done start ret => exact .done (convert _ start) ret
  | limit start cut => exact .limit (convert _ start) cut
  | request start enabled typed _ ih => exact .request (convert _ start) enabled typed ih

theorem service {op : StreamOp} {args : List Value} {q : Value -> S -> Prop}
    (before : inv s) (enabled : Enabled step s op args)
    (valid : forall v t, step s (.mk op args v) t ->
      valueOfType op.signature.result v = true /\ inv t /\ q v t) :
    Safe step inv q s (receive op args) := by
  have go : Safe step inv q s (receive op args >>= pure) :=
    .request before enabled (fun v t h => (valid v t h).1)
      (fun v t h => .done (valid v t h).2.1 (valid v t h).2.2)
  simpa using go

/-- The only outcomes after supplying a legal consumed prefix. Missing
evidence identifies an enabled request. It says nothing about OS blocking. -/
inductive Observation (step : S -> StreamCall -> S -> Prop) (post : A -> S -> Prop)
    (s : S) : Except String A -> Prop where
  | done {x} : post x s -> Observation step post s (.ok x)
  | limit {msg} : Limit msg -> Observation step post s (.error msg)
  | waiting {op args} : Enabled step s op args ->
      Observation step post s (.error s!"missing stream evidence for {op.signature.name}")

theorem observe {cs : Calls} {z : Except String A} {endState : RuntimeState}
    (h : Safe step inv post s m) (path : Api.Path step s cs t)
    (run : m.run {remainingCalls := cs} = (z, endState)) (used : endState.remainingCalls = []) :
    endState = {} /\ inv t /\ Observation step post t z := by
  induction h generalizing cs with
  | done before ok =>
    rw [runPure] at run
    cases run
    change cs = [] at used
    subst cs
    cases path
    exact .intro rfl (.intro before (.done ok))
  | limit before cut =>
    change ((Except.error _ : Except String A), ({remainingCalls := cs} : RuntimeState)) = _ at run
    cases run
    change cs = [] at used
    subst cs
    cases path
    exact .intro rfl (.intro before (.limit cut))
  | @request s op args k before enabled _ _ ih =>
    cases path with
    | nil =>
      change (Except.error s!"missing stream evidence for {op.signature.name}", ({} : RuntimeState)) = _ at run
      cases run
      exact .intro rfl (.intro before (.waiting enabled))
    | @cons s u t e es move tail =>
      rw [runBind] at run
      generalize hit : (receive op args).run {remainingCalls := e :: es} = pair at run
      cases pair with
      | mk r mid => cases r with
      | error msg =>
        cases run
        rw [Scripted.receiveFailure hit] at used
        cases used
      | ok v =>
        let .intro _ (.intro rest (.intro taken eq)) := (Primitive.receive_iff ..).mp hit
        have first := (Primitive.take_iff ..).mp taken
        change e :: es = _ at first
        cases first
        subst mid
        exact ih v u move tail run

/-- At each fixed depth there is a legal path to a result or a depth
cutoff. A missing reply can never be the only way to certify a program. -/
theorem realize (h : Safe step inv post s m) :
    exists cs t z, Api.Path step s cs t /\ inv t /\
      m.run {remainingCalls := cs} = (z, {}) /\
      (match z with | .ok x => post x t | .error msg => Limit msg) := by
  induction h with
  | done before ret => exact .intro [] (.intro _ (.intro (.ok _) (.intro (.nil _) (.intro before (.intro rfl ret)))))
  | limit before cut => exact .intro [] (.intro _ (.intro (.error _) (.intro (.nil _) (.intro before (.intro rfl cut)))))
  | @request s op args k _ enabled typed _ ih =>
    let .intro v (.intro u move) := enabled
    let .intro cs (.intro t (.intro z (.intro path (.intro valid (.intro run ok))))) := ih v u move
    refine .intro (_ :: cs) (.intro t (.intro z (.intro (.cons move path) (.intro valid (.intro ?_ ok)))))
    have hit : Success (receive op args) {remainingCalls := .mk op args v :: cs}
        v {remainingCalls := cs} := (Primitive.receive_iff ..).mpr
      (.intro (typed v u move) (.intro cs (.intro ((Primitive.take_iff ..).mpr rfl) rfl)))
    unfold Success at hit
    rw [runBind, hit]
    exact run

end Safe

end Gnosis.Verifier.Stream.Statement
