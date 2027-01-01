import Verifier.PrefixEvidence

/-! Express both the resource invariant and the required reply relation
as R formulas. The interface supplies a once-per-service typing theorem.
The client proof cannot change the formulas or the service theory. -/
namespace Gnosis.Verifier.Stream.Statement.Request
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Logic.Reasoning.Higher
open Horn (dataTy encode Code)
open ApiEmbedding (bits Proved Label)

abbrev Invariant := Formula [dataTy]

def holds (a : Invariant) (s : Data) := Formula.openAt (encode (bits s)) a

def onState (a : Invariant) : Post :=
  a.sub (Subst.push (.var (.head dataTy)) Subst.empty)

theorem stateAt (a : Invariant) (v : Value) (s : Data) :
    atReply (onState a) v s = holds a s := by
  unfold atReply onState holds Formula.openAt
  rw [Formula.sub_comp, Formula.sub_comp]
  apply congrArg (fun f => a.sub f)
  funext _ j
  cases j with
  | head => rfl
  | tail _ j => cases j

def Typed {S : Type} (step : S -> StreamCall -> S -> Prop) :=
  forall {s op xs v t}, step s (.mk op xs v) t -> valueOfType op.signature.result v = true

def preserves (a : Invariant) (q : Post) : Post := .conj (onState a) q

variable {R : Api.Slots} {S : Type} {p : Api.Program R} {i : Label R} {state : S -> Data}
  {step : S -> StreamCall -> S -> Prop} {s : S} {op : StreamOp} {xs : List Value}
  {a : Invariant} {q : Post}

def valid (state : S -> Data) (a : Invariant) (s : S) := Proved (holds a (state s))
def ensures (state : S -> Data) (q : Post) (v : Value) (s : S) := Proved (atReply q v (state s))

theorem contract (service : Agreement p i state step) (typed : Typed step)
    (proof : Proved (goal p i (state s) op xs (preserves a q))) :
    Enabled step s op xs /\
      forall v t, step s (.mk op xs v) t ->
        valueOfType op.signature.result v = true /\ valid state a t /\ ensures state q v t := by
  let .intro v (.intro _ more) := (possible_iff service ..).mp (.first _ _ proof)
  refine .intro (.intro v more) ?_
  intro w t hit
  have response := specialize (.second _ _ proof) w (state t)
    ((transition_iff service ..).mpr hit)
  have stable : Proved (atReply (onState a) w (state t)) := .first _ _ response
  rw [stateAt] at stable
  exact .intro (typed hit) (.intro stable (.second _ _ response))

theorem certified {raw : Wire.Raw} (service : Agreement p i state step)
    (typed : Typed step) (before : valid state a s)
    (ok : check p i (state s) op xs (preserves a q) raw = true) :
    Safe step (valid state a) (ensures state q) s (receive op xs) := by
  have all := contract service typed (check_iff.mp (.intro raw ok))
  exact Safe.service before all.1 all.2

/-- The argument expressions can themselves perform effects. The R
obligation uses their actual result and intermediate service state. -/
theorem expression {env : EvalEnv} {prog : Program} {es : List Expr}
    {r : List Value -> S -> Prop} (service : Agreement p i state step)
    (typed : Typed step) (values : SafeArgs step (valid state a) prog env s es r)
    (requests : forall xs t, valid state a t -> r xs t ->
      Proved (goal p i (state t) op xs (preserves a q))) :
    SafeExpr step (valid state a) prog env s (.stream op es) (ensures state q) := by
  apply SafeExpr.stream values
  . intro vs t before hit
    exact (contract service typed (requests vs t before hit)).1
  . intro vs t v u before hit
    exact (contract service typed (requests vs t before hit)).2 v u

abbrev Entry (step : S -> StreamCall -> S -> Prop) (state : S -> Data) (a : Invariant)
    (prog : Program) (args : List Value) (s : S) (q : Post) :=
  EntrySafe step (valid state a) prog args s (ensures state q)

/-- Keep the R execution, state and client claims in a single goal.
The postcondition applies only when control actually returns. -/
def report (p : Api.Program R) (i : Label R) (start finish : Data) (fn : Function)
    (args : List Value) (input rest : Calls) (edge : Prefix.Boundary)
    (a : Invariant) (q : Post) : Formula [] :=
  .conj (Prefix.goal p i start finish fn args input rest edge)
    (match edge with
     | .returned x => .conj (holds a finish) (atReply q x finish)
     | _ => holds a finish)

theorem execution {prog : Program} {args : List Value}
    (entry : Entry step state a prog args s q) (service : Agreement p i state step)
    (fuel : Nat) (input : Calls) :
    let (outcome,last) := executeWithFuel prog args {} fuel input
    exists used rest, input = used ++ rest /\ last = {remainingCalls := rest} /\
      forall t, Api.Path step s used t ->
        exists edge, Proved (report p i (state s) (state t) entry.fn args input rest edge a q) /\
          Prefix.Observed step (valid state a) (ensures state q)
            (entry.action fuel) used rest t outcome edge := by
  have observed := entry.inspect service fuel input
  cases run : executeWithFuel prog args {} fuel input with
  | mk outcome last =>
    rw [run] at observed
    let .intro used (.intro rest (.intro split (.intro frame all))) := observed
    refine .intro used (.intro rest (.intro split (.intro frame ?_)))
    intro t path
    let .intro stable (.intro edge (.intro proof seen)) := all t path
    refine .intro edge (.intro (.pair _ _ proof ?_) seen)
    cases edge with
    | returned => exact .pair _ _ stable seen.2
    | cutoff | pending => exact stable


/-- Forget the reply while retaining the resulting state. The new
existential is the inner binder, so its argument order is reversed. -/
def range (q : Post) : Invariant :=
  .ex dataTy (q.sub (Subst.push (.var (.tail _ (.head _)))
    (Subst.push (.var (.head _)) Subst.empty)))

def reply : Code [dataTy,dataTy] := .var (.tail _ (.head _))

theorem range_intro (q : Post) : Logic.Reasoning.Higher.Derives .free [q] (onState (range q)) := by
  unfold onState range
  rw [Formula.sub]
  refine .exI _ _ reply ?_
  unfold Formula.openAt
  rw [Formula.sub_comp, Formula.sub_comp]
  apply Logic.Reasoning.Higher.Derives.hyp
  have eq : forall f : Subst [dataTy,dataTy] [dataTy,dataTy],
      f _ (.head _) = .var (.head _) ->
      f _ (.tail _ (.head _)) = reply -> q.sub f = q := by
    intro f a b
    have same : f = Logic.Reasoning.BinderTrial.Assignment.identity _ := by
      funext _ j
      cases j with
      | head => exact a
      | tail _ j =>
        cases j with
        | head => exact b
        | tail _ j => cases j
    rw [same, Formula.sub_id]
  have member : forall f : Subst [dataTy,dataTy] [dataTy,dataTy],
      f _ (.head _) = .var (.head _) -> f _ (.tail _ (.head _)) = reply ->
      List.Mem (q.sub f) [q] := by
    intro f a b
    rw [eq f a b]
    exact .head _
  apply member <;> rfl

theorem inRange {q : Post} {s : Data} {v : Value} (hit : Proved (atReply q v s)) :
    Proved (holds (range q) s) := by
  rw [<- stateAt _ v]
  exact specialize (.allI _ _ (.allI _ _ (.introImp _ _ (range_intro q)))) v s hit

theorem introduce (service : Agreement p i state step)
    (enabled : TypedEnabled step s op xs)
    (body : Logic.Reasoning.Higher.Derives .free [transition p i (state s) op xs]
      (preserves a q)) :
    Proved (goal p i (state s) op xs (preserves a q)) :=
  .pair _ _ ((possible_iff service ..).mpr enabled)
    (.allI _ _ (.allI _ _ (.introImp _ _ body)))

/-- A separate decoder can check the existential witness. It cannot
supply the premise for the universal proof, which is built here. -/
def replyCheck (p : Api.Program R) (i : Label R) (s : Data) (op : StreamOp)
    (args : List Value) (q : Post) (raw : Wire.Raw) :=
  Wire.replay (.mk .free [] [] (every (transition p i s op args) q)) raw

theorem assemble {raw : Wire.Raw} (service : Agreement p i state step)
    (witness : TypedEnabled step s op xs) (ok : replyCheck p i (state s) op xs q raw = true) :
    Proved (goal p i (state s) op xs q) :=
  .pair _ _ ((possible_iff service ..).mpr witness) (Wire.replay_sound ok)

end Gnosis.Verifier.Stream.Statement.Request
