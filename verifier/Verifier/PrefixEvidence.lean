import Verifier.EntrySafety
import Verifier.RequestSafety

/-! Preserve the exact request at a prefix boundary. A missing or
malformed script is repairable by supplying a legal reply to that
request. The R goal records the service path and the observation.
The link from the interpreter to the observation is proved in Lean. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Language.ProgramLogic Gnosis.Libraries Gnosis.Libraries.Object
open Logic.Reasoning.Higher
open ApiEmbedding (Proved Label bits)
open Embedded (calls)

variable {S A : Type} {step : S -> StreamCall -> S -> Prop} {inv : S -> Prop}
  {s t : S} {post : A -> S -> Prop} {m : Eval A} {used rest : Calls}

/-- The residual agrees for every replacement suffix. In particular a
request is determined before looking at the next record. -/
theorem Safe.residual {out : Except String A}
    (h : Safe step inv post s m) (legal : Api.Path step s used t)
    (run : m.run {remainingCalls := used ++ rest} = (out, {remainingCalls := rest})) :
    exists next, Safe step inv post t next /\
      forall tail, m.run {remainingCalls := used ++ tail} = next.run {remainingCalls := tail} := by
  induction h generalizing used with
  | done before ok =>
    rw [runPure] at run
    have len := congrArg (fun x => x.2.remainingCalls.length) run
    simp at len
    subst used
    cases legal
    exact .intro _ (.intro (.done before ok) (fun _ => rfl))
  | limit before cut =>
    change ((Except.error _ : Except String A), ({remainingCalls := used ++ rest} : RuntimeState)) = _ at run
    have len := congrArg (fun x => x.2.remainingCalls.length) run
    simp at len
    subst used
    cases legal
    exact .intro _ (.intro (.limit before cut) (fun _ => rfl))
  | @request s op args k before enabled typed follow ih =>
    cases legal with
    | nil => exact .intro _ (.intro (.request before enabled typed follow) (fun _ => rfl))
    | @cons s u t e es move path =>
      rw [List.cons_append, runBind] at run
      generalize hit : (receive op args).run {remainingCalls := e :: (es ++ rest)} = pair at run
      cases pair with
      | mk r mid => cases r with
      | error msg =>
        cases run
        have len := congrArg (fun x => x.remainingCalls.length) (Scripted.receiveFailure hit)
        simp at len
        omega
      | ok v =>
        let .intro ty (.intro tail (.intro got eq)) := (Primitive.receive_iff ..).mp hit
        have same := (Primitive.take_iff ..).mp got
        change e :: (es ++ rest) = _ at same
        cases same
        subst mid
        let .intro next (.intro safe agree) := ih v u move path run
        refine .intro next (.intro safe ?_)
        intro extra
        have call : Primitive.Success (receive op args)
            {remainingCalls := .mk op args v :: (es ++ extra)} v {remainingCalls := es ++ extra} :=
          (Primitive.receive_iff ..).mpr
            (.intro ty (.intro _ (.intro ((Primitive.take_iff ..).mpr rfl) rfl)))
        unfold Primitive.Success at call
        rw [List.cons_append, runBind, call]
        exact agree extra

namespace Prefix

variable {R : Api.Slots} {p : Api.Program R} {i : Label R} {state : S -> Data}

def path (p : Api.Program R) (i : Label R) (s t : Data) (input rest : Calls) :=
  ApiEmbedding.sequent (Effects.theory p i) Effects.path
    (.fork s (.fork (calls input) (.fork (calls rest) t)))

theorem path_iff (service : Agreement p i state step) (s t : S) (input rest : Calls) :
    Proved (path p i (state s) (state t) input rest) <->
      exists consumed, input = consumed ++ rest /\ Api.Path step s consumed t := by
  rw [path, ApiEmbedding.sequent_iff, Api.adequate]
  exact service.paths ..

private def same (a b : String) : Formula [] :=
  .eq (Horn.encode (bits (stringCode a))) (Horn.encode (bits (stringCode b)))

theorem encoded_equal {a b : Data} {M : Model []} {w : World M}
    (h : Forces M w Subst.empty (.eq (Horn.encode (bits a)) (Horn.encode (bits b)))) : a = b := by
  have eq := congrArg Horn.observe
    (show value Subst.empty (Horn.encode (bits a)) =
      value Subst.empty (Horn.encode (bits b)) from h)
  change Horn.read (Subst.image Subst.empty (Horn.encode (bits a))) =
    Horn.read (Subst.image Subst.empty (Horn.encode (bits b))) at eq
  simp only [Horn.image_encode, Horn.read_encode] at eq
  simpa only [ApiEmbedding.roundTrip] using congrArg ApiEmbedding.unpack eq

private theorem equal {a b : String} {M : Model []} {w : World M}
    (h : Forces M w Subst.empty (same a b)) : a = b :=
  name_injective (encoded_equal h)

def cutoff (msg : String) : Formula [] :=
  .disj (same msg "statement fuel exhausted")
    (.disj (same msg "expression fuel exhausted")
      (.disj (same msg "argument evaluation fuel exhausted") (same msg "loop fuel exhausted")))

theorem cutoff_iff (msg : String) : Proved (cutoff msg) <-> Limit msg := by
  constructor
  . intro proof
    have h := proof.soundness trivialModel () Subst.empty (by intro _ j; cases j)
    rcases h with a | b | c | d
    . rw [equal a]; exact .stmt
    . rw [equal b]; exact .expr
    . rw [equal c]; exact .args
    . rw [equal d]; exact .loop
  . intro h
    cases h with
    | stmt => exact .inl _ _ (.same _ _)
    | expr => exact .inr _ _ (.inl _ _ (.same _ _))
    | args => exact .inr _ _ (.inr _ _ (.inl _ _ (.same _ _)))
    | loop => exact .inr _ _ (.inr _ _ (.inr _ _ (.same _ _)))

inductive Boundary where
  | returned (value : Value)
  | cutoff (msg : String)
  | pending (op : StreamOp) (args : List Value)

def goal (p : Api.Program R) (i : Label R) (s t : Data) (fn : Function) (args : List Value)
    (input rest : Calls) (edge : Boundary) : Formula [] :=
  .conj (path p i s t input rest) (match edge with
    | .returned v => ApiEmbedding.sequent (Effects.theory p i) Effects.entry
        (Effects.query s t (code fn.result fn.body) (store (parameters fn args))
          (calls input) (result (.returned v)) (calls rest))
    | .cutoff msg => cutoff msg
    | .pending op xs => Request.goal p i t op xs (Request.transition p i t op xs))

theorem agreement (service : Agreement p i state step) (s t : S) (fn : Function)
    (args : List Value) (input rest : Calls) (edge : Boundary) :
    Proved (goal p i (state s) (state t) fn args input rest edge) <->
      (exists used, input = used ++ rest /\ Api.Path step s used t) /\
      match edge with
      | .returned v => WithEffects p i (state s) (state t) fn.result fn.body
          (parameters fn args) input (.returned v) rest
      | .cutoff msg => Limit msg
      | .pending op xs => Request.TypedEnabled step t op xs := by
  unfold goal
  have both (a b : Formula []) : Proved (.conj a b) <-> Proved a /\ Proved b :=
    .intro (fun h => .intro (.first _ _ h) (.second _ _ h)) (fun h => .pair _ _ h.1 h.2)
  rw [both, path_iff service]
  apply and_congr_right
  intro _
  cases edge with
  | returned => exact ApiEmbedding.agreement ..
  | cutoff => exact cutoff_iff _
  | pending => exact Request.strongest service

/-- Only evidence comes from the caller. The expected observation,
entry, service model, states and whole input are fixed independently. -/
def check (p : Api.Program R) (i : Label R) (s t : Data) (fn : Function) (args : List Value)
    (input rest : Calls) (edge : Boundary) (raw : Wire.Raw) :=
  Wire.replay (.mk .free [] [] (goal p i s t fn args input rest edge)) raw

theorem check_iff (service : Agreement p i state step) (s t : S) (fn : Function)
    (args : List Value) (input rest : Calls) (edge : Boundary) :
    (exists raw, check p i (state s) (state t) fn args input rest edge raw = true) <->
      (exists used, input = used ++ rest /\ Api.Path step s used t) /\
      match edge with
      | .returned v => WithEffects p i (state s) (state t) fn.result fn.body
          (parameters fn args) input (.returned v) rest
      | .cutoff msg => Limit msg
      | .pending op xs => Request.TypedEnabled step t op xs :=
  (Wire.replay_iff (.mk .free [] [] (goal p i (state s) (state t) fn args input rest edge))).trans
    (agreement service ..)

/-- If a replacement script really consumes its first record, it
reveals exactly which operation and arguments failed on the old one. -/
theorem identify {op : StreamOp} {args : List Value} {v : Value} {msg : String}
    (fault : Scripted.Site m used rest msg) {extra : Calls} {z : Except String A}
    (progress : m.run {remainingCalls := used ++ .mk op args v :: extra} = (z, {})) :
    (receive op args).run {remainingCalls := rest} = (.error msg, {remainingCalls := rest}) := by
  rcases fault with fixed | call
  . rw [fixed] at progress
    cases progress
  . let .intro other (.intro xs (.intro bad rejected)) := call
    generalize hit : (receive other xs).run
      {remainingCalls := .mk op args v :: extra} = pair
    cases pair with
    | mk r mid => cases r with
      | error why =>
        have same := Scripted.receiveFailure hit
        subst mid
        rw [rejected _ _ hit] at progress
        cases progress
      | ok value =>
        let .intro _ (.intro tail (.intro got _)) := (Primitive.receive_iff ..).mp hit
        have eq := (Primitive.take_iff ..).mp got
        change StreamCall.mk op args v :: extra = _ at eq
        cases eq
        exact bad

/-- A pending operation either needs a first record or rejects one
without consuming it. Every legal replacement resumes the same safe
continuation, including when different replies transfer different resources. -/
def Observed (step : S -> StreamCall -> S -> Prop) (inv : S -> Prop)
    (post : Value -> S -> Prop) (m : Eval Value) (used rest : Calls) (t : S)
    (outcome : Outcome) : Boundary -> Prop
  | .returned v => outcome = .returned v /\ post v t
  | .cutoff msg => outcome = .failed msg /\
      forall tail, m.run {remainingCalls := used ++ tail} = (.error msg, {remainingCalls := tail})
  | .pending op xs =>
      (exists msg, outcome = .failed msg /\
        (receive op xs).run {remainingCalls := rest} = (.error msg, {remainingCalls := rest})) /\
      exists k : Value -> Eval Value,
        (forall tail, m.run {remainingCalls := used ++ tail} =
          (receive op xs >>= k).run {remainingCalls := tail}) /\
        forall v u, step t (.mk op xs v) u ->
          valueOfType op.signature.result v = true /\ Safe step inv post u (k v)

theorem pending {op : StreamOp} {xs : List Value} {msg : String} :
    (receive op xs).run {remainingCalls := rest} = (.error msg, {remainingCalls := rest}) ->
    (rest = [] /\ msg = s!"missing stream evidence for {op.signature.name}") \/
      Scripted.Rejected rest msg := by
  intro error
  cases rest with
  | nil => cases error; exact .inl (.intro rfl rfl)
  | cons => exact .inr (.intro (by intro h; cases h) (.intro op (.intro xs error)))

end Prefix

open Prefix

/-- Every depth and script, including malformed evidence. The consumed
prefix is fixed before the service state is chosen. Only legal paths give
a resource guarantee. A cutoff makes no claim of termination. -/
theorem EntrySafe.inspect {R : Api.Slots} {p : Api.Program R} {i : Label R}
    {state : S -> Data} {prog : Program} {args : List Value} {q : Value -> S -> Prop}
    (h : EntrySafe step inv prog args s q) (service : Agreement p i state step)
    (fuel : Nat) (input : Calls) :
    let (outcome,last) := executeWithFuel prog args {} fuel input
    exists used rest, input = used ++ rest /\ last = {remainingCalls := rest} /\
      forall t, Api.Path step s used t -> inv t /\
        exists edge, Proved (goal p i (state s) (state t) h.fn args input rest edge) /\
          Observed step inv q (h.action fuel) used rest t outcome edge := by
  cases run : executeWithFuel prog args {} fuel input with
  | mk outcome last =>
    have eq := h.runAction run
    cases outcome with
    | returned v =>
      let .intro used (.intro split replay) := (h.scripted fuel).replay (x := v) eq
      have frame : last = {remainingCalls := last.remainingCalls} := by
        have same := replay last.remainingCalls
        rw [<- split] at same
        exact (Prod.mk.inj (eq.symm.trans same)).2
      refine .intro used (.intro last.remainingCalls (.intro split (.intro frame ?_)))
      intro t path
      subst input
      have ret := h.returned service path (run.trans (congrArg (Prod.mk (Outcome.returned v)) frame))
      exact .intro ret.2.1 (.intro (.returned v) (.intro ((agreement service ..).mpr
        (.intro (.intro used (.intro rfl path)) ret.1)) (.intro rfl ret.2.2)))
    | failed msg =>
      let .intro used (.intro split (.intro frame fault)) :=
        (h.scripted fuel).site (msg := msg) eq
      refine .intro used (.intro last.remainingCalls (.intro split (.intro frame ?_)))
      intro t path
      subst input
      have failure : (h.action fuel).run {remainingCalls := used ++ last.remainingCalls} =
          (.error msg, {remainingCalls := last.remainingCalls}) :=
        eq.trans (congrArg (Prod.mk (Except.error msg)) frame)
      let .intro next (.intro safe agree) := (h.safe fuel).residual path failure
      refine .intro safe.invariant ?_
      cases safe with
      | done =>
        rw [agree, runPure] at failure
        cases failure
      | @limit _ reason _ cut =>
        rw [agree] at failure
        change ((Except.error reason : Except String Value),
          ({remainingCalls := last.remainingCalls} : RuntimeState)) = _ at failure
        cases failure
        exact .intro (.cutoff msg) (.intro ((agreement service ..).mpr
          (.intro (.intro used (.intro rfl path)) cut)) (.intro rfl agree))
      | @request _ op xs k _ enabled typed follow =>
        let .intro v (.intro u hit) := enabled
        refine .intro (.pending op xs) (.intro ((agreement service ..).mpr
          (.intro (.intro used (.intro rfl path)) (.intro v (.intro (typed v u hit)
            (.intro u hit))))) (.intro (.intro msg (.intro rfl ?_))
              (.intro k (.intro agree (fun a b step => .intro (typed a b step) (follow a b step))))))
        let .intro extra (.intro _ (.intro z (.intro _ (.intro _ (.intro more _))))) :=
          (follow v u hit).realize
        apply identify (v := v) (extra := extra) (z := z) fault
        have call : Primitive.Success (receive op xs) {remainingCalls := .mk op xs v :: extra}
            v {remainingCalls := extra} := (Primitive.receive_iff ..).mpr
          (.intro (typed v u hit) (.intro _ (.intro ((Primitive.take_iff ..).mpr rfl) rfl)))
        unfold Primitive.Success at call
        rw [agree, runBind, call]
        exact more

end Gnosis.Verifier.Stream.Statement
