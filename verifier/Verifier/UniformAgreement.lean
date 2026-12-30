import Verifier.UniformModel

/-! The fixed path definition accepts exactly the same executions as
the simultaneous SL queries with session-specific finite tables. -/
namespace Gnosis.Verifier.Flow.Uniform
open Gnosis.Libraries Gnosis.Libraries.Object Gnosis.Libraries.Control
open LocalEvidence Logic.Reasoning.Higher
open Horn (encode)
open ApiEmbedding (bits)

variable {A X : Type} {step : A -> X -> X -> Prop} {label : A -> Data} {state : X -> Data}
    {s : Script A} {x y : X} {f : Facts} {n : Nat}

theorem introduce (ok : forall d, Row step label state d -> f n d)
    (h : Run step s x y) : Supported f (goal n (s.code label) (state x) (state y)) := by
  induction s generalizing x y with
  | atom i =>
    have rowOk := ok (bits (Execution.Evidence.atomCode (label i) (state x) (state y)))
      (.intro i (.intro x (.intro y (.intro (Flow.atom.mp h) rfl))))
    let .intro H (.intro valid proof) := Supported.test rowOk
    exact .intro H (.intro valid (atom (i := encode (bits (label i)))
      (x := encode (bits (state x))) (y := encode (bits (state y))) proof))
  | seq left right l r =>
    let .intro mid (.intro p q) := Flow.seq.mp h
    let .intro H (.intro valid proof) := (l p).pair (r q)
    exact .intro H (.intro valid (seq (.first _ _ proof) (.second _ _ proof)))
  | alt left right l r =>
    rcases Flow.alt.mp h with p | q
    . let .intro H (.intro valid proof) := l p
      exact .intro H (.intro valid (takeLeft (encode (bits (right.code label))) proof))
    . let .intro H (.intro valid proof) := r q
      exact .intro H (.intro valid (takeRight (encode (bits (left.code label))) proof))
  | loop body ih =>
    refine loopInduction (fun a b =>
      Supported f (goal n ((Script.loop body).code label) (state a) (state b))) ?_ ?_ h
    . intro a
      exact Supported.closed (stop (s := encode (bits (body.code label))) (x := encode (bits (state a))))
    . intro a b c head tail
      let .intro H (.intro valid proof) := (ih head).pair tail
      exact .intro H (.intro valid (more (.first _ _ proof) (.second _ _ proof)))

theorem exact (inj : Function.Injective state) (sep : Execution.Separates label s)
    (ok : forall d, f n d <-> Row step label state d) :
    Supported f (goal n (s.code label) (state x) (state y)) <-> Run step s x y :=
  .intro (fun h => reflect inj sep (fun d => (ok d).mp) (h.sound (fun _ _ p => p)))
    (introduce (fun d => (ok d).mpr))

theorem tables (inj : Function.Injective state) (sep : Execution.Separates label s)
    (ok : forall d, f n d <-> Row step label state d) :
    Supported f (goal n (s.code label) (state x) (state y)) <->
      exists t, Execution.Evidence.Valid step label state t /\
        Derives .free [] (PathWitness.goal t (s.code label) (state x) (state y)) :=
  (exact inj sep ok).trans (PathWitness.exact step inj sep x y).symm

end Gnosis.Verifier.Flow.Uniform
