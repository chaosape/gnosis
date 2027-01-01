import Libraries.Api.Replay
import Verifier.RequestContract

/-! Replay one concrete SL successor and a universal R response proof.
The reply in the witness is used only to rule out disabled requests.
Both checkers receive the same service, request and starting state. -/
namespace Gnosis.Verifier.Stream.Statement.Request
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Logic.Reasoning.Higher
open ApiEmbedding (Proved Label)

structure Evidence where
  reply : Value
  successor : Data
  path : Api.Evidence
  responses : Wire.Raw

variable {R : Api.Slots} {S : Type} {p : Api.Program R} {i : Label R}
  {state : S -> Data} {step : S -> StreamCall -> S -> Prop} {s : S}
  {op : StreamOp} {xs : List Value} {q : Post} {a : Invariant} {e : Evidence}

def replay (p : Api.Program R) (i : Label R) (s : Data) (op : StreamOp)
    (xs : List Value) (q : Post) (e : Evidence) : Bool :=
  valueOfType op.signature.result e.reply &&
    Api.Evidence.replay p i (Effects.packet s (Primitive.call (.mk op xs e.reply)) e.successor)
      e.path &&
    replyCheck p i s op xs q e.responses

theorem replay_sound (service : Agreement p i state step)
    (ok : replay p i (state s) op xs q e = true) : Proved (goal p i (state s) op xs q) := by
  simp only [replay, Bool.and_eq_true] at ok
  have h := (Api.Evidence.replay_iff ..).mp (.intro e.path ok.1.2)
  let .intro t (.intro _ hit) := (service.transition ..).mp h
  exact assemble service (.intro e.reply (.intro ok.1.1 (.intro t hit))) ok.2

theorem replay_iff (service : Agreement p i state step) :
    (exists e, replay p i (state s) op xs q e = true) <-> Proved (goal p i (state s) op xs q) := by
  constructor
  . exact fun h => Exists.elim h (fun _ ok => replay_sound service ok)
  intro proof
  let .intro v (.intro ty (.intro t hit)) := (possible_iff service ..).mp (.first _ _ proof)
  let .intro path ok := (Api.Evidence.replay_iff ..).mpr
    ((service.transition s (.mk op xs v) (state t)).mpr (.intro t (.intro rfl hit)))
  let .intro raw valid := (Wire.replay_iff
    (.mk .free [] [] (every (transition p i (state s) op xs) q))).mpr (.second _ _ proof)
  refine .intro (.mk v (state t) path raw) ?_
  simp only [replay, Bool.and_eq_true]
  exact .intro (.intro ty ok) valid

theorem replay_safe (service : Agreement p i state step)
    (typed : Typed step) (before : valid state a s)
    (ok : replay p i (state s) op xs (preserves a q) e = true) :
    Safe step (valid state a) (ensures state q) s (receive op xs) := by
  have all := contract service typed (replay_sound service ok)
  exact Safe.service before all.1 all.2

end Gnosis.Verifier.Stream.Statement.Request
