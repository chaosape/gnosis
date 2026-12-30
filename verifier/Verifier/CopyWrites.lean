import Verifier.WriteModel

/-! Recover the write loop of the source program from R induction,
then check the final false guard at the resulting point. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

variable {p : Program} {z : Frame} {fd : Int32} {n : Int64} {off : Nat} {cs : Calls}

theorem Protocol.Drains.iterates {bs out pending : Data} {tail : Calls}
    (h : Protocol.Drains off bs cs tail out pending) (bound : off + bs.length < 2^63) :
    Iterates p writeCond writeBody (z.writing fd n off (Int64.ofNat bs.length)) cs
      (if pending = [] then z.writing fd n (off + bs.length) 0
       else z.abort.writing fd n (off + bs.length - pending.length) 0 false) tail := by
  have path := WriteInduction.loopFromDrain p (.mk z fd n) h bound
  refine Flow.seq.mpr (.intro _ (.intro path (Flow.atom.mpr ?_)))
  unfold WriteInduction.finish
  split <;> exact Step.exit (pendingTest rfl).quoted

theorem Drain.iterates {bs out pending : Data} {tail : Calls}
    (h : Drain off bs cs tail out pending) (bound : off + bs.length < 2^63) :
    Iterates p writeCond writeBody (z.writing fd n off (Int64.ofNat bs.length)) cs
      (if pending = [] then z.writing fd n (off + bs.length) 0
       else z.abort.writing fd n (off + bs.length - pending.length) 0 false) tail :=
  Protocol.Drains.iterates h.proves bound

end Gnosis.Verifier.Stream.Copy
