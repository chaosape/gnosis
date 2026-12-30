import Verifier.ResourceLaws

/-! Instantiate the uniform R traversal with the authorized byte heap,
write window and observable input and output histories. -/
namespace Gnosis.Verifier.Stream.Copy.ResourcePlan

variable {cap n : Nat} {q : Check} {cs : Calls} {r : Result}

theorem laws (lift : Lifts q) (bound : cap < 2^63) : Laws (machine cap q) where
  emptyLaw := emptyLaw
  stopLaw := stopLaw lift
  emitLaw := emitLaw lift bound
  faultLaw := faultLaw
  joinLaw := joinLaw lift

theorem endpoints : Machine.Boundary (machine cap q) (.session cap n cs r)
    (.live .empty cs [] [] []) (.done r.received r.accepted) := by
  refine .mk (.intro rfl rfl) ?_
  intro y ok
  let .intro heap (.intro last endEq) := ok
  subst y
  exact .close last

theorem travelFromSession (lift : Lifts q) (bound : cap < 2^63)
    (h : Protocol.Admitted cap n cs r) :
    Resource.Travel cap q (.live .empty cs [] [] []) (.done r.received r.accepted) :=
  Machine.travelFromSession (laws lift bound) endpoints h

end Gnosis.Verifier.Stream.Copy.ResourcePlan
