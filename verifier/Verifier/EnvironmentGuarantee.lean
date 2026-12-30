import Verifier.EnvironmentCoverage
import Verifier.EnvironmentMemory
import Verifier.ReplyPrefix
import Verifier.StreamGuarantee

/-! At every permitted finite boundary, compare the observed data,
the live buffer and the actual checked interpreter. Only a terminal
boundary promises return and cleanup. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

namespace Environment

def Waiting (p : Program) (n : Nat) (cs : Calls) (next : StreamCall) : Prop :=
  exists bound, forall fuel, bound <= fuel ->
    executeWithFuel p [.i32 (Int32.ofNat n)] {} fuel cs =
      (.failed (ReplyPrefix.missing next), {})

structure Boundary (p : Program) (cap n : Nat) (es : List Event) (s : State) : Prop where
  balance : es.flatMap output ++ (es.flatMap lost ++ live s) = es.flatMap input
  windows : Safe cap .empty (calls es)
  memory : exists h, Path cap Authorized (calls es) [] [] [] [] h (es.flatMap input) (es.flatMap output) /\
    Storage cap h (es.flatMap input) (es.flatMap output) s
  budget : es.length + rank s <= 6 * (n+1) + 1 + 2 * (es.flatMap input).length
  progress : s = .done \/ exists e t, Step cap s e t /\ volume e.effect = 0
  waiting : forall e t, Step cap s e t -> Waiting p n (calls es) e.call
  finishes : forall budget, Finishes cap (fun xs => Copied p cap n (calls xs) (result xs)) es s budget
  returns : s = .done -> Copied p cap n (calls es) (result es)

variable {cap n : Nat} {es : List Event} {s : State}

theorem Run.safe (h : Run cap (.start n) es s) : Safe cap .empty (calls es) := by
  let .intro rest (.intro endPath _) := extend cap s
  have full := Protocol.Admitted.safe (h.append endPath).session.proves
  rw [calls, List.map_append] at full
  exact Safe.prefix _ full

theorem Run.waiting {p : Program} (h : Run cap (.start n) es s)
    (supported : SupportedEntry p)
    (all : forall cs r, Session cap n cs r -> Executes p n cs (status r.failed))
    (e : Event) (t : State) (step : Step cap s e t) : Waiting p n (calls es) e.call := by
  let .intro rest (.intro endPath _) := extend cap t
  have session := (h.append (.cons step endPath)).session
  let .intro bound enough := all _ _ session
  refine .intro bound ?_
  intro fuel big
  have full := enough fuel big
  rw [calls, List.map_append, List.map_cons] at full
  exact ReplyPrefix.truncate supported full

theorem Run.boundary {p : Program} (h : Run cap (.start n) es s)
    (bound : cap < 2^63) (supported : SupportedEntry p)
    (copy : forall {cs r}, Session cap n cs r -> Copied p cap n cs r) :
    Boundary p cap n es s where
  balance := h.balance
  windows := h.safe
  memory := h.memory authorize bound
  budget := by rw [<- volume_eq]; exact h.bound
  progress := available _ _
  waiting := h.waiting supported (fun _ _ session => (copy session).execution)
  finishes := h.finishes (fun _ terminal => copy terminal.session)
  returns := by intro eq; subst s; exact copy h.session

end Environment

theorem VerifiedContract.boundary {p : Program} {s : Specification} (v : VerifiedContract p s)
    {n es t} (small : n < s.limit) (h : Environment.Run s.capacity (.start n) es t) :
    Environment.Boundary p s.capacity n es t :=
  h.boundary v.safeSizes.2.1 v.supported (fun session => v.copy small session)

theorem Emitted.environmentGuarantee {impl spec mapping proof : String} {deps : List String}
    {v : Verified impl spec mapping proof deps} {lower} (a : Emitted v lower) :
    Source.parseProgram impl = .ok v.source /\ lower v.source = .ok a.ir /\
    exists s, List.Mem s v.contracts /\ s.holds v.source /\ Witnesses v.source s /\
      forall n, n < s.limit ->
        (forall cs r, Environment.Complete s.capacity (.start n) cs r <-> Session s.capacity n cs r) /\
        (forall es t, Environment.Run s.capacity (.start n) es t ->
          Environment.Boundary v.source s.capacity n es t) := by
  let .intro b (.intro hit eq) := List.mem_map.mp a.bound
  let .intro s _ member _ _ _ _ ok := v.checked b hit
  have same : b.target v.source = v.source := by simp [Binding.target, eq]
  rw [same] at ok
  exact .intro v.parsedSource (.intro a.compiled (.intro s (.intro member
    (.intro ok.correct (.intro ok.witnesses (fun _ small =>
      .intro (fun _ _ => Environment.exact) (fun _ _ => ok.boundary small)))))))

end Gnosis.Verifier.Stream.Copy
