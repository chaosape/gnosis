import Verifier.Physical

/-! Construct addresses for each accepted finite schedule. A stride
keeps the proof independent of any particular native allocator. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical
open Gnosis.Runtime.Registry Gnosis.Language

def spaced (i : Nat) := i * 2^32

private def Behind (s : State) :=
  forall i b, Live s i b ->
    spaced i + headerSize + b.data.length <= spaced (s.issued + 1)

variable {s t : State} {x : Command} {limit : Nat} {c : StreamCall}

private theorem room {n : Nat} (bound : n <= Schedule.budget)
    (count : s.issued + 1 < 2^32 - 1) (prior : Behind s) : Room spaced s n := by
  unfold Schedule.budget Limits.payload at bound
  constructor
  . constructor
    . unfold spaced; omega
    . unfold spaced; omega
    . simp only [spaced,headerSize,freshBlock,List.length_replicate,sizeMax]
      omega
    . exact Nat.zero_le _
  . intro i b live ptr old fresh
    have := prior i b live
    unfold region at old fresh
    omega

private theorem advance (good : Good s) (prior : Behind s) (bound : Schedule.small x = true)
    (move : step limit s x = some (c,t)) : t.issued <= s.issued+1 /\ Behind t := by
  cases x <;> simp [step,Option.bind_eq_some_iff] at move
  case alloc n =>
    rw [<- move.2.2]
    have maxSize : n <= 1048576 := of_decide_eq_true (p := n <= Schedule.budget) bound
    refine .intro (Nat.le_refl _) ?_
    intro i b hit
    simp only [Live,push,add,lookup] at hit
    split at hit
    . rename_i eq
      subst i
      cases hit
      simp only [spaced,headerSize,push,List.length_replicate]
      omega
    exact Nat.le_trans (prior i b hit) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  case refuse => rw [<- move.2]; exact .intro (Nat.le_succ _) prior
  case free i =>
    let .intro _ (.intro (.intro b found) (.intro _ out)) := move
    subst t
    refine .intro (Nat.le_succ _) ?_
    intro j d hit
    change lookup j (edit i none s.nodes) = some d at hit
    rw [change good.1 found] at hit
    split at hit
    . contradiction
    exact prior j d hit
  case read fd i n bs r =>
    let .intro _ (.intro b (.intro found (.intro d (.intro got (.intro _ out))))) := move
    subst t
    refine .intro (Nat.le_succ _) ?_
    intro j e hit
    change lookup j (edit i (some d) s.nodes) = some e at hit
    rw [change good.1 found] at hit
    split at hit
    . rename_i eq
      subst j
      cases hit
      have before := prior i b found
      simp [Runtime.Window.receive,inputCheck] at got
      let .intro _ (.intro len out) := got
      subst d
      simp only [replace,List.length_append,List.length_drop]
      omega
    exact prior j e hit
  case load =>
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ out))))) := move
    subst t
    exact .intro (Nat.le_succ _) prior
  case write =>
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ out))))) := move
    subst t
    exact .intro (Nat.le_succ _) prior

private theorem grantsFrom {xs : List Command} (good : Good s) (prior : Behind s)
    (length : s.issued + xs.length < 2^32-1) (bound : xs.all Schedule.small = true) :
    Grants spaced limit s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.length_cons] at length
    simp only [List.all_cons,Bool.and_eq_true] at bound
    intro c t move
    have next := advance good prior bound.1 move
    refine .intro ?_ (ih (Linked.preserve good move) next.2 (by omega) bound.2)
    cases x <;> try trivial
    exact room (of_decide_eq_true bound.1) (by omega) prior

theorem grants {xs : List Command} (length : xs.length < 2^32-1)
    (bound : xs.all Schedule.small = true) : Grants spaced limit {} xs := by
  apply grantsFrom initial _ (by simpa) bound
  intro i b hit
  cases hit

end Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical

namespace Gnosis.Verifier.Stream.Schedule
open WindowAdapter Linked.Physical Symbolic.Resource

theorem checkedPlacement {argc : Nat} {cs : Calls} {ok : PLift (Legal argc cs)}
    (pass : check argc cs = .ok ok) :
    exists xs t, Linked.run ceiling {} xs = some (cs.filter memory,t) /\
      Grants spaced ceiling {} xs /\ Placed spaced t /\ t.nodes = [] /\
      exists dev, Transfer ceiling (cs.filter memory) dev /\
        t.history = dev.history /\ Represents (Linked.abstractState t) dev := by
  let .intro xs (.intro t (.intro path (.intro empty (.intro length bound)))) := checkedSize pass
  have allocated := grants (limit := ceiling) length bound
  have valid := Linked.Physical.refinement path allocated
  exact .intro xs (.intro t (.intro path (.intro allocated (.intro valid.1 (.intro empty valid.2)))))

end Gnosis.Verifier.Stream.Schedule
