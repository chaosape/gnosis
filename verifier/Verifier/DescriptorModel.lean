import Verifier.DescriptorTrace
import Verifier.SessionMachine

/-! A second interpretation of the same R traversal. The cursor
tracks a borrowed input or a single outstanding close obligation.
Check all suffixes, including reports following a failed close. -/
namespace Gnosis.Verifier.Stream.Copy.Descriptor
open Gnosis.Language hiding Node
open Gnosis.Libraries
open Streams (State advance)
open Protocol (Node)
open ResourcePlan

inductive Cursor where
  | live (s : State) (cs : Calls)
  | complete

def point : Cursor -> Object.Data
  | .live s cs => .fork (Streams.state s) (Embedded.calls cs)
  | .complete => .leaf

theorem point_injective : _root_.Function.Injective point := by
  have eqState (s t : State) : Streams.state s = Streams.state t <-> s = t := by
    cases s <;> cases t <;> simp [Streams.state, Object.taggedCode, Object.tagCode]
  intro x y eq
  cases x <;> cases y <;> simp [point, eqState] at eq
  . rw [eq.1, ApiCode.list_injective Primitive.call_injective eq.2]
  . rfl

inductive Tick : Unit -> Cursor -> Cursor -> Prop where
  | take {s t op cs} : advance stdinCode s (descriptorEvent op) = some t ->
      Tick () (.live s (op :: cs)) (.live t cs)
  | stop : Tick () (.live .done []) .complete

def Available (s : State) := s = .ready \/ exists f, s = .owned f

def Pre : Node -> Cursor -> Prop
  | .drain _ _ cs _ _ _, x => exists s, x = .live s cs /\ Available s
  | .reads _ _ fd cs _ _, x => exists s, x = .live s cs /\
      ((s = .ready /\ fd = 0) \/ s = .owned (ApiCode.int32 fd))
  | .input _ _ cs _ _, x | .inputs _ _ _ cs _ _, x => x = .live .ready cs
  | .session _ _ cs _, x => x = .live .start cs

def Post : Node -> Cursor -> Cursor -> Prop
  | .drain _ _ _ tail _ _, .live s _, y | .reads _ _ _ _ tail _, .live s _, y => y = .live s tail
  | .input _ _ _ tail _, _, y | .inputs _ _ _ _ tail _, _, y => y = .live .ready tail
  | .session .., _, y => y = .live .done []
  | _, _, _ => False

def machine : Machine Cursor := .mk point point_injective Tick Pre Post

private theorem readStep {s : State} {fd : Int32} {cap : Nat} {cs : Calls}
    (ok : (s = .ready /\ fd = 0) \/ s = .owned (ApiCode.int32 fd)) (n : Int64) :
    Tick () (.live s (receive cap fd n :: cs)) (.live s cs) := by
  apply Tick.take
  rcases ok with h | h
  . let .intro eq z := h
    subst s fd
    simp [receive, descriptorEvent, advance, stdinCode]
  . subst s
    simp [receive, descriptorEvent, advance]

private theorem reportStep {s : State} {i : Int32} {cs : Calls} (ok : Available s) :
    Tick () (.live s (report i :: cs)) (.live s cs) := by
  rcases ok with h | h
  . subst s; exact .take rfl
  . let .intro _ eq := h
    subst s; exact .take rfl

private theorem sendStep {s : State} {off size : Nat} {r : Int64} {cs : Calls} (ok : Available s) :
    Tick () (.live s (send off size r :: cs)) (.live s cs) := by
  rcases ok with h | h
  . subst s; exact .take rfl
  . let .intro _ eq := h
    subst s; exact .take rfl

private theorem openStep {i fd : Int32} {cs : Calls} (ok : 0 <= fd) :
    Tick () (.live .ready (openFile i fd :: cs)) (.live (.owned (ApiCode.int32 fd)) cs) :=
  .take (by simp [openFile, descriptorEvent, advance, ok])

private theorem closeStep {fd code : Int32} {cs : Calls} :
    Tick () (.live (.owned (ApiCode.int32 fd)) (closeFile fd code :: cs)) (.live .ready cs) :=
  .take (by simp [closeFile, descriptorEvent, advance])

private theorem available {s : State} {fd : Int32}
    (ok : (s = .ready /\ fd = 0) \/ s = .owned (ApiCode.int32 fd)) : Available s :=
  ok.imp And.left (fun h => .intro _ h)

theorem laws : Laws machine where
  emptyLaw := by
    intro a e x input
    cases e with
    | done =>
      let .intro s (.intro eq _) := input
      subst x
      exact .inl rfl
    | doneInputs => exact .inl input
    | eof =>
      let .intro s (.intro eq ok) := input
      subst x
      exact .inr (.intro _ (.intro (readStep ok _) rfl))
  stopLaw := by
    intro a e x input
    cases e
    let .intro s (.intro eq ok) := input
    subst x
    exact .intro _ (.intro (sendStep ok) (.intro _ (.intro (reportStep ok) rfl)))
  emitLaw := by
    intro a b e x input
    change Pre a x at input
    cases e with
    | step =>
      let .intro s (.intro eq ok) := input
      subst x
      exact .inr (.inl (.intro _ (.intro (sendStep ok)
        (.intro (.intro _ (.intro rfl ok)) (fun _ endEq => endEq)))))
    | abort =>
      let .intro s (.intro eq ok) := input
      subst x
      exact .inr (.inl (.intro _ (.intro (readStep ok _)
        (.intro (.intro _ (.intro rfl (available ok))) (fun _ endEq => endEq)))))
    | stdin =>
      rw [Pre] at input
      subst x
      exact .inl (.intro (.intro _ (.intro rfl (.inl (.intro rfl rfl)))) (fun _ endEq => endEq))
    | stop => exact .inl (.intro input (fun _ endEq => endEq))
    | file _ pos =>
      rw [Pre] at input
      subst x
      refine .inr (.inr (.intro _ (.intro (openStep pos) (.intro
        (.intro _ (.intro rfl (.inr rfl))) ?_))))
      intro y endEq
      simp only [machine, Post] at endEq
      subst y
      exact .intro _ (.intro closeStep rfl)
    | initial | files =>
      rw [Pre] at input
      subst x
      refine .inr (.inr (.intro (.live .ready _) (.intro (.take rfl) (.intro rfl ?_))))
      intro y endEq
      simp only [machine, Post] at endEq
      subst y
      exact .intro (.live .done []) (.intro (.take rfl) rfl)
  faultLaw := by
    intro a b e x input
    change Pre a x at input
    cases e with
    | error =>
      let .intro s (.intro eq ok) := input
      subst x
      exact .inl (.intro _ (.intro (readStep ok _) (.intro _ (.intro (reportStep (available ok)) rfl))))
    | missing =>
      rw [Pre] at input
      subst x
      exact .inl (.intro (.live .ready _) (.intro (.take rfl) (.intro _ (.intro (.take rfl) rfl))))
    | noMemory =>
      rw [Pre] at input
      subst x
      exact .inl (.intro (.live .failed _) (.intro (.take rfl) (.intro _ (.intro (.take rfl) rfl))))
    | closeError _ pos =>
      rw [Pre] at input
      subst x
      refine .inr (.intro _ (.intro (openStep pos) (.intro
        (.intro _ (.intro rfl (.inr rfl))) ?_)))
      intro y endEq
      simp only [machine, Post] at endEq
      subst y
      exact .intro _ (.intro closeStep (.intro _ (.intro (.take rfl) rfl)))
  joinLaw := by
    intro a b c e x input
    cases e with
    | next =>
      exact .inl (.intro input (fun _ endEq => .intro endEq (fun _ final => final)))
    | more =>
      let .intro s (.intro eq ok) := input
      subst x
      refine .inr (.intro _ (.intro (readStep ok _) (.intro
        (.intro _ (.intro rfl (available ok))) ?_)))
      intro y endEq
      simp only [machine, children, Post] at endEq
      subst y
      exact .intro (.intro _ (.intro rfl ok)) (fun _ final => final)

private def remaining : Cursor -> Prop
  | .complete => True
  | .live s cs => scan s cs = some .done

private theorem prepend {x y : Cursor} (h : Tick () x y) (next : remaining y) : remaining x := by
  cases h with
  | stop => rfl
  | @take s t op cs ok =>
    change (advance stdinCode s (descriptorEvent op)).bind (fun u => scan u cs) = some .done
    rw [ok]
    exact next

private theorem followed (s : State) (cs : Calls) (ok : scan s cs = some .done) :
    Flow.Run Tick Machine.script (.live s cs) .complete := by
  induction cs generalizing s with
  | nil =>
    change some s = some State.done at ok
    cases ok
    exact Flow.more (Flow.atom.mpr Tick.stop) Flow.done
  | cons op cs ih =>
    change (advance stdinCode s (descriptorEvent op)).bind (fun u => scan u cs) = some .done at ok
    cases h : advance stdinCode s (descriptorEvent op) with
    | none => rw [h] at ok; contradiction
    | some next =>
      rw [h] at ok
      exact Flow.more (Flow.atom.mpr (Tick.take h)) (ih next ok)

/-- The terminal marker is possible exactly at the SL trace endpoint. -/
theorem exact (cs : Calls) :
    Flow.Run Tick Machine.script (.live .start cs) .complete <-> Descriptors cs := by
  rw [descriptors_iff]
  refine .intro ?_ (followed _ _)
  intro h
  exact Flow.loopInduction (s := .atom ()) (fun x y => remaining y -> remaining x)
    (fun _ rest => rest) (fun _ _ _ head tail rest => prepend (Flow.atom.mp head) (tail rest))
    h trivial

theorem endpoints {cap n cs r} :
    Machine.Boundary machine (.session cap n cs r) (.live .start cs) .complete := by
  refine .mk rfl ?_
  intro y eq
  change y = .live .done [] at eq
  subst y
  exact .stop

theorem fromSession {cap n cs r} (h : Protocol.Admitted cap n cs r) :
    Flow.Run Tick Machine.script (.live .start cs) .complete :=
  Machine.travelFromSession laws endpoints h

end Gnosis.Verifier.Stream.Copy.Descriptor
