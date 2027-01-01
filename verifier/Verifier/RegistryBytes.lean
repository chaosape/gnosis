import Verifier.Unlink

/-! Thread a single image of link and id fields through a finite
registry execution. Other header fields and payloads are modeled
separately. Allocation installs a node at a granted address. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes
open Gnosis.Runtime.Registry Gnosis.Language
open Gnosis.Runtime.Window (Block)

variable {a : Layout} {s t : State} {h : Image} {n limit : Nat} {c : StreamCall}
  {loc : Location} {owner : Nat} {xs : Chain}

def install (h : Image) (base token : Nat) : Option Image := do
  let (_,p) <- inspect h none
  return fun j =>
    if j = none then some (pack none (0,base))
    else if j = some base then some (pack j (token,p)) else h j

private theorem redirect {m m' : Store} {to : Location} {k : Nat}
    (old : Models a m loc owner xs) (first : m' to = some (k,head a xs))
    (same : forall j, List.Mem j (slots a xs) -> m' j = m j) :
    Models a m' to k xs := by
  cases xs with
  | nil => exact first
  | cons x xs => exact .intro first (.intro old.2.1 (old.2.2.frame same))

theorem insert (ok : Placed a s) (image : Models a (inspect h) none 0 s.nodes)
    (room : Room a s n) (fits : s.issued+1 < 2^64) :
    exists out, install h (a (s.issued+1)) (s.issued+1) = some out /\
      Models a (inspect out) none 0 (push s n).nodes := by
  let i := s.issued+1
  have size : a i < 2^64 := by
    have bound := room.1.bounded
    unfold sizeMax at bound
    unfold i
    omega
  have start := image.first
  unfold install
  rw [start]
  refine .intro _ (.intro rfl (.intro ?_ (.intro room.1.nonnull ?_)))
  . simpa [inspect,i] using roundTrip (loc := none) (by decide) size (fun _ => rfl)
  . apply redirect image
    . simp only [inspect,Option.bind_some,not_false_eq_true,
        reduceCtorEq,ite_eq_right,ite_true]
      exact roundTrip fits (loadBound start) (by simp)
    . intro j mem
      let .intro x (.intro hit eq) := List.mem_map.mp mem
      subst j
      have different : Not (a x.1 = a i) := by
        intro clash
        apply room.2 x.1 x.2 (present ok.tokens.1 hit) (a x.1)
        . unfold region headerSize; omega
        . rw [clash]
          unfold region headerSize i
          omega
      unfold i at different
      simp [inspect, different]

private theorem contents {out : Image} {k : Nat} {b : Block} (h : Models a (inspect out) loc owner xs) :
    Models a (inspect out) loc owner (edit k (some b) xs) := by
  induction xs generalizing loc owner with
  | nil => exact h
  | cons x xs ih =>
    let .mk i d := x
    rw [edit]
    split
    . exact h
    . exact .intro h.1 (.intro h.2.1 (ih h.2.2))

def Change (a : Layout) (s : State) (h : Image) (x : Command) (t : State) (out : Image) :=
  match x with
  | .alloc _ => install h (a (s.issued+1)) (s.issued+1) = some out
  | .free i => exists u, release h i s.nodes.length = some (u,out) /\ Released a s t i h u out /\
      C.run Gnosis.Runtime.Registry.Unlink.body h i s.nodes.length = Except.ok out /\
      C.run Gnosis.Runtime.Registry.Unlink.body out i (t.nodes.length+1) = Except.error C.Error.abort
  | _ => out = h

theorem advance {x : Command} (ok : Placed a s) (image : Models a (inspect h) none 0 s.nodes)
    (move : step limit s x = some (c,t)) (grant : Permitted a s x) :
    exists out, Change a s h x t out /\ Models a (inspect out) none 0 t.nodes := by
  cases x with
  | alloc n =>
    simp [step] at move
    have bound := (allowed ..).mp move.1.2.2
    rw [<- move.2.2]
    exact insert ok image grant (by omega)
  | free i =>
    let .intro u (.intro out (.intro eq result)) := free ok image move
    exact .intro out (.intro (.intro u (.intro eq (.intro result
      (.intro (C.release_ok eq result) (C.abort result.chain result.retired))))) result.chain)
  | refuse n =>
    simp [step] at move
    rw [<- move.2]
    exact .intro h (.intro rfl image)
  | read fd i n bs r =>
    simp [step, Option.bind_eq_some_iff] at move
    let .intro _ (.intro b (.intro hit (.intro d (.intro got (.intro _ eq))))) := move
    subst t
    exact .intro h (.intro rfl (contents image))
  | load i off | write _ i off _ _ =>
    simp [step, Option.bind_eq_some_iff] at move
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ eq))))) := move
    subst t
    exact .intro h (.intro rfl image)

/-- Adjacent steps share the same byte image, including the addresses
of all surviving nodes. Each link in the run records the actual call. -/
inductive Run (a : Layout) (limit : Nat) :
    State -> Image -> List Command -> Calls -> State -> Image -> Prop where
  | done {s : State} {h : Image} : Models a (inspect h) none 0 s.nodes -> Run a limit s h [] [] s h
  | next {s mid t : State} {h post out : Image} {x : Command} {c : StreamCall} {xs : List Command} {cs : Calls} :
      Placed a s -> Models a (inspect h) none 0 s.nodes ->
      step limit s x = some (c,mid) -> Permitted a s x -> Change a s h x mid post ->
      Run a limit mid post xs cs t out -> Run a limit s h (x :: xs) (c :: cs) t out

theorem execute {xs : List Command} {cs : Calls}
    (ok : Placed a s) (image : Models a (inspect h) none 0 s.nodes)
    (path : run limit s xs = some (cs,t)) (grants : Grants a limit s xs) :
    exists out, Run a limit s h xs cs t out /\ Models a (inspect out) none 0 t.nodes := by
  induction xs generalizing s h cs with
  | nil =>
    simp [run] at path
    cases path.1
    cases path.2
    exact .intro h (.intro (.done image) image)
  | cons x xs ih =>
    simp only [run,bind,Option.bind_eq_some_iff] at path
    let .intro pair (.intro move rest) := path
    let .mk c mid := pair
    let .intro more (.intro tail eq) := rest
    let .mk events last := more
    cases eq
    have allow := grants c mid move
    let .intro post (.intro updated valid) := advance ok image move allow.1
    let .intro out (.intro later final) := ih (Physical.preserve ok move allow.1) valid tail allow.2
    exact .intro out (.intro (.next ok image move allow.1 updated later) final)

end Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes

namespace Gnosis.Verifier.Stream.Schedule
open WindowAdapter Linked.Physical Symbolic.Resource

/-- Every accepted schedule has one consistent byte realization of the
link fields, from the null head through every grant and unlink back to
a null head, with the same calls as its SL memory projection. -/
theorem checkedRegistry {argc : Nat} {cs : Calls} {ok : PLift (Legal argc cs)}
    (pass : check argc cs = .ok ok) :
    exists xs t out, Links.Bytes.Run spaced ceiling {} (Links.Bytes.initial spaced [])
      xs (cs.filter memory) t out /\ t.nodes = [] /\
      Links.Bytes.inspect out none = some (0,0) /\
      exists dev, Transfer ceiling (cs.filter memory) dev /\
        t.history = dev.history /\ Represents (Linked.abstractState t) dev := by
  let .intro xs (.intro t (.intro path (.intro grants (.intro _ (.intro empty rest))))) :=
    checkedPlacement pass
  have start : Placed spaced {} := by
    refine .mk Linked.initial ?_ ?_
    . intro i b hit; cases hit
    . intro i b j d hit; cases hit
  let .intro out (.intro history final) := Links.Bytes.execute start
    (Links.Bytes.initialModels start (by decide)) path grants
  rw [empty] at final
  exact .intro xs (.intro t (.intro out (.intro history (.intro empty (.intro final rest)))))

end Gnosis.Verifier.Stream.Schedule
