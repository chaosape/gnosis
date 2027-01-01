import Compiler.HeapReplay

/-! A prefix need not return, satisfy a source specification, or even
come from the compiler. Every accepted prefix still has an SL path. -/
namespace Gnosis.Compiler.HeapIR
open Machine Gnosis.Language Gnosis.Libraries.Memory Allocator

inductive Prefix : State -> Trace Word -> List Machine.Event -> List Effects.Event ->
    State -> Trace Word -> Prop where
  | stop {s tr} : Prefix s tr [] [] s tr
  | ask {s t sym args k r tape log rest} : respond s sym args = some r ->
      Prefix r.state (k r.value) tape log t rest ->
      Prefix s (.ask sym args k) (.mk sym args r.value :: tape) (r.log.toList ++ log) t rest

def Clean (s : State) :=
  s.phase = .closed -> Memory.Source.Clean s.heap /\ s.blobs = #[]

def Tracks (s t : State) (es : List Effects.Event) :=
  s.limit = t.limit /\ Effects.services es ++ t.pending = s.pending /\
    replay s.limit s.heap (Effects.allocations es) = some t.heap /\ (Clean s -> Clean t)

variable {s t u : State} {tr rest : Trace Word} {tape : List Machine.Event}
    {log : List Effects.Event} {w : Word}

private theorem step {a : Action} {r : Result} (ok : transition s a = some r) :
    Tracks s r.state r.log.toList := by
  cases a <;> simp only [transition] at ok
  all_goals repeat' first | split at ok | contradiction
  all_goals cases ok <;> simp_all [Tracks,Clean,Memory.Source.Clean,Effects.services,Effects.allocations,replay]
  all_goals grind

private theorem prepend {sym args r} (ok : respond s sym args = some r)
    (tail : Tracks r.state t log) : Tracks s t (r.log.toList ++ log) := by
  let .intro a (.intro _ next) := Option.bind_eq_some_iff.mp ok
  let .intro limit (.intro calls (.intro heap clean)) := step next
  let .intro eq (.intro pending (.intro last final)) := tail
  have services : Effects.services (r.log.toList ++ log) =
      Effects.services r.log.toList ++ Effects.services log := List.filterMap_append
  have allocations : Effects.allocations (r.log.toList ++ log) =
      Effects.allocations r.log.toList ++ Effects.allocations log := List.filterMap_append
  refine .intro (limit.trans eq) (.intro ?_ (.intro ?_ (fun h => final (clean h))))
  . rw [services,List.append_assoc,pending,calls]
  . rw [allocations]
    rw [<- limit] at last
    cases h : r.log with
    | none => simp [h,Effects.allocations,replay] at heap; rw [heap]; exact last
    | some e =>
      cases e with
      | service => simp [h,Effects.allocations,replay] at heap; rw [heap]; exact last
      | memory record =>
        let .mk op reply := record
        rw [h] at heap
        change replay _ _ [(op,reply)] = _ at heap
        let .intro v (.intro head done) := (replay_cons ..).mp heap
        cases Option.some.inj (show some v = some r.state.heap from done)
        exact (replay_cons ..).mpr (.intro _ (.intro head last))

theorem Prefix.tracks (p : Prefix s tr tape log t rest) : Tracks s t log := by
  induction p with
  | stop => exact .intro rfl (.intro rfl (.intro rfl id))
  | ask h _ ih => exact prepend h ih

theorem Drives.prefix (d : Drives s tr tape log t w) : Prefix s tr tape log t (.done w) := by
  induction d with
  | done => exact .stop
  | ask h _ ih => exact .ask h ih

theorem Prefix.later {tr' : Trace Word} (p : Prefix s tr tape log t rest)
    (more : IR.Extends tr tr') : exists rest', Prefix s tr' tape log t rest' := by
  induction p generalizing tr' with
  | stop => exact .intro _ .stop
  | ask h _ ih =>
    cases more with
    | ask next =>
      let .intro rest' later := ih (next _)
      exact .intro rest' (.ask h later)

theorem Prefix.before {events es} (p : Prefix s tr tape log t rest)
    (d : Drives s tr events es u w) :
    exists suffix tail, events = tape ++ suffix /\ es = log ++ tail /\
      Drives t rest suffix tail u w := by
  induction p generalizing events es with
  | stop => exact .intro _ (.intro _ (.intro rfl (.intro rfl d)))
  | ask h _ ih =>
    cases d with
    | ask h' next =>
      cases Option.some.inj (h.symm.trans h')
      let .intro suffix (.intro tail (.intro xs (.intro ys later))) := ih next
      exact .intro suffix (.intro tail (.intro (by rw [xs]; rfl)
        (.intro (by rw [ys,List.append_assoc]) later)))

/-- Even at smaller fuel, every accepted prefix agrees with the completed
transcript. No completeness or termination premise on the prefix. -/
theorem Executes.prefixes {limit calls input result heap es m}
    (ex : Executes m limit input calls es heap result) :
    exists events, forall n tape log t rest, Prefix (start limit calls)
      (IR.execute m entry [.w64 input.toBitVec] n) tape log t rest ->
      exists suffix tail, events = tape ++ suffix /\ es = log ++ tail := by
  let .intro j (.intro events (.intro last (.intro run _))) := ex
  refine .intro events ?_
  intro n tape log t rest pre
  let .intro _ later := pre.later (IR.executeLater _ _ _ (Nat.le_max_left n j))
  let .intro suffix (.intro tail (.intro a (.intro b _))) :=
    later.before (Drives.later run (IR.executeLater _ _ _ (Nat.le_max_right n j)))
  exact .intro suffix (.intro tail (.intro a b))

theorem Prefix.resources {limit calls} (p : Prefix (start limit calls) tr tape log t rest) :
    Effects.services log ++ t.pending = calls /\
    (forall g d, (Memory.context []).Perm g -> (Memory.context t.heap).Perm d ->
      Memory.Path limit [] g (Effects.allocations log) t.heap d) /\
    (t.phase = .closed -> (forall id, lookup t.heap id = none) /\ t.blobs = #[]) := by
  let .intro _ (.intro calls (.intro heap closed)) := p.tracks
  refine .intro calls (.intro ?_ ?_)
  . intro g d before after
    apply (Memory.path_iff before after).mpr
    rw [trace_iff]
    exact heap
  . intro h
    let .intro empty released := closed (by simp [Clean,start]) h
    exact .intro (Memory.Source.cleanup empty) released

end Gnosis.Compiler.HeapIR
