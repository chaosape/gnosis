import Language.MemorySteps
import Libraries.Memory.Trace

namespace Gnosis.Language.Memory

open Gnosis.Libraries.Memory

open ProgramMachine.Linear (Context Replace)
open Allocator (Request Reply Record StepQuery TraceQuery)

/-- The part of the finite context touched by each operation. Resize
has one public transition. Its temporary retired table is private. -/
def Footprint (h : Heap) (op : Request) (t : Heap) (r : Reply) (used made : Context) : Prop :=
  match op, r with
  | .malloc n, .address q =>
    used = [frontier h] /\ made = frontier t :: block q.id (some (List.replicate n none))
  | .calloc c w, .address q =>
    used = [frontier h] /\
    made = frontier t :: block q.id (some (List.replicate (c * w) (some 0)))
  | .free p, .done =>
    exists old, lookup h p.id = some old /\ used = block p.id (some old) /\ made = []
  | .realloc p n, .address q =>
    exists old, lookup h p.id = some old /\ used = block p.id (some old) ++ [frontier h] /\
      made = frontier t :: block q.id (some (resized old n))
  | .read p n, .bytes bs =>
    bs.length = n /\ used = region p.id p.offset (initialized bs) /\ made = used
  | .write p bs, .done =>
    exists old : Bytes, old.length = bs.length /\ used = region p.id p.offset old /\
      made = region p.id p.offset (initialized bs)
  | _, _ => False

private theorem combineResize {u x y g m d : Context}
    (release : Replace u [] g m) (allocate : Replace x y m d) :
    Replace (u ++ x) y g d := by
  let .intro f (.intro pre rest) := release
  let .intro r (.intro first last) := allocate
  refine .intro r (.intro ?_ last)
  rw [List.append_assoc]
  exact pre.trans ((rest.symm.trans first).append_left u)

variable {limit : Nat} {h t : Heap} {g d : Context} {op : Request} {r : Reply}

private theorem footprint (ok : Allocator.perform limit h op = some (t,r)) :
    exists u v, Footprint h op t r u v /\ Replace u v (context h) (context t) := by
  cases op <;> simp only [Allocator.perform, Option.map_eq_some_iff] at ok
  case malloc n =>
    let .intro (heap, q) (.intro run eq) := ok
    cases eq
    exact .intro _ (.intro _ (.intro (.intro rfl rfl) (malloc_context run).2.2.2))
  case calloc c w =>
    let .intro (heap, q) (.intro run eq) := ok
    cases eq
    exact .intro _ (.intro _ (.intro (.intro rfl rfl) (calloc_context run).2.2))
  case free p =>
    let .intro heap (.intro run eq) := ok
    cases eq
    let .intro old (.intro live change) := free_context run
    exact .intro _ (.intro _ (.intro (.intro old (.intro live (.intro rfl rfl))) change))
  case realloc p n =>
    let .intro (heap, q) (.intro run eq) := ok
    cases eq
    let .intro _ (.intro old (.intro gone (.intro live (.intro freed result)))) :=
      realloc_exact.mp run
    let .intro src (.intro hit release) := free_context freed
    rw [live] at hit
    cases hit
    let .intro a b := Prod.mk.inj result
    subst heap q
    have allocate := issue_context gone (resized old n)
    have size := (retired freed).2.1
    rw [show frontier gone = frontier h by simp [frontier, next, size]] at allocate
    exact .intro _ (.intro _ (.intro (.intro old (.intro live (.intro rfl rfl)))
      (combineResize release allocate)))
  case read p n =>
    let .intro bs (.intro run eq) := ok
    cases eq
    exact .intro _ (.intro _ (.intro (.intro (read_safe run).1 (.intro rfl rfl))
      (read_context run .rfl)))
  case write p bs =>
    let .intro heap (.intro run eq) := ok
    cases eq
    let .intro old (.intro len change) := write_context run .rfl .rfl
    exact .intro _ (.intro _ (.intro (.intro old (.intro len (.intro rfl rfl))) change))

/-- The SL query selects a legal action. The footprint and common frame
account for its resources up to multiset exchange. -/
def Transition (limit : Nat) (h : Heap) (g : Context) (op : Request)
    (t : Heap) (d : Context) (r : Reply) :=
  (context h).Perm g /\ (context t).Perm d /\ StepQuery limit h op t r /\
    exists u v, Footprint h op t r u v /\ Replace u v g d

theorem transition_iff (pre : (context h).Perm g) (post : (context t).Perm d) :
    Transition limit h g op t d r <-> Allocator.perform limit h op = some (t,r) := by
  constructor
  . exact fun ok => (Allocator.step_iff ..).mp ok.2.2.1
  . intro ok
    let .intro u (.intro v (.intro shape change)) := footprint ok
    exact .intro pre (.intro post (.intro ((Allocator.step_iff ..).mpr ok)
      (.intro u (.intro v (.intro shape (change.exchange pre post))))))

inductive Path (limit : Nat) : Heap -> Context -> List Record -> Heap -> Context -> Prop where
  | done {h : Heap} {g d : Context} : (context h).Perm g -> (context h).Perm d -> Path limit h g [] h d
  | cons {h u t : Heap} {g m d : Context} {op : Request} {r : Reply} {es : List Record} : Transition limit h g op u m r ->
      Path limit u m es t d -> Path limit h g ((op,r) :: es) t d

theorem path_iff {es : List Record} (pre : (context h).Perm g) (post : (context t).Perm d) :
    Path limit h g es t d <-> TraceQuery limit h es t := by
  rw [Allocator.trace_iff]
  induction es generalizing h g with
  | nil =>
    constructor
    . intro path; cases path; rfl
    . intro done; cases done; exact .done pre post
  | cons head es ih =>
    cases head
    rw [Allocator.replay_cons]
    constructor
    . intro path
      cases path with
      | cons first rest =>
        exact .intro _ (.intro ((transition_iff pre first.2.1).mp first)
          ((ih first.2.1).mp rest))
    . intro ok
      let .intro u (.intro first rest) := ok
      exact .cons ((transition_iff pre .rfl).mpr first) ((ih .rfl).mpr rest)

end Gnosis.Language.Memory
