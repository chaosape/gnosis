import Compiler.IRSlice

/-! A region is specified by two labels, a write set, a partial input
frame, a partial output frame and an exact request trace. The proof uses
the real continuation at the second label, including its remaining fuel. -/
namespace Gnosis.Compiler.Machine.IR.Pattern

open Blocks.Frames (Bank view set)

structure Region where
  program : Module
  layout : Layout
  writes : Writes

structure Label (x : Layout) where
  id : Nat
  code : List Line
  found : seek id x.code = some code

def label (x : Layout) (i : Nat) : Except String {l : Label x // l.id = i} :=
  match h : seek i x.code with
  | some ls => .ok (.mk (.mk i ls h) rfl)
  | none => .error s!"missing label L{i}"

abbrev Row (A : Type) := List (Prod Nat A)
abbrev Frame := Row Word

def evaluateRow (r : Env) (xs : Row Value) : Frame :=
  xs.map (fun (i,v) => (i,value r v))

def slots : Row Value -> Slots
  | [] => empty
  | (i,v) :: tail => put (slots tail) i v

def Matches (x : Layout) (before : Frame) (b : Bank) :=
  b.size = x.slots.length /\ forall i w, List.Mem (i,w) before -> view b i = some w

variable {x : Layout} {r : Env} {b : Bank} {xs : Row Value}

theorem Matches.aligned (ok : Matches x (evaluateRow r xs) b) :
    Aligned x r (slots xs) b := by
  refine .intro ok.1 ?_
  induction xs with
  | nil => exact fun _ _ h => nomatch h
  | cons h tail ih =>
    let .mk i v := h
    intro j w read
    by_cases same : j = i
    . subst j
      have eq : v = w := by simpa [slots,put] using read
      subst w
      exact ok.2 i _ (.head _)
    . exact ih (.intro ok.1 (fun _ _ hit => ok.2 _ _ (.tail _ hit))) j w
        (by simpa [slots,put,same] using read)

theorem Matches.possible (s : Frame) (distinct : (s.map Prod.fst).Nodup)
    (inside : forall i, List.Mem i (s.map Prod.fst) -> i < x.slots.length) :
    exists b, Matches x s b := by
  induction s with
  | nil =>
    exact .intro (Array.replicate x.slots.length none) (.intro (by simp) (fun _ _ h => nomatch h))
  | cons h rest ih =>
    let .mk i v := h
    let .intro fresh tail := List.nodup_cons.mp distinct
    let .intro b frame := ih tail (fun _ m => inside _ (.tail _ m))
    refine .intro (set b i v) (.intro (by simp [Blocks.Frames.set,frame.1]) ?_)
    rw [Blocks.Frames.view_set _ (by rw [frame.1]; exact inside _ (.head _))]
    intro j w m
    cases m with
    | head => simp [store]
    | tail _ hit =>
      have neq : Ne j i := by
        intro eq
        exact fresh (by rw [<- eq]; exact List.mem_map.mpr (.intro (j,w) (.intro hit rfl)))
      simp [store,neq,frame.2 j w hit]

def covers (actual : Slots) :
    (target : Row Value) -> Except String (PLift (forall x r b, Aligned x r actual b ->
      Matches x (evaluateRow r target) b))
  | [] => .ok (.up (fun _ _ _ h => .intro h.1 (fun _ _ m => nomatch m)))
  | (i,v) :: tail => do
    if hit : actual i = some v then
      let .up rest <- covers actual tail
      return .up (by
        intro x r b ok
        refine .intro ok.1 ?_
        intro j w m
        cases m with
        | head => exact ok.2 i v hit
        | tail _ h => exact (rest x r b ok).2 j w h)
    throw s!"wrong value at slot {i}"

namespace Region

def run (g : Region) (l : Label g.layout) (b : Bank) (k : Nat) :=
  executeFrom g.program k g.layout b l.code

def Pass (g : Region) (a z : Label g.layout) (pre : Frame) (tape : List Event) (post : Frame) :=
  forall reserve, exists bound, forall b k, Matches g.layout pre b -> bound <= k ->
    exists b' j, Matches g.layout post b' /\ Preserved g.writes b b' /\ reserve <= j /\
      (g.run a b k).follow tape = some (g.run z b' j)

variable {g : Region} {a y z : Label g.layout} {pre mid post : Frame} {cs ds : List Event}

theorem Pass.trans (left : g.Pass a y pre cs mid) (right : g.Pass y z mid ds post) :
    g.Pass a z pre (cs ++ ds) post := by
  intro n
  let .intro need last := right n
  let .intro bound first := left need
  refine .intro bound ?_
  intro b k frame fuel
  let .intro u (.intro j (.intro ok (.intro keep (.intro enough step)))) := first b k frame fuel
  let .intro v (.intro i (.intro out (.intro same (.intro le tail)))) := last u j ok enough
  exact .intro v (.intro i (.intro out (.intro (keep.trans same) (.intro le
    (by rw [Trace.follow_append,step,Option.bind_some,tail])))))

def check (g : Region) (gas : Nat) (a z : Label g.layout) (pre : Row Value)
    (req : List Request) (post : Row Value) :
    Except String (PLift (forall r, g.Pass a z (evaluateRow r pre)
      (req.map (Request.event r)) (evaluateRow r post))) := do
  let part <- slice g.program gas g.writes g.layout (some z.id) (slots pre) empty a.code req
  if done : part.rest = [] then
    match out : part.out with
    | .finish _ => throw "returned before target label"
    | .visit actual =>
      let .up valid <- covers actual post
      return .up (by
        intro r n
        refine .intro (n + gas + 1) ?_
        intro b k frame fuel
        cases k with
        | zero => omega
        | succ j =>
          let .intro tr (.intro path finish) := part.sound r b (fun _ => none) n j
            frame.aligned (by intro _ _ h; contradiction) (by omega)
          rw [out] at finish
          let .intro l (.intro ls (.intro u (.intro i (.intro cut (.intro pos
            (.intro cells (.intro keep (.intro enough endAt)))))))) := finish
          cases Option.some.inj cut
          cases Option.some.inj (z.found.symm.trans pos)
          have same : req = part.used := by simpa only [done,List.append_nil] using part.split
          refine .intro u (.intro i (.intro (valid _ _ _ cells) (.intro keep (.intro enough ?_))))
          change (segment g.program (executeFrom g.program j) _ _ _ _).follow _ = _
          exact (congrArg _ (congrArg (List.map (Request.event r)) same)).trans
            (path.trans (congrArg some endAt)))
  throw "missing service call before target label"

end Region
end Gnosis.Compiler.Machine.IR.Pattern
