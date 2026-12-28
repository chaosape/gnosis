/-! A test of what a frame theorem needs from an arbitrary transition
    relation. No program semantics or correspondence with object rules
    is assumed. A state can carry a declaration history and a trace. -/

namespace Logic.TransitionFrame

variable {S W F E : Type}

structure System (S E : Type) where
  step : S -> E -> S -> Prop
  safe : S -> Prop

namespace System

inductive Run (l : System S E) : S -> List E -> S -> Prop where
  | nil (s : S) : Run l s [] s
  | cons {s t u : S} {e : E} {es : List E} : l.step s e t -> Run l t es u -> Run l s (e :: es) u

def Terminal (l : System S E) (s : S) : Prop := forall e t, l.step s e t -> False

/-- A fault must either violate safe or be an explicit bad outcome. The
    postcondition must reject blocked states if they are unacceptable. -/
def Partial (l : System S E) (post : S -> Prop) (s : S) : Prop :=
  forall es t, Run l s es t -> l.safe t /\ (l.Terminal t -> post t)

def Next (l : System S E) (t s : S) : Prop := exists e, l.step s e t

def Total (l : System S E) (post : S -> Prop) (s : S) : Prop :=
  l.Partial post s /\ Acc l.Next s

theorem noInfinite {l : System S E} {s : S} {post : S -> Prop} (ok : l.Total post s)
    (path : Nat -> S) (start : path 0 = s)
    (moves : forall i, l.Next (path (i+1)) (path i)) : False := by
  have impossible : forall t, Acc l.Next t -> forall i, path i = t -> False := by
    intro t acc
    induction acc with
    | intro _ _ ih =>
      intro i eq
      subst_vars
      exact ih _ (moves i) (i+1) rfl
  exact impossible s ok.2 0 start

end System

/-- A relation describes compatible decompositions. It can be partial and
    need not expose a list order or require a unique decomposition. -/
def Star (join : S -> F -> W -> Prop) (p : S -> Prop) (r : F -> Prop) (x : W) : Prop :=
  exists s f, join s f x /\ p s /\ r f

variable {l : System S E} {w : System W E} {join : S -> F -> W -> Prop}

/-- Each local step is still possible in the larger system. -/
def Lift (l : System S E) (w : System W E) (join : S -> F -> W -> Prop) : Prop :=
  forall {s f x}, join s f x -> forall {e t}, l.step s e t ->
    exists y, w.step x e y /\ join t f y

/-- Sufficient one-step obligations for a passive frame. The frame is fixed
    along the execution. The larger system can restrict local choices
    provided it cannot introduce a new terminal state or a new behavior. -/
structure Local (l : System S E) (w : System W E) (join : S -> F -> W -> Prop) : Prop where
  safe : forall {s f x}, join s f x -> l.safe s -> w.safe x
  progress : forall {s f x}, join s f x -> w.Terminal x -> l.Terminal s
  project : forall {s f x}, join s f x -> forall {e y}, w.step x e y ->
    exists t, l.step s e t /\ join t f y

theorem Lift.progress (lift : Lift l w join) {s f x} (j : join s f x)
    (done : w.Terminal x) : l.Terminal s := by
  intro e t step
  let .intro y h := lift j step
  exact done e y h.1

/-- Projection preserves the entire event list in its original order. -/
theorem Local.trace (law : Local l w join) {s f x y es} (j : join s f x)
    (run : w.Run x es y) : exists t, l.Run s es t /\ join t f y := by
  induction run generalizing s with
  | nil => exact .intro s (.intro (.nil s) j)
  | cons step _ ih =>
    let .intro t h := law.project j step
    let .intro u k := ih h.2
    exact .intro u (.intro (.cons h.1 k.1) k.2)

/-- Every framed step spends one local step. No fair scheduler is assumed. -/
theorem Local.termination (law : Local l w join) {s f x} (j : join s f x)
    (acc : Acc l.Next s) : Acc w.Next x := by
  induction acc generalizing x with
  | intro s _ ih =>
    constructor
    intro y move
    let .intro e step := move
    let .intro t h := law.project j step
    exact ih t (.intro e h.1) h.2

variable {p q : S -> Prop} {r : F -> Prop}

theorem Local.framePartial (law : Local l w join)
    (spec : forall s, p s -> l.Partial q s) :
    forall x, Star join p r x -> w.Partial (Star join q r) x := by
  intro x initial es y run
  let .intro s (.intro f h) := initial
  let .intro t k := law.trace h.1 run
  have good := spec s h.2.1 es t k.1
  exact .intro (law.safe k.2 good.1) (fun done =>
    .intro t (.intro f (.intro k.2 (.intro (good.2 (law.progress k.2 done)) h.2.2))))

theorem Local.frameTotal (law : Local l w join)
    (spec : forall s, p s -> l.Total q s) :
    forall x, Star join p r x -> w.Total (Star join q r) x := by
  intro x initial
  refine .intro (law.framePartial (p := p) (fun s h => (spec s h).1) x initial) ?_
  let .intro s (.intro _ h) := initial
  exact law.termination h.1 (spec s h.2.1).2

end Logic.TransitionFrame
