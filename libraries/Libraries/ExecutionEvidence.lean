import Libraries.Execution

/-! The execution witness is a tree of locally justified instruction
steps. A table contains separate lists of atomic steps and states. It
cannot assert a join, a branch choice, a loop or a complete path.
The Execution theory checks that the same tree fits the script. -/
namespace Gnosis.Libraries.Execution.Evidence
open Api Object
open Services (v0 v1 v2 v3 event)
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)

structure Table where
  atoms : List Data
  states : List Data

def atomCode (op x y : Data) := taggedCode 0 (.fork op (.fork x y))

variable {A X : Type} {step : A -> X -> X -> Prop}
  {label : A -> Data} {state : X -> Data}

structure Valid (step : A -> X -> X -> Prop) (label : A -> Data) (state : X -> Data)
    (t : Table) : Prop where
  atom : forall d, List.Mem d t.atoms ->
    exists op x y, step op x y /\ d = atomCode (label op) (state x) (state y)
  point : forall m, List.Mem m t.states -> exists x, m = state x

private def contains {G : Scope} (x : Expr G) : List Data -> Body slots G
  | [] => .no
  | d :: ds => .either (.equal x (.lit d)) (contains x ds)

private theorem contains_iff {G : Scope} {p : Program slots} {r : Inputs G}
    {x : Expr G} (ds : List Data) :
    Run p r (contains x ds) <-> List.Mem (x.get r) ds := by
  induction ds with
  | nil => constructor <;> intro h <;> cases h
  | cons d ds ih =>
    change _ <-> Membership.mem (d :: ds) (x.get r)
    rw [contains, Run.choice, Run.test, Expr.getLit, ih, List.mem_cons]
    rfl

def equation (t : Table) : Body slots [U] :=
  let branch (k : Nat) : Body slots [U] :=
    .someValue (.both (.equal v1 (event k v0)) (.call runSlot v0))
  let seq : Body slots [U] := .someValue (.someValue (.someValue
    (.both (.equal v3 (event 1 (.fork v2 (.fork v1 v0))))
      (.both (contains v2 t.states) (.both (.call runSlot v1) (.call runSlot v0))))))
  .either (contains v0 t.atoms)
    (.either (.equal v0 (event 4 .leaf)) (.either (branch 2) (.either (branch 3) seq)))

def theory (t : Table) : Program slots where
  body := fun {G} i => match G, i with
    | _, .here => equation t
    | _, .there j => nomatch j

abbrev Has (t : Table) (d : Data) := Holds (theory t) runSlot d

theorem peel (t : Table) (d : Data) :
    Has t d <->
    List.Mem d t.atoms \/ d = taggedCode 4 .leaf \/
    (exists a, d = taggedCode 2 a /\ Has t a) \/
    (exists b, d = taggedCode 3 b /\ Has t b) \/
    (exists m a b, d = taggedCode 1 (.fork m (.fork a b)) /\
      List.Mem m t.states /\ Has t a /\ Has t b) := by
  change Run _ (single _) (equation t) <-> _
  simp [equation, Run.choice, Run.test, Run.pair, Run.existsValue, Run.invoke, contains_iff,
    Expr.get, Expr.getLit, v0, v1, v2, v3, event, Services.tagTerm, Services.quote, Services.pair, Services.fork,
    taggedCode, single, Api.bind, Has]

/-- An arbitrary successful raw witness reconstructs typed leaves and
typed intermediate states. Connectivity is a separate obligation. -/
theorem decode {t : Table} (valid : Valid step label state t) (d : Data) (h : Has t d) :
    exists p : Proof step, d = p.code label state := by
  rcases (peel t d).mp h with leaf | stop | left | right | seq
  . let .intro op (.intro x (.intro y (.intro ok eq))) := valid.atom _ leaf
    exact .intro (.atom op x y ok) eq
  . exact .intro .stop stop
  . let .intro a (.intro eq sub) := left
    subst d
    let .intro p hp := decode valid a sub
    rw [hp]
    exact .intro (.left p) rfl
  . let .intro a (.intro eq sub) := right
    subst d
    let .intro p hp := decode valid a sub
    rw [hp]
    exact .intro (.right p) rfl
  . let .intro m (.intro a (.intro b (.intro eq (.intro hit (.intro l r))))) := seq
    subst d
    let .intro mid hm := valid.point _ hit
    let .intro p hp := decode valid a l
    let .intro q hq := decode valid b r
    rw [hm, hp, hq]
    exact .intro (.pair mid p q) rfl
termination_by sizeOf d
decreasing_by all_goals subst_vars; simp [taggedCode] <;> omega

private def Enough (t u : Table) :=
  (forall {d}, List.Mem d t.atoms -> List.Mem d u.atoms) /\
  (forall {m}, List.Mem m t.states -> List.Mem m u.states)

private theorem build (label : A -> Data) (state : X -> Data) (p : Proof step) :
    exists t, Valid step label state t /\
      forall u, Enough t u -> Has u (p.code label state) := by
  induction p with
  | atom op x y ok =>
    refine .intro (.mk [atomCode (label op) (state x) (state y)] [])
      (.intro (.mk ?_ (by intro _ hit; cases hit)) ?_)
    . intro d hit
      have eq := List.mem_singleton.mp hit
      exact .intro op (.intro x (.intro y (.intro ok eq)))
    . intro u inc
      exact (peel ..).mpr (.inl (inc.1 (.head _)))
  | stop =>
    refine .intro (.mk [] []) (.intro (.mk ?_ ?_) ?_)
    . intro _ hit; cases hit
    . intro _ hit; cases hit
    . intro u _
      exact (peel ..).mpr (.inr (.inl rfl))
  | left p ih =>
    let .intro t (.intro ok more) := ih
    exact .intro t (.intro ok (fun u inc =>
      (peel ..).mpr (.inr (.inr (.inl (.intro _ (.intro rfl (more u inc))))))))
  | right p ih =>
    let .intro t (.intro ok more) := ih
    exact .intro t (.intro ok (fun u inc =>
      (peel ..).mpr (.inr (.inr (.inr (.inl (.intro _ (.intro rfl (more u inc)))))))))
  | pair mid p q ih jh =>
    let .intro t (.intro a l) := ih
    let .intro v (.intro b r) := jh
    refine .intro (.mk (t.atoms ++ v.atoms) (state mid :: (t.states ++ v.states)))
      (.intro (.mk ?_ ?_) ?_)
    . intro d hit
      exact (List.mem_append.mp hit).elim (a.atom d) (b.atom d)
    . intro m hit
      cases hit with
      | head => exact .intro mid rfl
      | tail _ mem => exact (List.mem_append.mp mem).elim (a.point m) (b.point m)
    . intro u inc
      apply (peel ..).mpr
      refine .inr (.inr (.inr (.inr (.intro (state mid) (.intro (p.code label state)
        (.intro (q.code label state) (.intro rfl (.intro (inc.2 (.head _))
          (.intro (l u ?_) (r u ?_))))))))))
      . exact .intro (fun h => inc.1 (List.mem_append_left _ h))
          (fun h => inc.2 (.tail _ (List.mem_append_left _ h)))
      . exact .intro (fun h => inc.1 (List.mem_append_right _ h))
          (fun h => inc.2 (.tail _ (List.mem_append_right _ h)))

theorem encode (label : A -> Data) (state : X -> Data) (p : Proof step) :
    exists t, Valid step label state t /\ Has t (p.code label state) := by
  let .intro t (.intro ok f) := build label state p
  exact .intro t (.intro ok (f t (.intro (fun h => h) (fun h => h))))

theorem exact (step : A -> X -> X -> Prop) (label : A -> Data) (state : X -> Data) (d : Data) :
    (exists t, Valid step label state t /\ Has t d) <->
      exists p : Proof step, d = p.code label state := by
  constructor
  . intro h
    let .intro t (.intro ok yes) := h
    exact decode ok d yes
  . intro h
    let .intro p eq := h
    rw [eq]
    exact encode label state p

end Gnosis.Libraries.Execution.Evidence
