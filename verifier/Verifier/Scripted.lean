import Verifier.StatementCode

/-! Every supported evaluation observes the call list only through
receive. A successful run is insensitive to its unconsumed suffix. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language Primitive

inductive Scripted : {A : Type} -> Eval A -> Prop where
  | pureValue {A} (x : A) : Scripted (pure x)
  | fail {A} (msg : String) : Scripted (failEval (alpha := A) msg)
  | response (op : StreamOp) (args : List Value) : Scripted (receive op args)
  | bind {A B} {m : Eval A} {k : A -> Eval B} :
      Scripted m -> (forall v, Scripted (k v)) -> Scripted (m >>= k)

namespace Scripted

theorem replay {A : Type} {m : Eval A} (h : Scripted m) {cs : Calls} {x : A}
    {t : RuntimeState} (run : Success m {remainingCalls := cs} x t) :
    exists used, cs = used ++ t.remainingCalls /\
      forall tail, Success m {remainingCalls := used ++ tail} x {remainingCalls := tail} := by
  induction h generalizing cs t with
  | pureValue a =>
    let .intro val same := (pure_iff ..).mp run
    subst x; subst t
    exact .intro [] (.intro rfl (fun _ => rfl))
  | fail => exact ((fail_iff ..).mp run).elim
  | response op args =>
    let .intro ty (.intro rest (.intro input eq)) := (receive_iff ..).mp run
    subst t
    refine .intro [.mk op args x] (.intro ((take_iff ..).mp input) ?_)
    intro tail
    exact (receive_iff ..).mpr (.intro ty (.intro tail (.intro ((take_iff ..).mpr rfl) rfl)))
  | bind _ _ left right =>
    let .intro v (.intro mid (.intro first last)) := (bind_iff ..).mp run
    let .intro a (.intro split one) := left first
    have frame : mid = {remainingCalls := mid.remainingCalls} := by
      have same := one mid.remainingCalls
      rw [<- split] at same
      exact (Prod.mk.inj (first.symm.trans same)).2
    rw [frame] at last
    let .intro b (.intro rest two) := right v last
    refine .intro (a ++ b) (.intro (by rw [split, rest, List.append_assoc]) ?_)
    intro tail
    rw [List.append_assoc]
    exact (bind_iff ..).mpr (.intro v (.intro _ (.intro (one _) (two tail))))

theorem trim {A : Type} {m : Eval A} (h : Scripted m) {used rest : Calls} {x : A}
    (run : Success m {remainingCalls := used ++ rest} x {remainingCalls := rest}) :
    Success m {remainingCalls := used} x {} := by
  let .intro cs (.intro eq ok) := h.replay run
  have same : used = cs := List.append_cancel_right eq
  subst cs
  simpa using ok []

theorem receiveFailure {msg : String} {op : StreamOp} {args : List Value}
    {start stop : RuntimeState} (h : (receive op args).run start = (.error msg, stop)) :
    stop = start := by
  rw [receive, runBind] at h
  have read : (get : Eval RuntimeState).run start = (.ok start, start) := rfl
  rw [read] at h
  cases x : start.remainingCalls with
  | nil => simp only [x] at h; cases h; rfl
  | cons e rest =>
    simp only [x] at h
    split at h
    . cases h; rfl
    . rw [runBind, requireValue] at h
      by_cases eq : valueOfType op.signature.result e.result = true
      . rw [ite_eq_left eq, runPure] at h; cases h
      . rw [ite_eq_right eq] at h; cases h; rfl

/-- A malformed next record leaves all replies in place. This is an
error in supplied evidence, separate from a failing service result. -/
def Rejected (rest : Calls) (msg : String) :=
  Not (rest = []) /\ exists op args, (receive op args).run {remainingCalls := rest} =
    (.error msg, {remainingCalls := rest})

/-- At a failure, either no replacement suffix changes the failure or
one particular receive explains every rejected replacement. -/
def Site {A : Type} (m : Eval A) (used rest : Calls) (msg : String) :=
  (forall tail, m.run {remainingCalls := used ++ tail} =
    (.error msg, {remainingCalls := tail})) \/
  exists op args, (receive op args).run {remainingCalls := rest} =
    (.error msg, {remainingCalls := rest}) /\
    forall tail reason, (receive op args).run {remainingCalls := tail} =
      (.error reason, {remainingCalls := tail}) ->
      m.run {remainingCalls := used ++ tail} = (.error reason, {remainingCalls := tail})

private theorem Site.transport {A B : Type} {m : Eval A} {n : Eval B}
    {a b rest : Calls} {msg : String} (h : Site m a rest msg)
    (same : forall tail reason, m.run {remainingCalls := a ++ tail} =
      (.error reason, {remainingCalls := tail}) ->
      n.run {remainingCalls := b ++ tail} = (.error reason, {remainingCalls := tail})) :
    Site n b rest msg := by
  rcases h with fixed | call
  . exact .inl (fun tail => same _ _ (fixed tail))
  . let .intro op (.intro args (.intro failed other)) := call
    exact .inr (.intro op (.intro args (.intro failed
      (fun tail reason bad => same _ _ (other tail reason bad)))))

theorem site {A : Type} {m : Eval A} (h : Scripted m) {cs : Calls} {msg : String}
    {last : RuntimeState} (run : m.run {remainingCalls := cs} = (.error msg, last)) :
    exists used, cs = used ++ last.remainingCalls /\
      last = {remainingCalls := last.remainingCalls} /\ Site m used last.remainingCalls msg := by
  induction h generalizing cs with
  | pureValue => cases run
  | fail text =>
    change ((Except.error text : Except String _), ({remainingCalls := cs} : RuntimeState)) = _ at run
    cases run
    exact .intro [] (.intro rfl (.intro rfl (.inl (fun _ => rfl))))
  | response op args =>
    have same := receiveFailure run
    subst last
    exact .intro [] (.intro rfl (.intro rfl (.inr (.intro op
      (.intro args (.intro run (fun _ _ bad => bad)))))))
  | @bind A B first next shape _ left right =>
    rw [runBind] at run
    generalize hit : first.run {remainingCalls := cs} = pair at run
    cases pair with
    | mk result mid =>
      cases result with
      | error err =>
        cases run
        let .intro a (.intro split (.intro frame failure)) := left hit
        refine .intro a (.intro split (.intro frame (failure.transport ?_)))
        intro tail reason stop
        rw [runBind, stop]
      | ok v =>
        let .intro a (.intro split head) := shape.replay hit
        have frame : mid = {remainingCalls := mid.remainingCalls} := by
          have original := head mid.remainingCalls
          rw [<- split] at original
          exact (Prod.mk.inj (hit.symm.trans original)).2
        change (next v).run mid = _ at run
        rw [frame] at run
        let .intro b (.intro tail (.intro final failure)) := right v run
        refine .intro (a ++ b) (.intro (by rw [split, tail, List.append_assoc])
          (.intro final (failure.transport ?_)))
        intro extra reason stop
        have one := head (b ++ extra)
        unfold Success at one
        rw [List.append_assoc, runBind, one]
        exact stop

/-- Retain the consumed effects even when the computation fails. Removing
an unused suffix either preserves the error or exposes the first request
whose next record was rejected. -/
theorem stopped {A : Type} {m : Eval A} (h : Scripted m) {cs : Calls} {msg : String}
    {last : RuntimeState} (run : m.run {remainingCalls := cs} = (.error msg, last)) :
    exists used diagnostic, cs = used ++ last.remainingCalls /\
      last = {remainingCalls := last.remainingCalls} /\
      m.run {remainingCalls := used} = (.error diagnostic, {}) /\
      (msg = diagnostic \/ Rejected last.remainingCalls msg) := by
  let .intro used (.intro split (.intro frame why)) := h.site run
  rcases why with constant | call
  . have stop := constant []
    rw [List.append_nil] at stop
    exact .intro used (.intro msg (.intro split (.intro frame (.intro stop (.inl rfl)))))
  . let .intro op (.intro args (.intro bad more)) := call
    have stop := more [] s!"missing stream evidence for {op.signature.name}" rfl
    rw [List.append_nil] at stop
    refine .intro used (.intro _ (.intro split (.intro frame (.intro stop ?_))))
    cases eq : last.remainingCalls with
    | nil => rw [eq] at bad; cases bad; exact .inl rfl
    | cons => rw [eq] at bad; exact .inr (.intro (by intro same; cases same)
        (.intro op (.intro args bad)))

private theorem require (ty : Ty) (v : Value) : Scripted (requireValue ty v) := by
  unfold requireValue
  split <;> first | apply pureValue | apply fail

private theorem unary (op : UnOp) (a : Value) : Scripted (evalUnary op a) := by
  cases op <;> cases a <;> first | apply pureValue | apply fail

private theorem binary (op : BinOp) (a b : Value) : Scripted (evalBinary op a b) := by
  cases op <;> cases a <;> cases b <;> first | apply pureValue | apply fail

theorem expressions (p : Program) (env : EvalEnv) (fuel : Nat) :
    (forall e, StreamOnly e -> Scripted (evalExpr {} p env fuel e)) /\
    (forall es, StreamArgs es -> Scripted (evalExprList {} p env fuel es)) := by
  induction fuel with
  | zero =>
    constructor
    . intro e _; rw [evalExpr]; apply fail
    . intro es _; cases es <;> rw [evalExprList] <;> first | apply pureValue | apply fail
  | succ n ih =>
    constructor
    . intro e scope
      cases e <;> rw [evalExpr]
      case var x => split <;> first | apply pureValue | apply fail
      case unary => exact bind (ih.1 _ scope) (unary _)
      case binary => exact bind (ih.1 _ scope.1) (fun a => bind (ih.1 _ scope.2) (binary _ a))
      case stream => exact bind (ih.2 _ scope) (response _)
      case builtin => contradiction
      all_goals apply pureValue
    . intro es scope
      cases es with
      | nil => rw [evalExprList]; apply pureValue
      | cons =>
        rw [evalExprList]
        exact bind (ih.1 _ scope.1) (fun _ => bind (ih.2 _ scope.2) (fun _ => pureValue _))

theorem statements (p : Program) (fuel : Nat) :
    forall {ty : Ty} (s : Stmt) (env : EvalEnv), Statement.Supported s ->
      Scripted (evalStmt {} p ty env fuel s) := by
  induction fuel with
  | zero => intro _ s env _; rw [evalStmt]; apply fail
  | succ fuel ih =>
    intro ty s env scope
    have term := (expressions p env fuel).1
    cases s <;> rw [evalStmt]
    case unresolved => contradiction
    case invoke =>
      refine bind (term _ scope.1) (fun _ => bind (term _ scope.2.1) (fun _ =>
        bind (ih _ _ scope.2.2.1) ?_))
      intro result
      cases result with
      | continued => apply fail
      | returned => exact bind (ih _ _ scope.2.2.2) (fun _ => pureValue _)
    case discard e =>
      change Scripted ((evalExpr {} p env fuel e >>= fun _ => pure ()) >>= fun _ =>
        (pure (.continued env) : Eval EvalResult))
      exact bind (bind (term _ scope) (fun _ => pureValue _)) (fun _ => pureValue _)
    case bind =>
      exact bind (term _ scope.1) (fun _ => bind (ih _ _ scope.2) (fun _ => pureValue _))
    case assign =>
      refine bind (term _ scope) ?_
      intro v
      split <;> first | apply pureValue | apply fail
    case effect => exact bind (term _ scope.1) (fun _ => ih _ _ scope.2)
    case ite =>
      refine bind (term _ scope.1) ?_
      intro v
      cases v <;> try apply fail
      rename_i b
      cases b
      . exact ih _ _ scope.2.2
      . exact ih _ _ scope.2.1
    case seq =>
      refine bind (ih _ _ scope.1) ?_
      intro v
      cases v with
      | continued => exact ih _ _ scope.2
      | returned => apply pureValue
    case whileDo c body after =>
      let .intro guard (.intro inside last) := scope
      suffices forall n env,
          Scripted (evalStmt.loop {} p ty fuel c body after n env) from this fuel env
      intro n
      induction n with
      | zero => intro env; rw [evalStmt.loop.eq_1]; apply fail
      | succ n again =>
        intro current
        rw [evalStmt.loop.eq_2]
        refine bind ((expressions p current fuel).1 _ guard) ?_
        intro v
        cases v <;> try apply fail
        rename_i b
        cases b with
        | false => exact ih _ _ last
        | true =>
          refine bind (ih _ _ inside) ?_
          intro r
          cases r with
          | continued => exact again _
          | returned => apply pureValue

    next => -- local slot
      exact bind (term _ scope.1) (fun a => bind (require _ a)
        (fun _ => bind (ih _ _ scope.2) (fun _ => pureValue _)))
    next => -- return
      exact bind (term _ scope) (fun a => bind (require _ a) (fun _ => pureValue _))

end Scripted

end Gnosis.Verifier.Stream
