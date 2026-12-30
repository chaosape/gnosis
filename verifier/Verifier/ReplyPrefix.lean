import Verifier.EntryAgreement

/-! Truncating the stream of replies of a successful interpreter run
either leaves the cut in the unconsumed suffix or stops at the first
missing operation. The latter is an interpreter diagnostic, not an
operating system error or an observation of elapsed time. -/
namespace Gnosis.Verifier.Stream.ReplyPrefix
open Gnosis.Language Primitive

def missing (c : StreamCall) := s!"missing stream evidence for {c.op.signature.name}"

def Stable {A : Type} (m : Eval A) : Prop :=
  forall (cs : Calls) c tail v t,
    Success m {remainingCalls := cs ++ c :: tail} v t ->
    (exists rest, t = {remainingCalls := rest ++ c :: tail} /\
      Success m {remainingCalls := cs} v {remainingCalls := rest}) \/
    m.run {remainingCalls := cs} = (.error (missing c), {})

variable {A B : Type} {p : Program} {env : EvalEnv}

private theorem pureValue (x : A) : Stable (pure x) := by
  intro cs c tail v t h
  let .intro eq fin := (pure_iff ..).mp h
  subst v
  exact .inl (.intro cs (.intro fin rfl))

private theorem fail (msg : String) : Stable (failEval (alpha := A) msg) :=
  fun _ _ _ _ _ h => ((fail_iff ..).mp h).elim

private theorem bind {m : Eval A} {f : A -> Eval B}
    (left : Stable m) (right : forall v, Stable (f v)) : Stable (m >>= f) := by
  intro cs c tail v t ok
  let .intro a (.intro mid (.intro one two)) := (bind_iff ..).mp ok
  rcases left cs c tail _ _ one with before | stopped
  . let .intro rest (.intro eq step) := before
    subst mid
    rcases right a rest c tail _ _ two with done | stopped
    . let .intro last (.intro endState result) := done
      exact .inl (.intro last (.intro endState ((bind_iff ..).mpr (.intro a (.intro _ (.intro step result))))))
    . unfold Success at step
      exact .inr (by rw [runBind, step]; exact stopped)
  . exact .inr (by rw [runBind, stopped])

private theorem require (ty : Ty) (v : Value) : Stable (requireValue ty v) := by
  unfold requireValue
  split <;> first | apply pureValue | apply fail

private theorem response (op : StreamOp) (args : List Value) : Stable (Language.receive op args) := by
  intro cs c tail v t run
  let .intro ty (.intro rest (.intro input eq)) := (receive_iff ..).mp run
  have same : cs ++ c :: tail = StreamCall.mk op args v :: rest := (take_iff ..).mp input
  cases cs with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at same
    rw [same.1]
    exact .inr rfl
  | cons head cs =>
    simp only [List.cons_append, List.cons.injEq] at same
    rw [<- same.2] at eq
    exact .inl (.intro cs (.intro eq ((receive_iff ..).mpr
      (.intro ty (.intro cs (.intro ((take_iff ..).mpr (by rw [same.1])) rfl))))))

private theorem unary (op : UnOp) (a : Value) : Stable (evalUnary op a) := by
  cases op <;> cases a <;> first | apply pureValue | apply fail

private theorem binary (op : BinOp) (a b : Value) : Stable (evalBinary op a b) := by
  cases op <;> cases a <;> cases b <;> first | apply pureValue | apply fail

theorem expressions (p : Program) (env : EvalEnv) (fuel : Nat) :
    (forall e, StreamOnly e -> Stable (evalExpr {} p env fuel e)) /\
    (forall es, StreamArgs es -> Stable (evalExprList {} p env fuel es)) := by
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
    forall {tail : Bool} (s : Stmt) (env : EvalEnv), Fragment tail s ->
      Stable (evalStmt {} p .i32 env fuel s) := by
  induction fuel with
  | zero => intro _ s env _; rw [evalStmt]; apply fail
  | succ fuel ih =>
    intro tail s env scope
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
      change Stable ((evalExpr {} p env fuel e >>= fun _ => pure ()) >>= fun _ =>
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
      let .intro guard (.intro inside eq) := scope
      subst after
      suffices forall n env,
          Stable (evalStmt.loop {} p .i32 fuel c body (.discard .unit) n env) from this fuel env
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
        | false => exact ih (tail := tail) _ _ trivial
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
      exact bind (term _ scope.1) (fun a => bind (require _ a) (fun _ => pureValue _))

open Copy

theorem truncate {n fuel : Nat} {cs rest : Calls} {c : StreamCall} {code : Int32}
    (scope : SupportedEntry p)
    (ok : executeWithFuel p [.i32 (Int32.ofNat n)] {} fuel (cs ++ c :: rest) =
      (.returned (.i32 code), {})) :
    executeWithFuel p [.i32 (Int32.ofNat n)] {} fuel cs = (.failed (missing c), {}) := by
  let .intro body (.intro entry fragment) := scope
  have full := (entrySuccess entry ..).mp ok
  rcases statements p fuel body (initial n) fragment cs c rest _ _ full with ends | truncated
  . let .intro xs (.intro eq _) := ends
    have impossible := congrArg RuntimeState.remainingCalls eq
    change [] = xs ++ c :: rest at impossible
    simp at impossible
  . unfold executeWithFuel
    unfold initial at truncated
    simp only [entry, List.length_cons, List.length_nil, bne_self_eq_false,
      Bool.false_eq_true, ite_false, runBind, List.zip, List.zipWith, List.map, truncated]

end Gnosis.Verifier.Stream.ReplyPrefix
