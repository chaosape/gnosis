import Verifier.StreamControl

/-! Completeness for the stream fragment. Only tail positions may return.
The condition of a loop may consume calls, including on the last test.
Statement depth and the remaining iteration count are independent. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language Primitive

def Fragment (tail : Bool) : Stmt -> Prop
  | .bind _ e s | .local _ _ e s | .effect e s => StreamOnly e /\ Fragment tail s
  | .assign _ e | .discard e => StreamOnly e
  | .return e => StreamOnly e /\ tail = true
  | .ite c l r => StreamOnly c /\ Fragment tail l /\ Fragment tail r
  | .seq l r => Fragment false l /\ Fragment tail r
  | .whileDo c body after => StreamOnly c /\ Fragment false body /\ after = .discard .unit
  | .invoke _ a b _ callee next =>
    StreamOnly a /\ StreamOnly b /\ Fragment true callee /\ Fragment tail next
  | .unresolved => False

namespace Fragment

def Exit (tail : Bool) : EvalResult -> Prop
  | .continued _ => True
  | .returned _ => tail = true

private theorem leave {tail r} (ok : Exit tail r) : Exit tail r.leaveScope := by
  cases r <;> exact ok

variable {p : Program} {f : Nat} {env : EvalEnv} {s t : RuntimeState}
  {e c : Expr} {v : Value} {body : Stmt}

private theorem derive (scope : StreamOnly e) (h : Success (evalExpr {} p env f e) s v t) :
    Calculates e env s.remainingCalls v t.remainingCalls :=
  (quotedExpression_iff ..).mp (.intro f (((Embedded.exact p env f e s v t).mpr (.intro scope h)).1))

private theorem consume (scope : StreamOnly e) (h : Success (evalExpr {} p env f e) s v t) :
    Embedded.Consumes s t :=
  ((Embedded.exact p env f e s v t).mpr (.intro scope h)).2

private theorem discard_iff (env : EvalEnv) (e : Expr) (s : RuntimeState) (r : EvalResult)
    (t : RuntimeState) :
    Success (evalStmt {} p .i32 env (f+1) (.discard e)) s r t <->
    (exists v, Success (evalExpr {} p env f e) s v t) /\ r = .continued env := by
  rw [evalStmt.eq_2]
  change Success ((evalExpr {} p env f e >>= fun _ => pure ()) >>= fun _ =>
    (pure (.continued env) : Language.Eval EvalResult)) s r t <-> _
  simp only [bind_iff, pure_iff]
  constructor
  . intro ok
    let .intro _ (.intro u (.intro (.intro v (.intro w (.intro h (.intro _ eu)))) (.intro er et))) := ok
    rw [et, eu]; exact .intro (.intro _ h) er
  . intro ok
    let .intro (.intro v h) er := ok
    exact .intro () (.intro t (.intro (.intro v (.intro t (.intro h (.intro trivial rfl)))) (.intro er rfl)))

private theorem unitAfter {v' : EvalResult} (run : Success (evalStmt {} p .i32 env f (.discard .unit)) s v' t) :
    v' = .continued env /\ t = s := by
  cases f with
  | zero => rw [evalStmt.eq_1, fail_iff] at run; contradiction
  | succ f =>
    rw [discard_iff] at run
    cases f <;> simp [evalExpr, fail_iff, pure_iff] at run
    exact .intro run.2 run.1

private theorem loop (scope : StreamOnly c)
    (child : forall env s r t, Success (evalStmt {} p .i32 env f body) s r t ->
      Runs p body env s.remainingCalls r t.remainingCalls /\ Exit false r /\ Embedded.Consumes s t) (n : Nat)
    (env : EvalEnv) (s : RuntimeState) (r : EvalResult) (t : RuntimeState)
    (run : Success (evalStmt.loop {} p .i32 f c body (.discard .unit) n env) s r t) :
    exists out, r = .continued out /\ Iterates p c body env s.remainingCalls out t.remainingCalls /\
      Embedded.Consumes s t := by
  induction n generalizing env s with
  | zero => rw [evalStmt.loop.eq_1, fail_iff] at run; contradiction
  | succ n ih =>
    rw [evalStmt.loop.eq_2, bind_iff] at run
    let .intro v (.intro u (.intro guard work)) := run
    cases v <;> try exact ((fail_iff ..).mp work).elim
    rename_i b
    cases b with
    | false =>
      have endAt := unitAfter work
      rw [endAt.2]
      exact .intro env (.intro endAt.1 (.intro (.done (derive scope guard)) (consume scope guard)))
    | true =>
      rw [bind_iff] at work
      let .intro mid (.intro w (.intro first rest)) := work
      have part := child _ _ _ _ first
      cases mid with
      | returned => cases part.2.1
      | continued next =>
        let .intro out (.intro eq (.intro path frame)) := ih next w rest
        exact .intro out (.intro eq (.intro (.step (derive scope guard) part.1 path)
          ((consume scope guard).trans (part.2.2.trans frame))))

/-- Extract a quoted source path from any successful bounded run.
Only the result type of the entry and the shape of the program are fixed. -/
theorem complete {stmt : Stmt} {tail : Bool} (scope : Fragment tail stmt)
    {r : EvalResult} (run : Success (evalStmt {} p .i32 env f stmt) s r t) :
    Runs p stmt env s.remainingCalls r t.remainingCalls /\ Exit tail r /\
      Embedded.Consumes s t := by
  induction f generalizing stmt tail env s r t with
  | zero => rw [evalStmt.eq_1, fail_iff] at run; contradiction
  | succ f ih =>
    cases stmt <;> rw [Fragment] at scope
    case unresolved => exact scope.elim
    case invoke fn a b x callee next =>
      rw [evalStmt.eq_11, bind_iff] at run
      let .intro left (.intro u (.intro first more)) := run
      rw [bind_iff] at more
      let .intro right (.intro v (.intro second later)) := more
      rw [bind_iff] at later
      let .intro result (.intro w (.intro inner resume)) := later
      cases result with
      | continued => exact ((fail_iff ..).mp resume).elim
      | returned value =>
        let .intro called (.intro _ cframe) := ih scope.2.2.1 inner
        rw [bind_iff] at resume
        let .intro r (.intro last (.intro cont exit)) := resume
        let .intro done (.intro valid dframe) := ih scope.2.2.2 cont
        let .intro eq state := (pure_iff ..).mp exit
        rw [eq, state]
        exact .intro (Runs.invoke (derive scope.1 first) (derive scope.2.1 second) called done)
          (.intro (leave valid) ((consume scope.1 first).trans
            ((consume scope.2.1 second).trans (cframe.trans dframe))))
    case discard e =>
      let .intro (.intro v h) er := (discard_iff ..).mp run
      rw [er]; exact .intro (.discard (derive scope h)) (.intro trivial (consume scope h))
    case bind x e body =>
      rw [evalStmt.eq_3, bind_iff] at run
      let .intro a (.intro u (.intro val b)) := run
      rw [bind_iff] at b
      let .intro z (.intro w (.intro child exit)) := b
      have part := ih scope.2 child
      have eq := (pure_iff ..).mp exit
      rw [eq.1, eq.2]
      exact .intro (.bind x (derive scope.1 val) part.1)
        (.intro (leave part.2.1) ((consume scope.1 val).trans part.2.2))
    case assign x e =>
      rw [evalStmt.eq_5, bind_iff] at run
      let .intro a (.intro u (.intro val b)) := run
      cases eq : env.assign x a with
      | none => rw [eq] at b; exact ((fail_iff ..).mp b).elim
      | some out =>
        rw [eq] at b
        have final := (pure_iff ..).mp b
        rw [final.1, final.2]
        exact .intro (.assign (derive scope val) eq) (.intro trivial (consume scope val))
    case effect e body =>
      rw [evalStmt.eq_6, bind_iff] at run
      let .intro a (.intro u (.intro val child)) := run
      have part := ih scope.2 child
      have act := (derive scope.1 val).quoted
      refine .intro ?_ (.intro part.2.1 ((consume scope.1 val).trans part.2.2))
      unfold Runs
      rw [script]
      exact Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.discard act)) part.1))
    case ite c l r =>
      rw [evalStmt.eq_8, bind_iff] at run
      let .intro a (.intro u (.intro guard work)) := run
      cases a <;> try exact ((fail_iff ..).mp work).elim
      rename_i flag
      cases flag with
      | true =>
        have part := ih scope.2.1 work
        exact .intro (.branch (derive scope.1 guard) part.1)
          (.intro part.2.1 ((consume scope.1 guard).trans part.2.2))
      | false =>
        have part := ih scope.2.2 work
        exact .intro (.branch (derive scope.1 guard) part.1)
          (.intro part.2.1 ((consume scope.1 guard).trans part.2.2))
    case seq l r =>
      rw [evalStmt.eq_10, bind_iff] at run
      let .intro a (.intro u (.intro first later)) := run
      have part := ih scope.1 first
      cases a with
      | returned => cases part.2.1
      | continued mid =>
        have endAt := ih scope.2 later
        exact .intro (.seq part.1 endAt.1) (.intro endAt.2.1 (part.2.2.trans endAt.2.2))
    case whileDo c body after =>
      rw [scope.2.2, evalStmt.eq_9] at run
      let .intro out (.intro eq (.intro path frame)) :=
        loop scope.1 (fun _ _ _ _ => ih scope.2.1) f env s r t run
      rw [scope.2.2, eq]
      exact .intro path (.intro trivial frame)
    . rename_i x ty e body
      rw [evalStmt.eq_4, bind_iff] at run
      let .intro a (.intro u (.intro val b)) := run
      rw [bind_iff] at b
      let .intro v (.intro m (.intro guard work)) := b
      let .intro check (.intro ev em) := (require_iff ..).mp guard
      subst v m
      rw [bind_iff] at work
      let .intro z (.intro w (.intro child exit)) := work
      have part := ih scope.2 child
      have eq := (pure_iff ..).mp exit
      rw [eq.1, eq.2]
      exact .intro (.slot x (derive scope.1 val) check part.1)
        (.intro (leave part.2.1) ((consume scope.1 val).trans part.2.2))
    . rename_i e
      rw [evalStmt.eq_7, bind_iff] at run
      let .intro a (.intro u (.intro val b)) := run
      rw [bind_iff] at b
      let .intro v (.intro m (.intro guard work)) := b
      let .intro check (.intro ev em) := (require_iff ..).mp guard
      subst v m
      have eq := (pure_iff ..).mp work
      rw [eq.1, eq.2]
      cases a <;> try cases check
      exact .intro (.ret (derive scope.1 val)) (.intro scope.2 (consume scope.1 val))

end Fragment

theorem Runs.exact {stmt : Stmt} {tail : Bool} (scope : Fragment tail stmt)
    (p : Program) (env : EvalEnv) (cs : Calls) (r : EvalResult) (rest : Calls) :
    Runs p stmt env cs r rest <-> Evaluates p stmt env cs r rest := by
  constructor
  . exact Runs.sound
  . intro h
    let .intro n ok := h
    exact (Fragment.complete (p := p) (f := n) (env := env) (s := {remainingCalls := cs})
      (t := {remainingCalls := rest}) (r := r) scope (ok n (Nat.le_refl _))).1

/-- A single success already determines the outcome at all sufficiently
large fuel values. No assumption about termination is needed. -/
theorem Runs.bounded {stmt : Stmt} {tail : Bool} (scope : Fragment tail stmt)
    (p : Program) (env : EvalEnv) (cs : Calls) (r : EvalResult) (rest : Calls) :
    Runs p stmt env cs r rest <->
      exists n, Success (evalStmt {} p .i32 env n stmt)
        {remainingCalls := cs} r {remainingCalls := rest} := by
  constructor
  . intro h
    let .intro n ok := h.sound
    exact .intro n (ok n (Nat.le_refl _))
  . intro h
    let .intro n ok := h
    exact (Fragment.complete scope ok).1

theorem Runs.unique {p : Program} {stmt : Stmt} {env : EvalEnv} {cs left right : Calls}
    {x y : EvalResult} (a : Runs p stmt env cs x left) (b : Runs p stmt env cs y right) :
    x = y /\ left = right := by
  let .intro m first := a.sound
  let .intro n second := b.sound
  have eq := (first (m+n) (Nat.le_add_right ..)).symm.trans (second _ (Nat.le_add_left ..))
  exact .intro (Except.ok.inj (Prod.mk.inj eq).1)
    (congrArg RuntimeState.remainingCalls (Prod.mk.inj eq).2)

end Gnosis.Verifier.Stream
