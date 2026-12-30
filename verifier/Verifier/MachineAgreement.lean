import Verifier.MachineExpression
import Verifier.EntryAgreement

/-! Forward simulation of successful stream programs. No copy algorithm,
admitted session, or bound on integer values is needed by the simulation. -/
namespace Gnosis.Verifier.Stream.Lowering
open Gnosis.Language Gnosis.Compiler.Machine Primitive Linking

def Matches (ns : List String) : EvalResult -> Exit -> Prop
  | .continued e, .next m => names e = ns /\ Agree e.locals m
  | .returned v, .ret w => w = Word.encode v
  | _, _ => False

private theorem leave {ns x r out} (h : Matches (x :: ns) r out) :
    Matches ns r.leaveScope out := by
  cases r with
  | returned => cases out <;> exact h
  | continued e =>
    cases out with
    | ret => cases h
    | next m =>
      cases e with
      | mk xs =>
        cases xs with
        | nil => cases h.1
        | cons a xs => exact .intro (List.cons.inj h.1).2 h.2.2

def Simulates (env : EvalEnv) (code : Trace Exit) (s : RuntimeState) (r : EvalResult)
    (t : RuntimeState) :=
  exists out, Plays code (events s.remainingCalls) out (events t.remainingCalls) /\
    Matches (names env) r out

variable {p : Program} {f : Nat} {env : EvalEnv} {m : Store} {s t : RuntimeState}
  {r : EvalResult} {stmt : Stmt}

abbrev Preserves (p : Program) (f : Nat) (stmt : Stmt) :=
  forall {env m s r t}, Agree (EvalEnv.locals env) m ->
    Success (evalStmt {} p .i32 env f stmt) s r t ->
    Simulates env (run (lower p) f m (cmd (names env) stmt)) s r t

private theorem loop {c : Expr} {body after : Stmt} (guarded : StreamOnly c)
    (step : Preserves p f body) (finish : Preserves p f after) (n : Nat)
    (agree : Agree env.locals m)
    (h : Success (evalStmt.loop {} p .i32 f c body after n env) s r t) :
    Simulates env (run.repeatWhile (lower p) f (term (names env) c)
      (cmd (names env) body) (cmd (names env) after) n m) s r t := by
  induction n generalizing env m s with
  | zero => rw [evalStmt.loop.eq_1, fail_iff] at h; contradiction
  | succ n ih =>
    rw [evalStmt.loop.eq_2, bind_iff] at h
    rw [run.repeatWhile.eq_2]
    let .intro v (.intro u (.intro test work)) := h
    have cond := expression agree guarded test
    cases v <;> try exact ((fail_iff ..).mp work).elim
    rename_i b
    cases b with
    | false =>
      let .intro out (.intro path ok) := finish agree work
      exact .intro out (.intro (cond.bind path) ok)
    | true =>
      rw [bind_iff] at work
      let .intro a (.intro w (.intro first rest)) := work
      let .intro out (.intro path ok) := step agree first
      cases a with
      | returned v =>
        cases out with
        | next => cases ok
        | ret z =>
          have eq := (pure_iff ..).mp rest
          rw [eq.1, eq.2]
          exact .intro (.ret z) (.intro (cond.bind (path.bind .done)) ok)
      | continued e =>
        cases out with
        | ret => cases ok
        | next mem =>
          let .intro last (.intro later result) := ih ok.2 rest
          rw [ok.1] at later result
          exact .intro last (.intro (cond.bind (path.bind later)) result)

theorem statement (typed : checkProgram p = .ok ()) {tail : Bool}
    (scope : Fragment tail stmt) (linked : Resolved p stmt) : Preserves p f stmt := by
  induction f generalizing stmt tail with
  | zero =>
    intro env m s r t agree h
    rw [evalStmt.eq_1, fail_iff] at h
    contradiction
  | succ f ih =>
    intro env m s r t agree h
    cases stmt <;> rw [Fragment] at scope <;> simp only [Resolved] at linked
    case invoke fn a b x callee next =>
      rw [evalStmt.eq_11, bind_iff] at h
      let .intro left (.intro u (.intro first more)) := h
      rw [bind_iff] at more
      let .intro right (.intro v (.intro second later)) := more
      rw [bind_iff] at later
      let .intro result (.intro w (.intro inner resume)) := later
      cases result with
      | continued => exact ((fail_iff ..).mp resume).elim
      | returned value =>
        have fresh : Agree (fn.frame left right).locals
            (frame [Word.encode left, Word.encode right]) :=
          .intro rfl (.intro rfl trivial)
        let .intro out (.intro called ok) :=
          ih scope.2.2.1 (resolved typed linked.1) fresh inner
        cases out with
        | next => cases ok
        | ret z =>
          rw [bind_iff] at resume
          let .intro r (.intro last (.intro cont exit)) := resume
          let .intro final (.intro done valid) := ih scope.2.2.2 linked.2 (agree.push x value) cont
          let .intro eq state := (pure_iff ..).mp exit
          rw [eq, state, cmd, run]
          refine .intro final (.intro ?_ (leave valid))
          apply (expression agree scope.1 first).bind
          apply (expression agree scope.2.1 second).bind
          rw [Compiler.Machine.lookup, linked.1]
          change z = Word.encode value at ok
          subst z
          exact called.bind done
    case discard e =>
      rw [evalStmt.eq_2] at h
      change Success ((evalExpr {} p env f e >>= fun _ => pure ()) >>= fun _ =>
        (pure (.continued env) : Language.Eval EvalResult)) s r t at h
      simp only [bind_iff, pure_iff] at h
      let .intro _ (.intro u (.intro (.intro v (.intro w (.intro val (.intro _ eu)))) (.intro er et))) := h
      rw [er, et, eu, cmd, run]
      exact .intro (.next m) (.intro ((expression agree scope val).bind .done) (.intro rfl agree))
    case bind x e body =>
      rw [evalStmt.eq_3, bind_iff] at h
      let .intro a (.intro u (.intro val b)) := h
      rw [bind_iff] at b
      let .intro z (.intro w (.intro child exit)) := b
      let .intro out (.intro path ok) := ih scope.2 linked (agree.push x a) child
      have eq := (pure_iff ..).mp exit
      rw [eq.1, eq.2, cmd, run]
      exact .intro out (.intro ((expression agree scope.1 val).bind path) (leave ok))
    case assign x e =>
      rw [evalStmt.eq_5, bind_iff] at h
      let .intro a (.intro u (.intro val b)) := h
      cases eq : env.assign x a with
      | none => rw [eq] at b; exact ((fail_iff ..).mp b).elim
      | some out =>
        rw [eq] at b
        have final := (pure_iff ..).mp b
        let .intro same (.intro i (.intro hit ok)) := agree.assign eq
        rw [final.1, final.2, cmd, hit]
        simp only [run]
        exact .intro (.next _) (.intro ((expression agree scope val).bind .done) (.intro same ok))
    case effect e body =>
      rw [evalStmt.eq_6, bind_iff] at h
      let .intro a (.intro u (.intro val child)) := h
      let .intro out (.intro path ok) := ih scope.2 linked agree child
      rw [cmd, run]
      exact .intro out (.intro ((expression agree scope.1 val).bind path) ok)
    case ite c l r =>
      rw [evalStmt.eq_8, bind_iff] at h
      let .intro a (.intro u (.intro test work)) := h
      have cond := expression agree scope.1 test
      rw [cmd, run]
      cases a <;> try exact ((fail_iff ..).mp work).elim
      rename_i flag
      cases flag with
      | true =>
        let .intro out (.intro path ok) := ih scope.2.1 linked.1 agree work
        exact .intro out (.intro (cond.bind path) ok)
      | false =>
        let .intro out (.intro path ok) := ih scope.2.2 linked.2 agree work
        exact .intro out (.intro (cond.bind path) ok)
    case seq l r =>
      rw [evalStmt.eq_10, bind_iff] at h
      let .intro a (.intro u (.intro first later)) := h
      let .intro out (.intro path ok) := ih scope.1 linked.1 agree first
      rw [cmd, run]
      cases a with
      | returned v =>
        cases out with
        | next => cases ok
        | ret z =>
          have eq := (pure_iff ..).mp later
          rw [eq.1, eq.2]
          exact .intro (.ret z) (.intro (path.bind .done) ok)
      | continued mid =>
        cases out with
        | ret => cases ok
        | next mem =>
          let .intro final (.intro done valid) := ih scope.2 linked.2 ok.2 later
          rw [ok.1] at done valid
          exact .intro final (.intro (path.bind done) valid)
    case whileDo c body after =>
      rw [evalStmt.eq_9] at h
      rw [cmd, run]
      have endScope : Fragment tail after := by rw [scope.2.2]; trivial
      exact loop scope.1 (ih scope.2.1 linked.1) (ih endScope linked.2) f agree h
    . rename_i x ty e body
      rw [evalStmt.eq_4, bind_iff] at h
      let .intro a (.intro u (.intro val b)) := h
      rw [bind_iff] at b
      let .intro v (.intro st (.intro guard work)) := b
      let .intro _ (.intro ev em) := (require_iff ..).mp guard
      subst v st
      rw [bind_iff] at work
      let .intro z (.intro w (.intro child exit)) := work
      let .intro out (.intro path ok) := ih scope.2 linked (agree.push x a) child
      have eq := (pure_iff ..).mp exit
      rw [eq.1, eq.2, cmd, run]
      exact .intro out (.intro ((expression agree scope.1 val).bind path) (leave ok))
    . rename_i e
      rw [evalStmt.eq_7, bind_iff] at h
      let .intro a (.intro u (.intro val b)) := h
      rw [bind_iff] at b
      let .intro v (.intro w (.intro guard work)) := b
      let .intro _ (.intro ev em) := (require_iff ..).mp guard
      subst v w
      have eq := (pure_iff ..).mp work
      rw [eq.1, eq.2, cmd, run]
      exact .intro (.ret _) (.intro ((expression agree scope.1 val).bind .done) rfl)

def start (p : Program) (n fuel : Nat) :=
  execute (lower p) [.w32 (Int32.ofNat n).toBitVec] fuel

theorem execution {n : Nat} {cs : Calls} {v : Value} (typed : checkProgram p = .ok ())
    (supported : Copy.SupportedEntry p)
    (h : executeWithFuel p [.i32 (Int32.ofNat n)] {} f cs = (.returned v, {})) :
    (start p n f).follow (events cs) = some (.done (Word.encode v)) := by
  let .intro body (.intro entry scope) := supported
  have success := (Copy.entrySuccess entry f v {}).mp h
  have agree : Agree (Copy.initial n).locals (frame [.w32 (Int32.ofNat n).toBitVec]) :=
    .intro rfl trivial
  let .intro out (.intro path ok) := statement typed scope (resolved typed entry) agree success
  cases out with
  | next => cases ok
  | ret w =>
    change w = Word.encode v at ok
    subst w
    unfold start execute
    change (match find (lower p) p.entry with
      | none => Trace.fault
      | some fn => run (lower p) f (frame [.w32 (Int32.ofNat n).toBitVec]) fn.body >>=
        fun out => match out with
        | .next _ => .fault
        | .ret z => .done z).follow (events cs) = _
    rw [Compiler.Machine.lookup, entry]
    apply Plays.full
    exact path.bind .done

end Gnosis.Verifier.Stream.Lowering
