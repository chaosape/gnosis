import Compiler.BlockAgreement
import Compiler.BlockValidation
import Compiler.Frames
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

theorem supportedStatement (typed : checkProgram p = .ok ())
    (scope : Statement.Supported stmt) (linked : Resolved p stmt) : Preserves p f stmt := by
  induction f generalizing stmt with
  | zero =>
    intro env m s r t agree h
    rw [evalStmt.eq_1, fail_iff] at h
    contradiction
  | succ f ih =>
    intro env m s r t agree h
    cases stmt <;> rw [Statement.Supported] at scope <;> simp only [Resolved] at linked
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
            (frame ((Callee.mk fn.name fn.second.isSome).args
              (Word.encode left) (Word.encode right))) := by
          cases fn with
          | mk _ _ second =>
            cases second
            . exact .intro rfl trivial
            . exact .intro rfl (.intro rfl trivial)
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
          have formals : names (fn.frame left right) = fn.params.map Prod.fst := by
            cases fn with
            | mk _ _ second => cases second <;> rfl
          rw [formals] at called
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
      exact loop scope.1 (ih scope.2.1 linked.1) (ih scope.2.2 linked.2) f agree h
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
      exact .intro (.ret _) (.intro ((expression agree scope val).bind .done) rfl)

theorem statement (typed : checkProgram p = .ok ()) {tail : Bool}
    (scope : Fragment tail stmt) (linked : Resolved p stmt) : Preserves p f stmt :=
  supportedStatement typed scope.supported linked

def start (p : Program) (n fuel : Nat) :=
  execute (lower p) [.w32 (Int32.ofNat n).toBitVec] fuel

theorem supportedWordExecution {count : Int32} {cs : Calls} {v : Value} (typed : checkProgram p = .ok ())
    {arg : String} {body : Stmt}
    (entry : lookupFunction p p.entry = some (.mk p.entry [(arg, .i32)] .i32 body))
    (scope : Statement.Supported body)
    (h : executeWithFuel p [.i32 count] {} f cs = (.returned v, {})) :
    (execute (lower p) [.w32 count.toBitVec] f).follow (events cs) = some (.done (Word.encode v)) := by
  have success := (Statement.application (args := [.i32 count]) entry rfl v f cs {}).mp h
  have agree : Agree [(arg, .i32 count)] (frame [.w32 count.toBitVec]) :=
    .intro rfl trivial
  let .intro out (.intro path ok) := supportedStatement typed scope (resolved typed entry)
    (env := .mk [(arg, .i32 count)]) agree success
  cases out with
  | next => cases ok
  | ret w =>
    change w = Word.encode v at ok
    subst w
    unfold execute
    change (match find (lower p) p.entry with
      | none => Trace.fault
      | some fn => run (lower p) f (frame [.w32 count.toBitVec]) fn.body >>=
        fun out => match out with
        | .next _ => .fault
        | .ret z => .done z).follow (events cs) = _
    rw [Compiler.Machine.lookup, entry]
    apply Plays.full
    exact path.bind .done

theorem supportedExecution {n : Nat} {cs : Calls} {v : Value} (typed : checkProgram p = .ok ())
    {arg : String} {body : Stmt}
    (entry : lookupFunction p p.entry = some (.mk p.entry [(arg, .i32)] .i32 body))
    (scope : Statement.Supported body)
    (h : executeWithFuel p [.i32 (Int32.ofNat n)] {} f cs = (.returned v, {})) :
    (start p n f).follow (events cs) = some (.done (Word.encode v)) :=
  supportedWordExecution typed entry scope h

theorem execution {n : Nat} {cs : Calls} {v : Value} (typed : checkProgram p = .ok ())
    (supported : Copy.SupportedEntry p)
    (h : executeWithFuel p [.i32 (Int32.ofNat n)] {} f cs = (.returned v, {})) :
    (start p n f).follow (events cs) = some (.done (Word.encode v)) := by
  let .intro body (.intro entry scope) := supported
  exact supportedExecution typed entry scope.supported h

def blockStart (p : Program) (n fuel : Nat) :=
  Blocks.Frames.execute (Blocks.lower (lower p)) [.w32 (Int32.ofNat n).toBitVec] fuel

theorem blockExecution {n : Nat} {cs : Calls} {v : Value} {g : Nat}
    (typed : checkProgram p = .ok ()) (supported : Copy.SupportedEntry p)
    (h : executeWithFuel p [.i32 (Int32.ofNat n)] {} f cs = (.returned v, {}))
    (budget : Blocks.cost f <= g) :
    (blockStart p n g).follow (events cs) = some (.done (Word.encode v)) := by
  rw [blockStart, Blocks.Frames.execution]
  exact (Blocks.execution _ _ budget).complete (execution typed supported h)

def initialWords (xs : Locals) := xs.map (fun pair => Word.encode pair.2)

theorem agree_frame (xs : Locals) : Agree xs (frame (initialWords xs)) := by
  induction xs with
  | nil => trivial
  | cons row xs ih =>
    simp only [initialWords, List.map, frame, List.length_map]
    exact .intro (by simp [store]) (ih.above (Nat.le_refl _))

def blockFragment (p : Program) (env : EvalEnv) (code : Stmt) (fuel : Nat) :=
  let bs := Blocks.layout 0 none (cmd (names env) code)
  let bank := Blocks.Frames.fresh bs (initialWords env.locals)
  Blocks.Frames.run (Blocks.lower (lower p)) fuel bs 0 bank

/-- Isolated statements used by partial-program bindings have a normal
continuation exit. Both machines leave the same unconsumed call suffix. -/
def Preserved (p : Program) (code : Stmt) (env : EvalEnv) (s : RuntimeState)
    (r : EvalResult) (t : RuntimeState) :=
  let body := cmd (names env) code
  exists bound, forall f, bound <= f ->
    (forall m, Agree env.locals m -> Simulates env (run (lower p) f m body) s r t) /\
    forall g, Blocks.cost f <= g -> Simulates env (blockFragment p env code g) s r t

theorem preserve {code : Stmt} {tail : Bool} (typed : checkProgram p = .ok ())
    (scope : Fragment tail code) (linked : Resolved p code)
    (success : exists bound, forall f, bound <= f ->
      Success (evalStmt {} p .i32 env f code) s r t) : Preserved p code env s r t := by
  let .intro bound enough := success
  refine .intro bound ?_
  intro f big
  have structured := fun m (agree : Agree env.locals m) =>
    statement typed scope linked agree (enough f big)
  refine .intro structured ?_
  intro g large
  let .intro out (.intro path ok) := structured _ (agree_frame env.locals)
  unfold blockFragment
  dsimp only
  rw [Blocks.Frames.run_eq _ _ _ _ _ (Blocks.Frames.fresh_enough ..), Blocks.Frames.view_fresh]
  exact .intro out (.intro ((Blocks.statement _ _ _ large).plays path) ok)

end Gnosis.Verifier.Stream.Lowering
