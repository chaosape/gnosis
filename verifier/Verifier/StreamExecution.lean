import Language.Interpreter

/-! Compositional execution lemmas for the typed interpreter. Proofs carry
a sufficient fuel bound, not a timeout or a preselected input size. -/

namespace Gnosis.Verifier.Stream

open Gnosis.Language

abbrev Calls := List StreamCall

def Executes (p : Program) (count : Nat) (calls : Calls) (code : Int32) : Prop :=
  exists bound, forall fuel : Nat, bound <= fuel ->
    executeWithFuel p [.i32 (Int32.ofNat count)] {} fuel calls =
      (.returned (.i32 code), {})

def Evaluates (p : Program) (s : Stmt) (env : EvalEnv) (cs : Calls)
    (result : EvalResult) (rest : Calls) : Prop :=
  exists bound, forall f : Nat, bound <= f ->
    (evalStmt {} p .i32 env f s).run {remainingCalls := cs} =
      (.ok result, {remainingCalls := rest})

def Eventually (p : Program) (e : Expr) (env : EvalEnv) (cs : Calls)
    (v : Value) (rest : Calls) : Prop :=
  exists bound, forall f : Nat, bound <= f ->
    (evalExpr {} p env f e).run {remainingCalls := cs} =
      (.ok v, {remainingCalls := rest})

def EvaluatesLoop (p : Program) (c : Expr) (body : Stmt)
    (env : EvalEnv) (cs : Calls) (out : EvalEnv) (rest : Calls) : Prop :=
  exists bound, forall f n : Nat, bound <= f -> bound <= n ->
    (evalStmt.loop {} p .i32 f c body (.discard .unit) n env).run {remainingCalls := cs} =
      (.ok (.continued out), {remainingCalls := rest})

variable {p : Program} {s t : Stmt} {c e : Expr} {env mid out : EvalEnv}
  {cs more rest : Calls} {v : Value} {r : EvalResult} {x : String}

theorem runBind {A B : Type} (a : Eval A) (b : A -> Eval B) (st : RuntimeState) :
    (a >>= b).run st = match a.run st with
      | (.ok value, next) => (b value).run next
      | (.error msg, next) => (.error msg, next) := by
  rw [ExceptT.run_bind]
  simp only [bind, StateT.bind]
  generalize a.run st = y
  cases y with
  | mk res _ => cases res <;> rfl

theorem runPure {A : Type} (a : A) (st : RuntimeState) :
    (pure a : Eval A).run st = (.ok a, st) := rfl

theorem Evaluates.invoke {fn : Target} {a b : Expr} {left right val : Value} {c1 c2 c3 : Calls}
    (ha : Eventually p a env cs left c1) (hb : Eventually p b env c1 right c2)
    (call : Evaluates p s (fn.frame left right) c2 (.returned val) c3)
    (next : Evaluates p t (env.bind x val) c3 r rest) :
    Evaluates p (.invoke fn a b x s t) env cs r.leaveScope rest := by
  let .intro i hi := ha
  let .intro j hj := hb
  let .intro k hk := call
  let .intro l hl := next
  refine .intro (i+j+k+l+1) ?_
  rintro (_|f) hf
  case zero => omega
  simp only [evalStmt.eq_11, runBind, hi f (by omega), hj f (by omega), hk f (by omega),
    hl f (by omega), runPure]

theorem Evaluates.seq (first : Evaluates p s env cs (.continued mid) more)
    (second : Evaluates p t mid more r rest) : Evaluates p (.seq s t) env cs r rest := by
  let .intro m h := first
  let .intro n g := second
  refine .intro (m+n+1) ?_
  rintro (_|f) hf
  case zero => omega
  simp only [evalStmt.eq_10, runBind, h f (by omega)]
  exact g f (by omega)

theorem Evaluates.bind (x : String) (he : Eventually p e env cs v more)
    (body : Evaluates p s (env.bind x v) more r rest) :
    Evaluates p (.bind x e s) env cs r.leaveScope rest := by
  let .intro depth expr := he
  let .intro n g := body
  refine .intro (n+depth+1) ?_
  rintro (_|f) hf
  case zero => omega
  simp only [evalStmt.eq_3, runBind, expr f (by omega), g f (by omega), runPure]

theorem Evaluates.slot {ty : Ty} (x : String) (he : Eventually p e env cs v more)
    (check : requireValue ty v = pure v)
    (body : Evaluates p s (env.bind x v) more r rest) :
    Evaluates p (.local x ty e s) env cs r.leaveScope rest := by
  let .intro depth expr := he
  let .intro n g := body
  refine .intro (n+depth+1) ?_
  rintro (_|f) hf
  case zero => omega
  simp only [evalStmt.eq_4, runBind, expr f (by omega), check, runPure, g f (by omega)]

theorem Evaluates.assign (he : Eventually p e env cs v rest)
    (update : env.assign x v = some out) :
    Evaluates p (.assign x e) env cs (.continued out) rest := by
  let .intro depth expr := he
  refine .intro (depth+2) ?_
  rintro (_|f) hf
  case zero => omega
  simp only [evalStmt.eq_5, runBind, expr f (by omega), update, runPure]

theorem Evaluates.discard (he : Eventually p e env cs v rest) :
    Evaluates p (.discard e) env cs (.continued env) rest := by
  let .intro depth expr := he
  refine .intro (depth+2) ?_
  rintro (_|f) hf
  case zero => omega
  rw [evalStmt.eq_2]
  change ((evalExpr {} p env f e >>= fun _ => pure ()) >>= fun _ =>
    (pure (.continued env) : Eval EvalResult)).run _ = _
  simp only [runBind, expr f (by omega), runPure]

theorem Evaluates.effect (he : Eventually p e env cs v more)
    (body : Evaluates p s env more r rest) :
    Evaluates p (.effect e s) env cs r rest := by
  let .intro depth expr := he
  let .intro n g := body
  refine .intro (n+depth+1) ?_
  rintro (_|f) hf
  case zero => omega
  simp only [evalStmt.eq_6, runBind, expr f (by omega)]
  exact g f (by omega)

theorem Evaluates.ret {code : Int32} (he : Eventually p e env cs (.i32 code) rest) :
    Evaluates p (.return e) env cs (.returned (.i32 code)) rest := by
  let .intro depth expr := he
  refine .intro (depth+2) ?_
  rintro (_|f) hf
  case zero => omega
  simp only [evalStmt.eq_7, runBind, expr f (by omega)]
  rfl

theorem Evaluates.branch {b : Bool} (he : Eventually p c env cs (.bool b) more)
    (step : Evaluates p (if b then s else t) env more r rest) :
    Evaluates p (.ite c s t) env cs r rest := by
  let .intro depth expr := he
  let .intro n g := step
  refine .intro (n+depth+1) ?_
  rintro (_|f) hf
  case zero => omega
  simp only [evalStmt.eq_8, runBind, expr f (by omega)]
  cases b <;> exact g f (by omega)

theorem EvaluatesLoop.done (hc : Eventually p c env cs (.bool false) rest) :
    EvaluatesLoop p c s env cs env rest := by
  let .intro depth expr := hc
  refine .intro (depth+2) ?_
  rintro f (_|n) hf hn
  case zero => omega
  simp only [evalStmt.loop.eq_2, runBind, expr f (by omega)]
  cases f with
  | zero => omega
  | succ f => cases f with
    | zero => omega
    | succ f => rw [evalStmt.eq_2, evalExpr.eq_3]; rfl

theorem EvaluatesLoop.step {afterTest : Calls} (hc : Eventually p c env cs (.bool true) afterTest)
    (hb : Evaluates p s env afterTest (.continued mid) more)
    (tail : EvaluatesLoop p c s mid more out rest) :
    EvaluatesLoop p c s env cs out rest := by
  let .intro depth expr := hc
  let .intro m h := hb
  let .intro k g := tail
  refine .intro (m+k+depth+1) ?_
  rintro f (_|n) hf hn
  case zero => omega
  simp only [evalStmt.loop.eq_2, runBind, expr f (by omega), h f (by omega)]
  exact g f n (by omega) (by omega)

theorem EvaluatesLoop.runs (it : EvaluatesLoop p c s env cs out rest) :
    Evaluates p (.whileDo c s (.discard .unit)) env cs (.continued out) rest := by
  let .intro m h := it
  refine .intro (m+1) ?_
  rintro (_|f) hf
  case zero => omega
  rw [evalStmt.eq_9]
  exact h f f (by omega) (by omega)

end Gnosis.Verifier.Stream
