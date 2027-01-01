import Verifier.OptionCode

/-! Execute the argument classifier over a symbolic caller frame.
Every call consumed by a Path is a read of the same immutable vector. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Statement.Argv (Checks probes value equalWord)
open Gnosis.Libraries.Arguments (View)
open Lookup (assignments shortHit longHit Ready)

structure Keys where
  outer : Temp
  inner : Temp

def Keys.ofSize (n : Nat) : Keys := .mk (.atDepth n) (.atDepth (n+1))

def arg (k : Expr) := Expr.stream .argByte [.var "cli_index", k]

def longArm (opts : Options) (keys : Keys) : Stmt :=
  ML.matchArg keys.outer.name (.var "cli_index") ['-', '-']
    (.assign "cli_event" (.i64Lit 1))
    (.seq (.assign "cli_event" (.i64Lit 4)) (long keys.inner opts))

def shortArm (opts : Options) : Stmt :=
  .bind "cli_ch" (arg (.var "cli_pos"))
    (.seq (.assign "cli_event" (.i64Lit 4))
      (.seq (.ite (.unary .i64SltZero (arg (.binary .i64Add (.var "cli_pos") (.i64Lit 1))))
        skip (.assign "cli_ahead" (.i64Lit 2))) (short opts)))

def dispatch (opts : Options) (keys : Keys) : Stmt :=
  .ite (.binary .i64Eq (arg (.i64Lit 0)) (.i64Lit 45))
    (.bind "cli_second" (arg (.i64Lit 1))
      (.ite (.unary .i64SltZero (.var "cli_second")) skip
        (.ite (.binary .i64Eq (.var "cli_second") (.i64Lit 45))
          (longArm opts keys) (shortArm opts)))) skip

def aheadTest : Stmt :=
  .ite (.unary .i32SgtZero (.binary .i32Sub (.var "cli_left") (.i32Lit 1)))
    (.assign "cli_ahead" (.i64Lit 1)) skip

def Path (p : Program) (argv : View) (s : Stmt) (env out : EvalEnv) :=
  exists cs, Checks argv cs /\ forall rest, Runs p s env (cs ++ rest) (.continued out) rest

variable {argv : View} {env g out : EvalEnv} {p : Program} {i : Int32} {a pos : Int64}
  {s t : Stmt} {cs : Calls} {opts : Options}

theorem prepend {k : Int64} (h : Checks argv cs) :
    Checks argv (Statement.Argv.read argv i k :: cs) := by
  intro e hit
  cases hit with
  | head => exact .intro _ (.intro _ rfl)
  | tail _ m => exact h _ m

theorem Path.silent (h : forall rest, Runs p s env rest (.continued out) rest) :
    Path p argv s env out := .intro [] (.intro (fun _ h => nomatch h) h)

theorem Path.seq (left : Path p argv s env g) (right : Path p argv t g out) :
    Path p argv (.seq s t) env out := by
  let .intro xs (.intro hx l) := left
  let .intro ys (.intro hy r) := right
  refine .intro (xs ++ ys) (.intro (appendChecks hx hy) ?_)
  intro rest
  rw [List.append_assoc]
  exact .seq (l _) (r _)

theorem Path.execution (h : Path p argv s env out) (scope : Statement.Supported s) :
    exists used, forall rest, Statement.Argv.Runs argv .i32 s env (used ++ rest) (.continued out) rest := by
  let .intro xs (.intro valid run) := h
  exact .intro xs (fun rest => Statement.Argv.consumed.mpr
    (.intro ((Statement.eventual scope p).mpr (run rest).sound) valid))

def second (base : EvalEnv) (a b : Int64) : Register :=
  push (registers base a) "cli_second" (.i64 b)

private theorem secondStores (a b : Int64) (ix : env.lookup? "cli_index" = some (.i32 i)) :
    Stores (second env a b) i :=
  (stores a ix).pushKey _ _ (by decide) (by decide) (by decide)

def longFields (opts : Options) (argv : View) (i : Int32) : Fields :=
  if equalWord argv i ['-', '-'] then (1,0) else assignments opts (longHit argv i)

theorem longPath (table : Ready opts) (keys : Keys) (argv : View) (a b : Int64)
    (ix : env.lookup? "cli_index" = some (.i32 i)) :
    Path p argv (longArm opts keys) (second env a b (0,0))
      (second env a b (longFields opts argv i)) := by
  let k := keys.outer
  let flag := equalWord argv i ['-', '-']
  let reg := push (second env a b) k.name (.bool flag)
  have ok := secondStores a b ix
  have tmp : Stores reg i := ok.pushKey _ _ k.index k.event k.key
  have index := Statement.Argv.variableIndex (Ne.symm k.index) (ok.index (0,0))
  let cs := if flag then [] else reads argv i opts
  have valid : Checks argv cs := by
    unfold cs
    split
    . exact fun _ h => nomatch h
    . exact readsChecked _ _ _
  refine .intro (probes argv i 0 2 ++ cs) (.intro
    (appendChecks (Statement.Argv.probes_checked _ _ _ _) valid) ?_)
  intro rest
  rw [List.append_assoc]
  apply Statement.Argv.branch (z := .continued (reg (longFields opts argv i)))
    index ['-', '-'] (by decide)
  change Runs p (if flag then _ else _) (reg (0,0)) (cs ++ rest) _ rest
  simp only [cs, longFields, show equalWord argv i ['-', '-'] = flag from rfl]
  split
  . exact .assign .i64 (tmp.event (0,0) 1)
  . exact .seq (.assign .i64 (tmp.event (0,0) 4)) (longRuns tmp keys.inner table (4,0))

def shortAhead (argv : View) (i : Int32) (pos a : Int64) :=
  if value argv i (pos+1) < 0 then a else 2

theorem shortPath (opts : Options) (argv : View) (a b : Int64)
    (ix : env.lookup? "cli_index" = some (.i32 i))
    (position : env.lookup? "cli_pos" = some (.i64 pos)) :
    Path p argv (shortArm opts) (second env a b (0,0))
      (second env (shortAhead argv i pos a) b (assignments opts (shortHit (value argv i pos)))) := by
  let ch := value argv i pos
  let k := shortAhead argv i pos a
  let reg := fun j => push (second env j b) "cli_ch" (.i64 ch)
  have ok (j) : Stores (reg j) i :=
    (secondStores j b ix).pushKey _ _ (by decide) (by decide) (by decide)
  have index := (secondStores a b ix).index (0,0)
  have get (j) (r) : (reg j r).lookup? "cli_ch" = some (.i64 ch) := rfl
  have atPos : (second env a b (0,0)).lookup? "cli_pos" = some (.i64 pos) := by
    simpa [second, push, registers, EvalEnv.bind, EvalEnv.lookup?] using position
  have offset : (reg a (4,0)).lookup? "cli_pos" = some (.i64 pos) := by
    simpa [reg, second, push, registers, EvalEnv.bind, EvalEnv.lookup?] using position
  refine .intro [Statement.Argv.read argv i pos, Statement.Argv.read argv i (pos+1)]
    (.intro (prepend (prepend (fun _ h => nomatch h))) ?_)
  intro rest
  refine Runs.bind (r := .continued (reg k (assignments opts (shortHit ch)))) "cli_ch"
    (.call (.cons (.var index) (.cons (.var atPos) .nil)) rfl) ?_
  refine .seq (.assign .i64 ((ok a).event (0,0) 4)) (.seq ?_
    (shortRuns (ok k) (get k) opts (4,0)))
  apply Runs.branch (.lt64 (.call (.cons (.var ((ok a).index (4,0)))
    (.cons (.add64 (.var offset) .i64) .nil)) rfl) rfl)
  simp only [k, shortAhead, decide_eq_true_eq]
  split
  . exact .discard .unit
  . exact .assign .i64 rfl

def number (e : Event) := Int64.ofNat e.ctorIdx
def forecast (h : Ahead) := Int64.ofNat h.ctorIdx

def answer (opts : Options) (argv : View) (i : Int32) (pos : Int64) (a : Ahead) :=
  match Lookup.route argv i with
  | .operand => (((0,0) : Fields), a)
  | .long => (longFields opts argv i, a)
  | .short => (assignments opts (shortHit (value argv i pos)),
      if value argv i (pos+1) < 0 then a else Ahead.nextChar)

def after (env : EvalEnv) (result : Prod Fields Ahead) :=
  registers env (forecast result.2) result.1

private theorem load (argv : View) (k : Int64) (ix : env.lookup? "cli_index" = some (.i32 i)) :
    Calculates (arg (.i64Lit k)) env (Statement.Argv.read argv i k :: cs)
      (.i64 (value argv i k)) cs :=
  .call (.cons (.var ix) (.cons .i64 .nil)) rfl

private theorem guardDash {x : Expr} {u : Int64} {b : Bool} {rest : Calls}
    (val : Calculates x env cs (.i64 u) rest) (eq : (u == 45) = b) :
    Calculates (.binary .i64Eq x (.i64Lit 45)) env cs (.bool b) rest := by
  subst b
  exact .binary val .i64 rfl

theorem dispatchPath (table : Ready opts) (keys : Keys) (argv : View) (h : Ahead)
    (ix : env.lookup? "cli_index" = some (.i32 i))
    (position : env.lookup? "cli_pos" = some (.i64 pos)) :
    Path p argv (dispatch opts keys) (registers env (forecast h) (0,0))
      (after env (answer opts argv i pos h)) := by
  let a := forecast h
  let b := value argv i 1
  have index := (stores a ix).index (0,0)
  have readSecond : (second env a b (0,0)).lookup? "cli_second" = some (.i64 b) := rfl
  unfold answer Lookup.route
  by_cases dash : value argv i 0 = 45
  . rw [ite_eq_left dash]
    have first := beq_iff_eq.mpr dash
    by_cases missing : value argv i 1 < 0
    . rw [ite_eq_left missing]
      refine .intro [Statement.Argv.read argv i 0, Statement.Argv.read argv i 1]
        (.intro (prepend (prepend (fun _ bad => nomatch bad))) ?_)
      intro rest
      refine .branch (guardDash (load argv 0 index) first)
        (Runs.bind (r := .continued (second env a b (0,0))) "cli_second" (load argv 1 index) ?_)
      exact .branch (.lt64 (.var readSecond) (decide_eq_true missing)) (.discard .unit)
    rw [ite_eq_right missing]
    by_cases dash2 : value argv i 1 = 45
    . rw [ite_eq_left dash2]
      let .intro xs (.intro ok path) := longPath (p := p) table keys argv a b ix
      refine .intro (Statement.Argv.read argv i 0 :: Statement.Argv.read argv i 1 :: xs)
        (.intro (prepend (prepend ok)) ?_)
      intro rest
      refine .branch (guardDash (load argv 0 index) first)
        (Runs.bind (r := .continued (second env a b (longFields opts argv i))) "cli_second"
          (load argv 1 index) ?_)
      exact .branch (.lt64 (.var readSecond) (decide_eq_false missing))
        (.branch (guardDash (.var readSecond) (beq_iff_eq.mpr dash2)) (path rest))
    . rw [ite_eq_right dash2]
      let .intro xs (.intro ok path) := shortPath (p := p) opts argv a b ix position
      refine .intro (Statement.Argv.read argv i 0 :: Statement.Argv.read argv i 1 :: xs)
        (.intro (prepend (prepend ok)) ?_)
      intro rest
      have eq : forecast (if value argv i (pos+1) < 0 then h else Ahead.nextChar) =
          shortAhead argv i pos a := by unfold shortAhead; split <;> rfl
      change Runs p _ _ _ (.continued (registers env (forecast (if value argv i (pos+1) < 0
        then h else Ahead.nextChar)) (assignments opts (shortHit (value argv i pos))))) rest
      rw [eq]
      refine .branch (guardDash (load argv 0 index) first)
        (Runs.bind (r := .continued (second env (shortAhead argv i pos a) b
          (assignments opts (shortHit (value argv i pos))))) "cli_second" (load argv 1 index) ?_)
      exact .branch (.lt64 (.var readSecond) (decide_eq_false missing))
        (.branch (guardDash (.var readSecond) (beq_eq_false_iff_ne.mpr dash2)) (path rest))
  . rw [ite_eq_right dash]
    refine .intro [Statement.Argv.read argv i 0] (.intro (prepend (fun _ bad => nomatch bad)) ?_)
    exact fun _ => .branch (guardDash (load argv 0 index) (beq_eq_false_iff_ne.mpr dash)) (.discard .unit)

theorem aheadPath (tail : List Arg) (small : tail.length + 1 < 2^31)
    (left : env.lookup? "cli_left" = some (.i32 (Int32.ofNat (tail.length+1)))) :
    Path p argv aheadTest (registers env 0 (0,0)) (registers env (forecast (look [] tail)) (0,0)) := by
  have get : (registers env 0 (0,0)).lookup? "cli_left" = some (.i32 (Int32.ofNat (tail.length+1))) := by
    simpa [registers, EvalEnv.bind, EvalEnv.lookup?] using left
  have cmp : decide (0 < Int32.ofNat (tail.length+1) - 1) = !tail.isEmpty := by
    rw [Int32.ofNat_add, show Int32.ofNat 1 = 1 from rfl, Int32.add_sub_cancel]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Int32.lt_iff_toInt_lt, Int32.toInt_zero, Int32.toInt_ofNat_of_lt (by omega)]
    cases tail <;> simp
  apply Path.silent
  intro rest
  apply Runs.branch (.gt32 (.sub32 (.var get) .i32) cmp)
  cases tail
  . exact .discard .unit
  . exact .assign .i64 rfl

end Gnosis.Verifier.Cli.OptionCode
