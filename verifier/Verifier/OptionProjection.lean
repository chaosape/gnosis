import Verifier.OptionEntry

/-! Prove the first-operand result of a selector on all successful leaf
invocations. Keep the parser frame immutable while computing operand
slices. Rule out error and display branches only from proved facts.
Other tests require both continuations to return the same index. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (Command OptionDecl Library)
open Gnosis.Libraries.Arguments (View)

structure Frame (opts : Options) (i n : Int32) (env : EvalEnv) : Prop where
  index : env.lookup? "cli_index" = some (.i32 i)
  left : env.lookup? "cli_left" = some (.i32 n)
  invalid : env.lookup? "cli_invalid" = some (.bool false)
  display : forall d, List.Mem d opts -> Command.isDisplay d.long = true ->
    env.lookup? d.slot = some (.i32 0)

variable {opts : Options} {i n : Int32} {env : EvalEnv} {argv : View}
  {xs : List String} {x : String} {p : Program} {s : Stmt}

theorem frameFrom (l : Layout opts) {ws : Values} {r : Result}
    (last : Tracks argv blank r.hits ws)
    (ordinary : r.hits.any (fun h => Command.isDisplay h.1) = false)
    (base : EvalEnv) (pos : Int64) :
    Frame opts (firstOperand argv r) (Int32.ofNat r.operands.length)
      (state opts base (finished (argv.words.length - r.operands.length) r.operands.length pos) ws) := by
  refine .mk (indexAt l) (leftAt l) ?_ ?_
  . rw [state, slotsGet l (by decide)]
    rfl
  intro d mem flag
  rw [state, slotGet l mem, last.absent]
  . rfl
  intro h hit eq
  have bad := (List.any_eq_true (p := fun h : Hit => Command.isDisplay h.1)).mpr
    (.intro h (.intro hit (by rw [eq]; exact flag)))
  simp [ordinary] at bad

theorem frame (l : Layout opts) {ws : Values} {r : Result}
    (last : Tracks argv blank r.hits ws)
    (ordinary : r.hits.any (fun h => Command.isDisplay h.1) = false)
    (name : String) (pos : Int64) :
    Frame opts (firstOperand argv r) (Int32.ofNat r.operands.length)
      (finishAt opts name argv r pos ws) :=
  frameFrom l last ordinary _ pos

def scratch (opts : Options) (x : String) :=
  !(reserved.contains x) && opts.all (fun d => x != d.slot)

inductive Locals (opts : Options) (i n : Int32) : List String -> EvalEnv -> Prop
  | start {g} : Frame opts i n g -> Locals opts i n [] g
  | push {xs g x} : scratch opts x = true -> Locals opts i n xs g ->
    (z : Int32) -> Locals opts i n (x :: xs) (g.bind x (.i32 z))

theorem Locals.frame (h : Locals opts i n xs env) : Frame opts i n env := by
  induction h with
  | start base => exact base
  | @push xs g x ok _ z ih =>
    simp only [scratch, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem, List.all_eq_true, bne_iff_ne] at ok
    have safe (y) (a : Membership.mem reserved y) : Not (x = y) :=
      fun e => ok.1 (by rw [e]; exact a)
    exact .mk ((underneath (safe _ (by decide))).trans ih.index)
      ((underneath (safe _ (by decide))).trans ih.left)
      ((underneath (safe _ (by decide))).trans ih.invalid)
      (fun d mem f => (underneath (ok.2 d mem)).trans (ih.display d mem f))

theorem Locals.store (h : Locals opts i n xs env) (mem : List.Mem x xs) (v : Int32) :
    exists out, env.assign x (.i32 v) = some out /\ Locals opts i n xs out := by
  induction h with
  | start => cases mem
  | @push ys g y ok prev z ih =>
    by_cases eq : y = x
    . subst y
      exact .intro _ (.intro (by simp [EvalEnv.assign, EvalEnv.assign.go, EvalEnv.bind])
        (.push ok prev v))
    cases mem with
    | head => contradiction
    | tail _ m =>
      let .intro _ (.intro put next) := ih m
      exact .intro _ (.intro (behind eq put) (.push ok next z))

-- The executable passes below return proofs with no data-dependent
-- search or evaluation of a concrete argument vector.
def Integer (e : Expr) := forall {opts i n env}, Frame opts i n env ->
  exists v, forall cs, Calculates e env cs (.i32 v) cs

def integer : (e : Expr) -> Option (PLift (Integer e))
  | .i32Lit v => some (.up (fun _ => .intro v (fun _ => .i32)))
  | .var x =>
    if hi : x = "cli_index" then some (.up (by
      subst x; intro _ i _ _ f; exact .intro i (fun _ => .var f.index)))
    else if hn : x = "cli_left" then some (.up (by
      subst x; intro _ _ n _ f; exact .intro n (fun _ => .var f.left)))
    else none
  | .binary .i32Add a b => do
    let .up l <- integer a
    let .up r <- integer b
    return .up (by
      intro _ _ _ _ f
      let .intro u h := l f
      let .intro w k := r f
      exact .intro (u+w) (fun _ => .add32 (h _) (k _)))
  | .binary .i32Sub a b => do
    let .up l <- integer a
    let .up r <- integer b
    return .up (by
      intro _ _ _ _ f
      let .intro u h := l f
      let .intro w k := r f
      exact .intro (u-w) (fun _ => .sub32 (h _) (k _)))
  | _ => none

def PureTest (e : Expr) := forall {opts i n env}, Frame opts i n env ->
  exists b, forall cs, Calculates e env cs (.bool b) cs

def pureTest : (e : Expr) -> Option (PLift (PureTest e))
  | .unary .i32SgtZero e => do
    let .up compute <- integer e
    return .up (by
      intro _ _ _ _ f
      let .intro u h := compute f
      exact .intro (decide (0 < u)) (fun _ => .gt32 (h _) rfl))
  | .unary .i32EqZero e => do
    let .up compute <- integer e
    return .up (by
      intro _ _ _ _ f
      let .intro u h := compute f
      exact .intro (u == 0) (fun _ => .eq32 (h _) rfl))
  | _ => none

def Silent (xs : List String) (s : Stmt) :=
  forall {opts i n env} (p : Program), Locals opts i n xs env ->
  exists out, Locals opts i n xs out /\ forall cs, Runs p s env cs (.continued out) cs

def silent (xs : List String) : (s : Stmt) -> Option (PLift (Silent xs s))
  | .discard .unit => some (.up (fun _ h => .intro _ (.intro h (fun _ => .discard .unit))))
  | .assign x e => do
    if mem : Membership.mem xs x then
      let .up compute <- integer e
      return .up (by
        intro _ _ _ _ _ h
        let .intro v val := compute h.frame
        let .intro g (.intro put next) := h.store mem v
        exact .intro g (.intro next (fun _ => .assign (val _) put)))
    else none
  | .seq a b => do
    let .up l <- silent xs a
    let .up r <- silent xs b
    return .up (by
      intro _ _ _ _ p h
      let .intro _ (.intro m run) := l p h
      let .intro g (.intro next k) := r p m
      exact .intro g (.intro next (fun _ => .seq (run _) (k _))))
  | .ite e a b => do
    let .up test <- pureTest e
    let .up l <- silent xs a
    let .up r <- silent xs b
    return .up (by
      intro _ _ _ _ p h
      let .intro flag val := test h.frame
      have branch : Silent xs (if flag then a else b) := by split <;> assumption
      let .intro g (.intro next k) := branch p h
      exact .intro g (.intro next (fun _ => .branch (val _) (k _))))
  | _ => none

def Never (opts : Options) (e : Expr) :=
  forall {i n env}, Frame opts i n env -> forall cs, Calculates e env cs (.bool false) cs

def unreachableTest (opts : Options) : (e : Expr) -> Option (PLift (Never opts e))
  | .var x =>
    if h : x = "cli_invalid" then
      some (.up (by subst x; intro _ _ _ f _; exact .var f.invalid))
    else none
  | .unary .i32SgtZero (.var x) =>
    if h : opts.any (fun d => d.slot == x && Command.isDisplay d.long) then
      some (.up (by
        intro _ _ _ f _
        let .intro d (.intro mem hit) := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        have eq := hit.1
        subst x
        exact .gt32 (.var (f.display _ mem hit.2)) rfl))
    else none
  | _ => none

def Test (e : Expr) := forall {opts i n env} (argv : View), Frame opts i n env ->
  exists b reads, Statement.Argv.Checks argv reads /\
    forall cs, Calculates e env (reads ++ cs) (.bool b) cs

def test : (e : Expr) -> Option (PLift (Test e))
  | .unary .i64SltZero (.stream .argByte [.i32Lit j, .i64Lit k]) =>
    some (.up (by
      intro _ _ _ _ argv _
      exact .intro (decide (Statement.Argv.value argv j k < 0))
        (.intro [Statement.Argv.read argv j k] (.intro (prepend (fun _ h => nomatch h))
          (fun _ => .lt64 (.call (.cons .i32 (.cons .i64 .nil)) rfl) rfl)))))
  | e => do
    let .up pureCheck <- pureTest e
    return .up (by
      intro _ _ _ _ _ f
      let .intro b h := pureCheck f
      exact .intro b (.intro [] (.intro (fun _ h => nomatch h) h)))

def Projects (opts : Options) (xs : List String) (s : Stmt) :=
  forall {i n env} (p : Program) (argv : View), Locals opts i n xs env ->
    exists cs, Statement.Argv.Checks argv cs /\ Runs p s env cs (.returned (.i32 i)) []

def projects (opts : Options) (xs : List String) :
    (s : Stmt) -> Option (PLift (Projects opts xs s))
  | .local x .i32 (.i32Lit v) k => do
    if ok : scratch opts x then
      let .up next <- projects opts (x :: xs) k
      return .up (by
        intro i _ _ p argv h
        let .intro cs (.intro valid run) := next p argv (.push ok h v)
        exact .intro cs (.intro valid (Runs.slot (r := .returned (.i32 i)) x .i32 rfl run)))
    else none
  | .seq a b => do
    let .up l <- silent xs a
    let .up r <- projects opts xs b
    return .up (by
      intro _ _ _ p argv h
      let .intro _ (.intro m step) := l p h
      let .intro cs (.intro valid run) := r p argv m
      exact .intro cs (.intro valid (.seq (step _) run)))
  | .ite e a b => do
    let .up r <- projects opts xs b
    if let some (.up skip) := unreachableTest opts e then
      return .up (by
        intro _ _ _ p argv h
        let .intro cs (.intro valid run) := r p argv h
        exact .intro cs (.intro valid (.branch (skip h.frame _) run)))
    let .up evaluate <- test e
    let .up l <- projects opts xs a
    return .up (by
      intro _ _ _ p argv h
      let .intro flag (.intro reads (.intro good check)) := evaluate argv h.frame
      have next : Projects opts xs (if flag then a else b) := by split <;> assumption
      let .intro cs (.intro valid run) := next p argv h
      exact .intro (reads ++ cs) (.intro (appendChecks good valid) (.branch (check _) run)))
  | .return (.var x) =>
    if eq : x = "cli_index" then some (.up (by
      subst x
      intro _ _ _ _ _ h
      exact .intro [] (.intro (fun _ h => nomatch h) (.ret (.var h.frame.index)))))
    else none
  | _ => none

def First (lib : Library) (p : Program) (command : Option Command) :=
  forall cmd, command = some cmd -> cmd.children = [] ->
    exists e : Linked lib p "gnosis_inputs" cmd, Projects (options cmd) [] e.tail

def checkFirst (lib : Library) (p : Program) :
    (command : Option Command) -> Except String (PLift (First lib p command))
  | none => .ok (.up (by intro _ bad; cases bad))
  | some cmd => do
    if leaf : cmd.children = [] then
      let cert <- link lib p "gnosis_inputs" cmd
      let some (.up proof) := projects (options cmd) [] cert.tail |
        throw "impl: cannot establish the first operand for every successful invocation"
      return .up (by intro _ eq _; cases eq; exact .intro cert proof)
    else return .up (by intro _ eq empty; cases eq; contradiction)

end Gnosis.Verifier.Cli.OptionCode
