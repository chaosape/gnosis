import Language.Cli
import Verifier.StatementAgreement

/-! Check finite case proofs against the actual ML decision tree. The
conclusion is an SL execution with the caller's service trace unchanged. -/
namespace Gnosis.Verifier.Cli
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Verifier.Stream
open Gnosis.Language.Cli (target Library parseLibrary)

inductive Event where
  | operand | terminator | flag | value | unknown
  deriving DecidableEq, Repr

inductive Ahead where
  | last | nextArg | nextChar
  deriving DecidableEq, Repr

inductive Action where
  | leave | stop | takeOne | takeTwo | reject | continueCluster
  deriving DecidableEq, Repr

def policy : Event -> Ahead -> Action
  | .operand, _ => .leave
  | .terminator, _ => .stop
  | .flag, .nextChar => .continueCluster
  | .flag, _ => .takeOne
  | .value, .nextArg => .takeTwo
  | _, _ => .reject

def frame (e : Event) (a : Ahead) :=
  target.frame (.i64 (Int64.ofNat e.ctorIdx)) (.i64 (Int64.ofNat a.ctorIdx))

def Action.code (r : Action) := Int32.ofNat r.ctorIdx

private def branch (env : EvalEnv) : Expr -> Option Bool
  | .binary .i64Eq (.var x) (.i64Lit k) => do
    let some (.i64 n) := env.lookup? x | none
    return n == k
  | _ => none

private theorem branch_ok {env : EvalEnv} {x : Expr} {b : Bool}
    (h : branch env x = some b) (cs : Calls) : Calculates x env cs (.bool b) cs := by
  unfold branch at h
  split at h
  . rename_i name k
    cases read : env.lookup? name with
    | none => simp [read] at h
    | some v =>
      cases v <;> simp [read] at h
      rw [<- h]
      exact .binary (.var read) .i64 rfl
  . contradiction

def replay (env : EvalEnv) : List Bool -> Stmt -> Option Int32
  | [], .return (.i32Lit k) => some k
  | b :: path, .ite test yes no =>
    if branch env test = some b then replay env path (if b then yes else no) else none
  | _, _ => none

theorem replay_sound {env : EvalEnv} {path : List Bool} {s : Stmt} {k : Int32}
    (h : replay env path s = some k) (p : Program) (cs : Calls) :
    Runs p s env cs (.returned (.i32 k)) cs := by
  induction path generalizing s with
  | nil =>
    cases s <;> try contradiction
    rename_i e
    cases e <;> try contradiction
    cases Option.some.inj h
    exact .ret .i32
  | cons b path ih =>
    cases s <;> try contradiction
    rw [replay] at h
    split at h
    . rename_i ok
      exact .branch (branch_ok ok cs) (ih h)
    . contradiction

private def events : List (Prod String Event) :=
  [("operand", .operand), ("terminator", .terminator), ("flag", .flag),
   ("value", .value), ("unknown", .unknown)]

private def columns : List (Prod String Ahead) :=
  [("last", .last), ("nextArg", .nextArg), ("nextChar", .nextChar)]

private def action : Parser Action := do
  match <- nextToken with
  | "leave" => return .leave
  | "stop" => return .stop
  | "takeOne" => return .takeOne
  | "takeTwo" => return .takeTwo
  | "reject" => return .reject
  | "continue" => return .continueCluster
  | t => throw s!"unknown action '{t}'"

abbrev Cases (A : Type) := List (Prod (Prod Event Ahead) A)

def parseSpec := parseAll (do
  expectWords "namespace Gnosis.Cli spec Advance forall event : Event, ahead : Ahead"
  expectWords "ensures action = select event ahead columns [last, nextArg, nextChar]"
  let mut rows : Cases Action := []
  for (name,e) in events do
    expect name
    expectWords "=> ["
    for (_,a) in columns do
      if a != .last then expect ","
      rows := ((e,a), <- action) :: rows
    expect "]"
  expect "end"
  return rows)

def parseBinding := parseAll (do
  expectWords "namespace Gnosis.Cli bind Advance = advance : i64 -> i64 -> i32"
  expectWords "event [operand, terminator, flag, value, unknown]"
  expectWords "ahead [last, nextArg, nextChar]"
  expectWords "action [leave, stop, takeOne, takeTwo, reject, continue] end")

private def direction : Parser Bool := do
  if <- accept "true" then return true
  expect "false"
  return false

def parseProof := parseAll (do
  expectWords "namespace Gnosis.Cli proof Advance by cases event ahead"
  let mut rows : Cases (List Bool) := []
  while <- accept "case" do
    let name <- nextToken
    let some e := events.lookup name | throw "unknown event"
    let col <- nextToken
    let selected := columns.filter (fun x => col == "any" || x.1 == col)
    if selected.isEmpty then throw "unknown lookahead"
    expectWords "=> ["
    let mut path := []
    if !(<- accept "]") then
      path := [<- direction]
      while <- accept "," do path := (<- direction) :: path
      expect "]"
    for (_,a) in selected do
      if (rows.lookup (e,a)).isSome then throw "overlapping cases"
      rows := ((e,a), path.reverse) :: rows
  expect "end"
  return rows)

private def decisionTree : Stmt -> Bool
  | .return (.i32Lit _) => true
  | .ite (.binary .i64Eq (.var _) (.i64Lit _)) l r => decisionTree l && decisionTree r
  | _ => false

private theorem supported {s : Stmt} (h : decisionTree s = true) : Fragment true s := by
  induction s <;> try contradiction
  . rename_i e
    cases e <;> try contradiction
    exact .intro trivial rfl
  . rename_i c l r left right
    cases c <;> try contradiction
    rename_i op a b
    cases op <;> try contradiction
    cases a <;> try contradiction
    cases b <;> try contradiction
    let .intro a b := Bool.and_eq_true_iff.mp h
    exact .intro (.intro trivial trivial) (.intro (left a) (right b))

def accepts (body : Stmt) (spec : Cases Action) (paths : Cases (List Bool)) :=
  events.all fun (_,e) => columns.all fun (_,a) =>
    spec.lookup (e,a) == some (policy e a) &&
    (paths.lookup (e,a)).bind (fun path => replay (frame e a) path body) == some (policy e a).code

structure Verified (impl spec binding proof : String) where
  lib : Library
  contract : Cases Action
  paths : Cases (List Bool)
  parsed : parseLibrary impl = .ok lib
  audited : parseSpec spec = .ok contract
  bound : parseBinding binding = .ok ()
  evidence : parseProof proof = .ok paths
  pureBody : Fragment true lib.body
  coverage : accepts lib.body contract paths = true

private def checked {A : Type} (file : String) (x : Except String A) :
    Except String {y : A // x = .ok y} :=
  match x with
  | .error e => .error (file ++ ": " ++ e)
  | .ok y => .ok (.mk y rfl)

def verify (impl spec binding proof : String) : Except String (Verified impl spec binding proof) := do
  let .mk lib parsed <- checked "CLI implementation" (parseLibrary impl)
  let .mk c audited <- checked "CLI spec" (parseSpec spec)
  let .mk () bound <- checked "CLI binding" (parseBinding binding)
  let .mk paths evidence <- checked "CLI proof" (parseProof proof)
  if tree : decisionTree lib.body = true then
    if ok : accepts lib.body c paths = true then
      return .mk lib c paths parsed audited bound evidence (supported tree) ok
    else throw "missing or incorrect CLI case, action or branch path"
  else throw "expected a pure CLI decision tree"

variable {impl spec binding proof : String}

theorem Verified.case_ok (v : Verified impl spec binding proof) (e : Event) (a : Ahead) :
    v.contract.lookup (e,a) = some (policy e a) /\
    exists path, v.paths.lookup (e,a) = some path /\
      replay (frame e a) path v.lib.body = some (policy e a).code := by
  have ok := v.coverage
  simp only [accepts, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  have row := ok (events[e.ctorIdx]'(by cases e <;> decide)) (List.getElem_mem ..)
    (columns[a.ctorIdx]'(by cases a <;> decide)) (List.getElem_mem ..)
  have he : (events[e.ctorIdx]'(by cases e <;> decide)).2 = e := by cases e <;> rfl
  have ha : (columns[a.ctorIdx]'(by cases a <;> decide)).2 = a := by cases a <;> rfl
  rw [he,ha] at row
  let .intro meaning run := row
  cases paths : v.paths.lookup (e,a) with
  | none => simp [paths] at run
  | some path =>
    rw [paths, Option.bind_some] at run
    exact .intro meaning (.intro path (.intro rfl run))

theorem Verified.guarantee (v : Verified impl spec binding proof)
    (e : Event) (a : Ahead) (p : Program) (cs : Calls) :
    v.contract.lookup (e,a) = some (policy e a) /\
    Runs p v.lib.body (frame e a) cs (.returned (.i32 (policy e a).code)) cs /\
    Evaluates p v.lib.body (frame e a) cs (.returned (.i32 (policy e a).code)) cs := by
  let .intro meaning (.intro _ (.intro _ run)) := v.case_ok e a
  have r := replay_sound run p cs
  exact .intro meaning (.intro r r.sound)

/-- Every successful interpreter result, including results below the
sufficient fuel bound, preserves the entire runtime state. -/
theorem Verified.allReturns (v : Verified impl spec binding proof)
    (e : Event) (a : Ahead) {p : Program} {fuel : Nat} {s t : RuntimeState} {r : EvalResult}
    (run : Primitive.Success (evalStmt {} p .i32 (frame e a) fuel v.lib.body) s r t) :
    r = .returned (.i32 (policy e a).code) /\ t = s := by
  have actual := Fragment.complete v.pureBody run
  have eq := actual.1.unique (v.guarantee e a p s.remainingCalls).2.1
  have same := actual.2.2.frame
  rw [eq.2] at same
  exact .intro eq.1 same

end Gnosis.Verifier.Cli
