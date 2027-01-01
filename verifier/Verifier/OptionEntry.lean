import Verifier.OptionLoop
import Verifier.CliPolicy

/-! Validate the option-loop instance in a linked leaf function, from
its actual i32 argument to the start of application-specific handling.
The continuation is extracted, never prescribed by the loop theorem. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (Command Switch Library)
open Gnosis.Libraries.Arguments (View)

def options (cmd : Command) := cmd.switches.map Switch.option
def temps (opts : Options) := Keys.ofSize (14 + opts.length)

def locals : Options -> Stmt -> Stmt
  | [], k => k
  | d :: ds, k => .local d.slot .i32 (.i32Lit 0) (locals ds k)

def bodyAt (depth off : Nat) (opts : Options) (argName : String) (controller tail : Stmt) :=
  Stmt.bind "cli_start" (.i32Lit (Int32.ofNat (off+1)))
    (.bind "cli_count" (.binary .i32Sub (.var argName) (.i32Lit (Int32.ofNat off)))
      (.local "cli_index" .i32 (.var "cli_start")
        (.local "cli_left" .i32 (.var "cli_count")
          (.local "cli_active" .bool (.boolLit true)
            (.local "cli_invalid" .bool (.boolLit false)
              (.local "cli_rejected" .i64 (.i64Lit 0)
                (.local "cli_attached" .bool (.boolLit false)
                  (.local "cli_pos" .i64 (.i64Lit 1)
                    (locals opts (.seq (loop opts (.ofSize (14 + opts.length + depth)) controller) tail))))))))))

def body := bodyAt 0 0

def arguments (name : String) (n : Nat) : EvalEnv := .mk [(name,.i32 (Int32.ofNat n))]
def caller (name : String) (n : Nat) :=
  ((arguments name n).bind "cli_start" (.i32 1)).bind "cli_count" (.i32 (Int32.ofNat n))

-- Require equality at the entry. An incidental loop in a dead branch,
-- a different control table, or a changed starting cursor cannot qualify.
structure Linked (lib : Library) (p : Program) (entry : String) (cmd : Command) where
  name : String
  tail : Stmt
  param : Not (name = "cli_start")
  layout : Layout (options cmd)
  actual : lookupFunction p entry = some (.mk entry [(name,.i32)] .i32
    (body (options cmd) name lib.body tail))
  scope : Statement.Supported (loop (options cmd) (temps (options cmd)) lib.body)

def continuation : Stmt -> Option Stmt
  | .bind _ _ s | .local _ _ _ s => continuation s
  | .seq _ k => some k
  | _ => none

def link (lib : Library) (p : Program) (entry : String) (cmd : Command) :
    Except String (Linked lib p entry cmd) := do
  let error := "impl: option loop differs from the checked argument parser"
  let some (.mk _ [(name,.i32)] .i32 s) := lookupFunction p entry | throw error
  let some tail := continuation s | throw error
  if fresh : Not (name = "cli_start") then
    if names : layout (options cmd) then
      if found : lookupFunction p entry = some (.mk entry [(name,.i32)] .i32
          (body (options cmd) name lib.body tail)) then
        if ok : Statement.accepts (loop (options cmd) (temps (options cmd)) lib.body) then
          return .mk name tail fresh ((layout_iff _).mp names) found ((Statement.accepts_iff _).mp ok)
  throw error

def Certified (lib : Library) (p : Program) (entry : String) (command : Option Command) :=
  forall cmd, command = some cmd -> cmd.children = [] -> Nonempty (Linked lib p entry cmd)

def check (lib : Library) (p : Program) (entry : String) :
    (command : Option Command) -> Except String (PLift (Certified lib p entry command))
  | none => .ok (.up (by intro _ bad; cases bad))
  | some cmd => do
    if leaf : cmd.children = [] then
      let cert <- link lib p entry cmd
      return .up (by intro _ eq _; cases eq; exact .intro cert)
    else return .up (by intro _ eq empty; cases eq; contradiction)

variable {li ls lb lp : String} {p : Program} {argv : View}
  {opts : Options} {env : EvalEnv} {name entry : String} {cmd : Command}
  {vs : Values} {tail : Stmt} {cs rest : Calls} {result : Value}

theorem initSlots (opts : Options)
    (run : Runs p tail (slots opts env blank) cs (.returned result) rest) :
    Runs p (locals opts tail) env cs (.returned result) rest := by
  induction opts generalizing env with
  | nil => exact run
  | cons d ds ih => exact Runs.slot (r := .returned result) d.slot .i32 rfl (ih run)

theorem enter {n : Nat} {controller : Stmt} (fresh : Not (name = "cli_start"))
    (run : Runs p (.seq (loop opts (temps opts) controller) tail)
      (state opts (caller name n) (atWord 0 n 0) blank) cs (.returned result) rest) :
    Runs p (body opts name controller tail) (arguments name n) cs (.returned result) rest := by
  have count : ((arguments name n).bind "cli_start" (.i32 1)).lookup? name =
      some (.i32 (Int32.ofNat n)) := by
    rw [underneath (Ne.symm fresh)]
    simp [arguments, EvalEnv.lookup?]
  refine Runs.bind (r := .returned result) _ .i32 ?_
  have sub := Calculates.sub32 (cs := cs) (.var count) (Calculates.i32 (y := 0))
  rw [Int32.sub_zero] at sub
  refine Runs.bind (r := .returned result) _ sub ?_
  refine Runs.slot (r := .returned result) _ (.var (v := .i32 1) rfl) rfl ?_
  refine Runs.slot (r := .returned result) _ (.var (v := .i32 (Int32.ofNat n)) rfl) rfl ?_
  refine Runs.slot (r := .returned result) _ .bool rfl ?_
  refine Runs.slot (r := .returned result) _ .bool rfl ?_
  refine Runs.slot (r := .returned result) _ .i64 rfl ?_
  refine Runs.slot (r := .returned result) _ .bool rfl ?_
  refine Runs.slot (r := .returned result) _ .i64 rfl ?_
  exact initSlots opts run

def start (opts : Options) (name : String) (argv : View) :=
  state opts (caller name argv.words.length) (atWord 0 argv.words.length 0) blank

def finishAt (opts : Options) (name : String) (argv : View) (r : Result) (pos : Int64) (ws : Values) :=
  state opts (caller name argv.words.length)
    (finished (argv.words.length - r.operands.length) r.operands.length pos) ws

structure Reached (p : Program) (name : String) (opts : Options) (controller tail : Stmt)
    (argv : View) (r : Result) (pos : Int64) (ws : Values) (reads : Calls) : Prop where
  last : Tracks argv blank r.hits ws
  valid : Statement.Argv.Checks argv reads
  execution : forall rest, Statement.Argv.Runs argv .i32 (loop opts (temps opts) controller)
    (start opts name argv) (reads ++ rest) (.continued (finishAt opts name argv r pos ws)) rest
  resume : forall cs result rest, Runs p tail (finishAt opts name argv r pos ws) cs
    (.returned result) rest ->
    Runs p (body opts name controller tail) (arguments name argv.words.length) (reads ++ cs)
      (.returned result) rest

theorem Linked.parsed (v : Verified li ls lb lp) (e : Linked v.lib p entry cmd)
    {r : Result} (size : Sized argv) (ok : Parsed (options cmd) argv.words [] r) :
    exists pos ws reads, Reached p e.name (options cmd) v.lib.body e.tail argv r pos ws reads := by
  let .intro pos (.intro ws (.intro tracked path)) :=
    parseLoop (off := 0) (k := 0) (p := p) (base := caller e.name argv.words.length)
      e.layout v (temps (options cmd)) size ok (.mk (Nat.zero_add _) rfl) rfl blank
  let .intro reads (.intro valid run) := path
  exact .intro pos (.intro ws (.intro reads (.mk tracked valid
    (fun rest => Statement.Argv.consumed.mpr
      (.intro ((Statement.eventual e.scope p).mpr (run rest).sound) valid))
    (fun cs _ _ last => enter e.param (.seq (run cs) last)))))

/-- The cursor, slot values and argv path refer to a single loop exit.
The continuation premise in Reached is about the actual linked tail. -/
structure ParsedExit {lib : Library} (e : Linked lib p entry cmd)
    (argv : View) (path : List String) (r : Result) : Prop where
  root : path = []
  ordinary : r.hits.any (fun h => Command.isDisplay h.1) = false
  reached : exists pos ws reads,
    Reached p e.name (options cmd) lib.body e.tail argv r pos ws reads /\
    let g := finishAt (options cmd) e.name argv r pos ws
    g.lookup? "cli_index" = some (.i32 (firstOperand argv r)) /\
    g.lookup? "cli_left" = some (.i32 (Int32.ofNat r.operands.length)) /\
    forall d, List.Mem d (options cmd) -> g.lookup? d.slot = some (.i32 (ws d.long))

theorem Linked.parse (v : Verified li ls lb lp) (e : Linked v.lib p entry cmd)
    {path : List String} {r : Result} (leaf : cmd.children = []) (size : Sized argv)
    (ok : Invocation cmd argv.words (path,r)) : ParsedExit e argv path r := by
  have casesLeaf : path = [] /\ Parsed (options cmd) argv.words [] r /\
      r.hits.any (fun h => Command.isDisplay h.1) = false := by
    generalize argv.words = words at *
    cases ok with
    | leaf _ parse run _ _ => exact .intro rfl (.intro parse run)
    | child pick _ => rw [leaf] at pick; contradiction
  let .intro pos (.intro ws (.intro cs reached)) := e.parsed v size casesLeaf.2.1
  exact .mk casesLeaf.1 casesLeaf.2.2 (.intro pos (.intro ws (.intro cs
    (.intro reached (.intro (indexAt e.layout) (.intro (leftAt e.layout)
      (fun _ mem => slotGet e.layout mem)))))))

end Gnosis.Verifier.Cli.OptionCode
