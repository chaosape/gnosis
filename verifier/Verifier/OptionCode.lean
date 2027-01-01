import Verifier.OptionLookup
import Verifier.StatementCoverage

/-! The two option-table scans in the CLI library. The match temporaries
are local to a comparison. Neither the table nor the caller's frame is
restricted to a particular application or argument count. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Statement.Argv (Checks probes value equalWord)
open Gnosis.Language.Cli (OptionDecl)
open Gnosis.Libraries.Arguments (View)
open Lookup (fields assignments shortHit longHit Ready)

abbrev Fields := Prod Int64 Int64
abbrev Register := Fields -> EvalEnv

def registers (base : EvalEnv) (ahead : Int64) (r : Fields) :=
  ((base.bind "cli_event" (.i64 r.1)).bind "cli_ahead" (.i64 ahead)).bind "cli_key" (.i64 r.2)

def push (reg : Register) (k : String) (v : Value) : Register :=
  fun r => (reg r).bind k v

structure Stores (reg : Register) (i : Int32) : Prop where
  index : forall r, (reg r).lookup? "cli_index" = some (.i32 i)
  event : forall r e, (reg r).assign "cli_event" (.i64 e) = some (reg (e,r.2))
  key : forall r k, (reg r).assign "cli_key" (.i64 k) = some (reg (r.1,k))

variable {reg : Register} {i : Int32} {argv : View} {opts : Options}
  {env : EvalEnv} {p : Program} {rest : Calls} {x y : String} {v : Value}

theorem behind {g : EvalEnv} {w : Value} (ne : Not (x = y)) (hit : env.assign y w = some g) :
    (env.bind x v).assign y w = some (g.bind x v) := by
  simp only [EvalEnv.assign] at hit
  cases step : EvalEnv.assign.go y w env.locals with
  | none => simp [step] at hit
  | some us =>
    simp [step] at hit
    subst g
    simp [EvalEnv.assign, EvalEnv.bind, EvalEnv.assign.go, ne, step]

theorem underneath (ne : Not (x = y)) :
    (env.bind x v).lookup? y = env.lookup? y := by
  simp [EvalEnv.lookup?, EvalEnv.bind, ne]

theorem Stores.pushKey (ok : Stores reg i) (k : String) (v : Value)
    (idx : Not (k = "cli_index")) (ev : Not (k = "cli_event")) (key : Not (k = "cli_key")) :
    Stores (push reg k v) i where
  index r := (underneath idx).trans (ok.index r)
  event r e := behind ev (ok.event r e)
  key r n := behind key (ok.key r n)

theorem stores (a : Int64) (ix : env.lookup? "cli_index" = some (.i32 i)) :
    Stores (registers env a) i where
  index _ := by simp [registers, EvalEnv.lookup?, EvalEnv.bind] at *; exact ix
  event _ _ := rfl
  key _ _ := rfl

-- The parser assigns a name determined by its lexical depth. Check the
-- fresh names independently of the size and contents of the caller frame.
structure Temp where
  name : String
  index : Not (name = "cli_index")
  event : Not (name = "cli_event")
  key : Not (name = "cli_key")

def Temp.atDepth (n : Nat) : Temp where
  name := ".match" ++ toString n
  index := by intro h; have e := congrArg (fun s => s.toList.head?) h; cases e
  event := by intro h; have e := congrArg (fun s => s.toList.head?) h; cases e
  key := by intro h; have e := congrArg (fun s => s.toList.head?) h; cases e

def skip := Stmt.discard .unit

def write (d : OptionDecl) : Stmt :=
  .seq (.assign "cli_event" (.i64Lit (Int64.ofNat d.kindCode)))
    (.assign "cli_key" (.i64Lit (Int64.ofNat d.number)))

def short : Options -> Stmt
  | [] => skip
  | d :: ds =>
    .seq (.ite (.binary .i64Eq (.var "cli_ch") (.i64Lit (Int64.ofNat d.shortCode)))
      (write d) skip) (short ds)

def long (key : Temp) : Options -> Stmt
  | [] => skip
  | d :: ds => .seq (ML.matchArg key.name (.var "cli_index") d.longText.toList
      (write d) skip) (long key ds)

def reads (argv : View) (i : Int32) : Options -> Calls
  | [] => []
  | d :: ds => probes argv i 0 d.longText.toList.length ++ reads argv i ds

theorem appendChecks {cs ds : Calls} (a : Checks argv cs) (b : Checks argv ds) :
    Checks argv (cs ++ ds) := fun e h => (List.mem_append.mp h).elim (a e) (b e)

theorem readsChecked (argv : View) (i : Int32) (opts : Options) : Checks argv (reads argv i opts) := by
  induction opts with
  | nil => exact fun _ h => nomatch h
  | cons d ds ih => exact appendChecks (Statement.Argv.probes_checked _ _ _ _) ih

def update (hit : OptionDecl -> Bool) (r : Fields) (d : OptionDecl) :=
  if hit d then fields (some d) else r

theorem writes (ok : Stores reg i) (r : Fields) (d : OptionDecl) (hit : OptionDecl -> Bool) :
    Runs p (if hit d then write d else skip) (reg r) rest
      (.continued (reg (update hit r d))) rest := by
  unfold update
  split
  . exact .seq (.assign .i64 (ok.event ..)) (.assign .i64 (ok.key ..))
  . exact .discard .unit

theorem shortRuns (ok : Stores reg i) {ch : Int64}
    (get : forall r, (reg r).lookup? "cli_ch" = some (.i64 ch)) (opts : Options) (r : Fields) :
    Runs p (short opts) (reg r) rest
      (.continued (reg (opts.foldl (update (shortHit ch)) r))) rest := by
  induction opts generalizing r with
  | nil => exact .discard .unit
  | cons d ds ih =>
    exact .seq (.branch (.binary (.var (get r)) .i64 rfl) (writes ok r d (shortHit ch))) (ih _)

theorem longRuns (ok : Stores reg i) (k : Temp) (table : Ready opts) (r : Fields) :
    Runs p (long k opts) (reg r) (reads argv i opts ++ rest)
      (.continued (reg (opts.foldl (update (longHit argv i)) r))) rest := by
  induction opts generalizing r with
  | nil => exact .discard .unit
  | cons d ds ih =>
    rw [reads, List.append_assoc, long, List.foldl_cons]
    let flag := longHit argv i d
    have tmp := ok.pushKey k.name (.bool flag) k.index k.event k.key
    have test := Statement.Argv.variableIndex (Ne.symm k.index) (ok.index r)
    refine .seq ?_ (ih (.intro (List.pairwise_cons.mp table.1).2
      (fun a h => table.2 a (.tail _ h))) _)
    exact Statement.Argv.branch (z := .continued (push reg k.name (.bool flag)
      (update (longHit argv i) r d))) test d.longText.toList
      (table.2 d (.head _)).2.1 (writes tmp r d (longHit argv i))

end Gnosis.Verifier.Cli.OptionCode
