import Verifier.CliExitSoundness
import Verifier.CliArrival

/-! A command tree consumes a word per dispatch. Each early exit
belongs to a particular node, full command path and argument index.
The entry guard uses the original argc even under nested comparisons. -/
namespace Gnosis.Verifier.Cli.OptionCode.Tree
open Gnosis.Language Gnosis.Verifier.Stream Exit
open Gnosis.Language.Cli (Command Library)
open Gnosis.Libraries.Arguments (View)
open Statement.Argv (Checks)

def shortHelp := "-h".toUTF8.data.toList
def longHelp := "--help".toUTF8.data.toList
def usage := "--usage".toUTF8.data.toList

def Ordinary (x : Arg) := Not (x = shortHelp) /\ Not (x = longHelp) /\ Not (x = usage)

inductive Early (k : Policy) (argv : View) :
    Command -> List String -> Nat -> List Arg -> Message -> Int32 -> Prop where
  | parsed {c : Command} {path off xs r z} :
      c.children = [] -> Parsed (options c) xs [] r -> finish c r = some z ->
      Early k argv c path off xs (messageAt path k c z) (quotedAt c (firstOperand argv r) z)
  | rejected {c : Command} {path off xs f} :
      c.children = [] -> Rejected (options c) xs [] f -> (o : Offense argv (options c) f) ->
      Early k argv c path off xs (messageAt path k c (refuse f o.key))
        (quotedAt c o.cursor.index (refuse f o.key))
  | missing {c : Command} {path off} : Not (c.children = []) ->
      Early k argv c path off [] (diagnostic k c path "missing command" false) 0
  | help {c : Command} {path off x xs} : Not (c.children = []) ->
      (x = shortHelp \/ x = longHelp) -> c.children.find? (named x) = none ->
      Early k argv c path off (x :: xs) (messageAt path k c (.page true false)) 0
  | synopsis {c : Command} {path off xs} : Not (c.children = []) ->
      c.children.find? (named usage) = none ->
      Early k argv c path off (usage :: xs) (messageAt path k c (.page false true)) 0
  | unknown {c : Command} {path off x xs} : Not (c.children = []) -> Ordinary x ->
      c.children.find? (named x) = none ->
      Early k argv c path off (x :: xs) (diagnostic k c path "unknown command" true)
        (Int32.ofNat (off+1))
  | child {c d : Command} {path off x xs m i} : Ordinary x ->
      c.children.find? (named x) = some d ->
      Early k argv d (path ++ [d.name]) (off+1) xs m i ->
      Early k argv c path off (x :: xs) m i

private theorem noDisplay {hs : List Hit}
    (ordinary : hs.any (fun h => Command.isDisplay h.1) = false) :
    recent "help" hs = none /\ recent "usage" hs = none := by
  induction hs with
  | nil => exact .intro rfl rfl
  | cons x xs ih =>
    cases x with | mk key val =>
    simp [Command.isDisplay] at ordinary
    have rest := ih (by simpa [Command.isDisplay] using ordinary.2)
    simp [recent, rest.1, rest.2, Ne.symm ordinary.1.1, Ne.symm ordinary.1.2]

private theorem regular {c : Command} {r : Result}
    (ordinary : r.hits.any (fun h => Command.isDisplay h.1) = false)
    (lo : c.minimum <= r.operands.length)
    (hi : c.unlimited = true \/ r.operands.length <= c.operands.length) :
    finish c r = none := by
  have plain := noDisplay ordinary
  have valid : (!c.unlimited && decide (c.operands.length < r.operands.length)) = false := by
    rcases hi with free | bound
    . simp [free]
    simp [Nat.not_lt.mpr bound]
  simp [finish,page,seen,plain.1,plain.2,Nat.not_lt.mpr lo,valid]

/-- A successful selection cannot be discharged using the exit theorem. -/
theorem Early.excludes {k : Policy} {c : Command} {argv : View} {path off args m i out}
    (h : Early k argv c path off args m i) (ok : Invocation c args out) : False := by
  induction h generalizing out with
  | parsed terminal parse why =>
    cases ok with
    | leaf _ other ordinary lo hi =>
      have eq := Option.some.inj (parse.complete.symm.trans other.complete)
      cases eq
      rw [regular ordinary lo hi] at why
      contradiction
    | child pick _ => rw [terminal] at pick; contradiction
  | rejected terminal failed _ =>
    cases ok with
    | leaf _ other _ _ _ =>
      have bad := failed.none.symm.trans other.complete
      contradiction
    | child pick _ => rw [terminal] at pick; contradiction
  | missing group =>
    cases ok with
    | leaf terminal _ _ _ _ => exact group terminal
  | help group _ absent | synopsis group absent | unknown group _ absent =>
    cases ok with
    | leaf terminal _ _ _ _ => exact group terminal
    | child pick _ => rw [absent] at pick; contradiction
  | child _ atChild _ ih =>
    cases ok with
    | leaf terminal _ _ _ _ => rw [terminal] at atChild; contradiction
    | child pick selected =>
      rw [pick] at atChild
      cases atChild
      exact ih selected

def Delivers (p : Program) (s : Stmt) (g : EvalEnv) (argv : View) (m : Message) (i : Int32) :=
  forall err q, let row := m.expected argv i err q
    exists reads, Checks argv reads /\
      Runs p s g (reads ++ row.calls) (.returned (.i32 row.status)) []

def Settled (p : Program) (s : Stmt) (g : EvalEnv) (argv : View)
    (k : Policy) (c : Command) (path : List String) (off : Nat) (args : List Arg) :=
  (exists out, Invocation c args out /\ Arrived p s g argv c out) \/
  exists m i, Early k argv c path off args m i /\ Delivers p s g argv m i

def At (p : Program) (provider : Library) (name : String)
    (k : Policy) (c : Command) (path : List String) (off : Nat) (s : Stmt) :=
  forall l b d t (v : Verified l b d t), provider = v.lib ->
  forall argv args g, Sized argv -> Remaining argv off args ->
    g.lookup? name = some (.i32 (Int32.ofNat argv.words.length)) ->
    Settled p s g argv k c path off args

variable {p : Program} {lib : Library} {c : Command} {path : List String} {off : Nat}
  {name : String} {argv : View} {xs : List Arg} {x : Arg} {k : Policy} {s : Stmt}
  {g : EvalEnv} {cs rest : Calls} {result : Value} {opts : Options}

def push (g : EvalEnv) (off n : Nat) :=
  (g.bind "cli_start" (.i32 (Int32.ofNat (off+1)))).bind "cli_count" (.i32 (Int32.ofNat n))

theorem enterAt {depth : Nat} {controller tail : Stmt} (fresh : Not (name = "cli_start"))
    (start : Remaining argv off xs) (arg : g.lookup? name = some (.i32 (Int32.ofNat argv.words.length)))
    (run : Runs p (.seq (loop opts (.ofSize (14 + opts.length + depth)) controller) tail)
      (state opts (push g off xs.length) (atWord off xs.length 0) blank) cs (.returned result) rest) :
    Runs p (bodyAt depth off opts name controller tail) g cs (.returned result) rest := by
  have count : (g.bind "cli_start" (.i32 (Int32.ofNat (off+1)))).lookup? name =
      some (.i32 (Int32.ofNat argv.words.length)) := by rw [underneath (Ne.symm fresh),arg]
  refine Runs.bind (r := .returned result) _ .i32 ?_
  have sub := Calculates.sub32 (cs := cs) (.var count) (Calculates.i32 (y := Int32.ofNat off))
  have eq : Int32.ofNat argv.words.length - Int32.ofNat off = Int32.ofNat xs.length := by
    rw [<- start.count, Nat.add_comm, Int32.ofNat_add, Int32.add_sub_cancel]
  rw [eq] at sub
  refine Runs.bind (r := .returned result) _ sub ?_
  refine Runs.slot (r := .returned result) _ (.var (v := .i32 (Int32.ofNat (off+1))) rfl) rfl ?_
  refine Runs.slot (r := .returned result) _ (.var (v := .i32 (Int32.ofNat xs.length)) rfl) rfl ?_
  refine Runs.slot (r := .returned result) _ .bool rfl ?_
  refine Runs.slot (r := .returned result) _ .bool rfl ?_
  refine Runs.slot (r := .returned result) _ .i64 rfl ?_
  refine Runs.slot (r := .returned result) _ .bool rfl ?_
  refine Runs.slot (r := .returned result) _ .i64 rfl ?_
  exact initSlots opts run

theorem leaf {depth : Nat} {tail : Stmt} (fresh : Not (name = "cli_start"))
    (l : Layout (options c)) (terminal : c.children = []) (checked : Covered path p tail c k)
    (project : Projection.Ready p c tail) :
    At p lib name k c path off (bodyAt depth off (options c) name lib.body tail) := by
  intro _ _ _ _ v same argv args g size start arg
  subst lib
  let base := push g off args.length
  rcases outcomes (options c) args with good | bad
  . let .intro r parse := good
    let .intro pos (.intro ws (.intro tr (.intro reads (.intro valid run)))) :=
      parseLoop (p := p) (base := base) l v (.ofSize (14 + (options c).length + depth)) size parse start (k := 0) rfl blank
    cases why : finish c r with
    | none =>
      refine .inl (.intro _ (.intro (accepted terminal parse why) ?_))
      let env := state (options c) base
        (finished (argv.words.length - r.operands.length) r.operands.length pos) ws
      refine .intro c (.intro (.parse depth off name v.lib.body) (.intro tail (.intro env
        (.intro reads (.intro (.here terminal) (.mk rfl valid (indexAt l) (leftAt l)
          (.intro ws (.intro tr (fun _ hit => slotGet l hit)))
          (Projection.reached project l size start parse tr terminal why base) ?_))))))
      intro body cs result rest next
      exact enterAt fresh start arg (.seq (run _) next)
    | some z =>
      refine .inr (.intro _ (.intro _ (.intro (.parsed terminal parse why) ?_)))
      intro err q
      have h := parsedFacts l tr why pos size parse start base err q
      exact .intro reads (.intro valid (enterAt fresh start arg
        (.seq (run _) (Exit.returns checked h.1 h.2.1 _ err q h.2.2))))
  let .intro f reject := bad
  let .intro o (.intro ws (.intro _ (.intro tr (.intro reads (.intro valid run))))) :=
    rejectLoop (p := p) (base := base) l v (.ofSize (14 + (options c).length + depth)) size reject start (k := 0) rfl blank
  refine .inr (.intro _ (.intro _ (.intro (.rejected terminal reject o) ?_)))
  intro err q
  have h := rejectedFacts (g := base) l tr o err q
  exact .intro reads (.intro valid (enterAt fresh start arg
    (.seq (run _) (Exit.returns checked h.1 h.2.1 _ err q h.2.2))))

def leafCheck (p : Program) (lib : Library) (name : String) (k : Policy) (c : Command)
    (path : List String) (off depth : Nat) (s : Stmt) (terminal : c.children = []) :
    Except String (PLift (At p lib name k c path off s)) := do
  let some tail := continuation s | throw "expected a command leaf"
  if fresh : Not (name = "cli_start") then
    if ready : layout (options c) then
      if eq : s = bodyAt depth off (options c) name lib.body tail then
        let .up checked <- checkAt path p tail c k
        let .up project <- Projection.check p c tail
        return .up (by rw [eq]; exact leaf fresh ((layout_iff _).mp ready) terminal checked project)
  throw "incorrect leaf under command group"

end Gnosis.Verifier.Cli.OptionCode.Tree
