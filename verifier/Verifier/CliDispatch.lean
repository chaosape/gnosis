import Verifier.CliTree

namespace Gnosis.Verifier.Cli.OptionCode.Tree
open Gnosis.Language Gnosis.Verifier.Stream Exit
open Gnosis.Language.Cli (Command Library)
open Gnosis.Libraries.Arguments (View)
open Statement.Argv (Checks equalWord contents literal probes probes_checked)
open Gnosis.Language.ML (matchArg)

variable {p : Program} {lib : Library} {c : Command} {path : List String} {off : Nat}
  {name label : String} {argv : View} {xs : List Arg} {x : Arg} {k : Policy} {s : Stmt}
  {g : EvalEnv} {cs : Calls} {m : Message} {i : Int32}

def Static (p : Program) (s : Stmt) (m : Message) (i : Int32) :=
  forall bad, Symbolic.Returns p [] (Quote.summary (.lit (.i32 i))) s (m.trace bad) (m.status bad)

def fixed (p : Program) (s : Stmt) (m : Message) (i : Int32) :
    Except String (PLift (Static p s m i)) := do
  let test := fun bad => Symbolic.check p [] (Quote.summary (.lit (.i32 i))) s
    (m.trace bad) (m.status bad) 1024
  let .up yes <- test true
  let .up no <- test false
  return .up (by intro b; cases b; exact no; exact yes)

theorem Static.delivers (h : Static p s m i) : Delivers p s g argv m i := by
  intro err q
  let w := world g argv blank 0 0 i err q
  have run := h (Symbolic.failed m.width w.replies) w (by intro _ mem; cases mem)
    (Quote.valid argv q w rfl rfl)
  rw [Message.concrete] at run
  exact .intro [] (.intro (fun _ mem => nomatch mem) run)

structure Gate (name label : String) (off : Nat) (s : Stmt) where
  key : String
  yes : Stmt
  no : Stmt
  fresh : Not (name = key)
  small : label.toList.length < 2^63
  ascii : label.toUTF8.data.toList.map UInt8.toNat = label.toList.map Char.toNat
  shape : s = matchArg key (.i32Lit (Int32.ofNat (off+1))) label.toList yes no

def gate (name label : String) (off : Nat) (s : Stmt) :
    Except String (Gate name label off s) := do
  let .local key _ _ (.seq _ (.ite _ yes no)) := s | throw "expected a subcommand comparison"
  if ok : Not (name = key) /\ label.toList.length < 2^63 /\
      label.toUTF8.data.toList.map UInt8.toNat = label.toList.map Char.toNat /\
      s = matchArg key (.i32Lit (Int32.ofNat (off+1))) label.toList yes no then
    return .mk key yes no ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  throw s!"incorrect subcommand comparison for '{label}'"

def Ready (p : Program) (name : String) (s : Stmt) (argv : View) (k : Policy) (c : Command)
    (path : List String) (off : Nat) (args : List Arg) :=
  forall g : EvalEnv, g.lookup? name = some (.i32 (Int32.ofNat argv.words.length)) ->
    Settled p s g argv k c path off args

theorem Gate.step (a : Gate name label off s) (size : Sized argv)
    (start : Remaining argv off (x :: xs))
    (yes : x = label.toUTF8.data.toList -> Ready p name a.yes argv k c path off (x :: xs))
    (no : Not (x = label.toUTF8.data.toList) -> Ready p name a.no argv k c path off (x :: xs)) :
    Ready p name s argv k c path off (x :: xs) := by
  intro env arg
  let i := Int32.ofNat (off+1)
  let flag := equalWord argv i label.toList
  have eq : flag = true <-> x = label.toUTF8.data.toList := by
    unfold flag equalWord contents i
    rw [(start.index size).2.2, <- a.ascii,decide_eq_true_eq]
    exact List.map_inj_right (fun _ _ => UInt8.toNat_inj.mp)
  let next := env.bind a.key (.bool flag)
  have lookup : next.lookup? name = some (.i32 (Int32.ofNat argv.words.length)) := by
    rw [show next = env.bind a.key (.bool flag) from rfl,underneath (Ne.symm a.fresh),arg]
  have selected : Settled p (if flag then a.yes else a.no) next argv k c path off (x :: xs) := by
    split
    . exact yes (eq.mp (by assumption)) next lookup
    . exact no (mt eq.mpr (by assumption)) next lookup
  rcases selected with ok | reject
  . let .intro out (.intro picked reached) := ok
    refine .inl (.intro out (.intro picked ?_))
    rw [a.shape]
    refine Arrived.wrap (.compare a.key i label.toList) reached
      (probes_checked argv i 0 label.toList.length) ?_
    intro y n cs v rest step
    exact Statement.Argv.branch (argv := argv) (env := env) (key := a.key) (i := i)
      (z := .returned v) (yes := y) (no := n) literal label.toList a.small step
  let .intro m (.intro j (.intro why deliver)) := reject
  refine .inr (.intro m (.intro j (.intro why ?_)))
  intro err q
  let .intro reads (.intro valid run) := deliver err q
  refine .intro (probes argv i 0 label.toList.length ++ reads)
    (.intro (appendChecks (probes_checked _ _ _ _) valid) ?_)
  rw [a.shape,List.append_assoc]
  exact Statement.Argv.branch (argv := argv) (env := env) (key := a.key) (i := i)
    (z := .returned (.i32 (m.expected argv j err q).status)) (yes := a.yes) (no := a.no)
    literal label.toList a.small run

def Branches (p : Program) (lib : Library) (name : String) (k : Policy) (c : Command)
    (path : List String) (off : Nat) (ds : List Command) (s : Stmt) :=
  forall l b d t (v : Verified l b d t), lib = v.lib ->
  forall argv x xs, Sized argv -> Remaining argv off (x :: xs) -> Ordinary x ->
    c.children.find? (named x) = ds.find? (named x) ->
    Ready p name s argv k c path off (x :: xs)

abbrev CheckNode (p : Program) (lib : Library) (name : String) (k : Policy) :=
  (c : Command) -> (path : List String) -> (off depth : Nat) -> (s : Stmt) ->
    Except String (PLift (At p lib name k c path off s))

def branches (check : CheckNode p lib name k) (c : Command) (path : List String)
    (off depth : Nat) (group : Not (c.children = [])) : (ds : List Command) -> (s : Stmt) ->
    Except String (PLift (Branches p lib name k c path off ds s))
  | [], s => do
    let .up h <- fixed p s (diagnostic k c path "unknown command" true) (Int32.ofNat (off+1))
    return .up (by
      intro _ _ _ _ _ _ argv x xs _ _ normal miss env _
      exact .inr (.intro _ (.intro _ (.intro (.unknown group normal miss) h.delivers))))
  | d :: ds, s => do
    let a <- gate name d.name off s
    let .up selected <- check d (path ++ [d.name]) (off+1) (depth+1) a.yes
    let .up other <- branches check c path off (depth+1) group ds a.no
    return .up (by
      intro l b u t v same argv x xs size start normal find
      apply a.step size start
      . intro eq env arg
        have pick : c.children.find? (named x) = some d := by
          rw [find,List.find?_cons,show named x d = true from beq_iff_eq.mpr eq.symm]
        rcases selected l b u t v same argv xs env size start.next arg with ok | early
        . let .intro (trail,r) (.intro accepted arrived) := ok
          exact .inl (.intro _ (.intro (.child pick accepted) (arrived.next pick)))
        let .intro msg (.intro i (.intro why run)) := early
        exact .inr (.intro _ (.intro _ (.intro (.child normal pick why) run)))
      intro ne
      exact other l b u t v same argv x xs size start normal
        (by rw [find,List.find?_cons, show named x d = false from beq_eq_false_iff_ne.mpr (Ne.symm ne)]))

def testEmpty (name : String) (off : Nat) :=
  Expr.unary .i32EqZero (.binary .i32Sub (.var name) (.i32Lit (Int32.ofNat off)))

theorem select {yes no : Stmt} (size : Sized argv) (start : Remaining argv off xs)
    (success : xs = [] -> Ready p name yes argv k c path off xs)
    (failure : forall x rest, xs = x :: rest -> Ready p name no argv k c path off xs) :
    Ready p name (.ite (testEmpty name off) yes no) argv k c path off xs := by
  intro env arg
  have body : Settled p (if xs.isEmpty then yes else no) env argv k c path off xs := by
    cases xs with
    | nil => exact success rfl env arg
    | cons x rest => exact failure x rest rfl env arg
  have guard (calls : Calls) : Calculates (testEmpty name off) env calls (.bool xs.isEmpty) calls := by
    refine .eq32 (.sub32 (.var arg) .i32) ?_
    have small := size.1
    unfold fits at small
    have eq := start.count
    rw [<- eq,Nat.add_comm,Int32.ofNat_add,Int32.add_sub_cancel]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, <- Int32.toInt_inj,Int32.toInt_ofNat_of_lt (by omega),Int32.toInt_zero]
    simp
  rcases body with ok | early
  . let .intro out (.intro picked reached) := ok
    refine .inl (.intro out (.intro picked ?_))
    exact Arrived.wrap (reads := []) (.test (testEmpty name off)) reached
      (fun _ m => nomatch m) (fun _ _ _ _ _ run => .branch (guard _) run)
  let .intro msg (.intro idx (.intro why run)) := early
  refine .inr (.intro _ (.intro _ (.intro why ?_)))
  intro err q
  let .intro reads (.intro legal pathRun) := run err q
  exact .intro reads (.intro legal (.branch (guard _) pathRun))

def group (check : CheckNode p lib name k) (c : Command) (path : List String)
    (off depth : Nat) (s : Stmt) (more : Not (c.children = [])) :
    Except String (PLift (At p lib name k c path off s)) := do
  let .ite _ yes no := s | throw "expected command dispatch"
  if shape : s = .ite (testEmpty name off) yes no /\
      c.children.find? (named shortHelp) = none /\
      c.children.find? (named longHelp) = none /\
      c.children.find? (named usage) = none then
    let .up missing <- fixed p yes (diagnostic k c path "missing command" false) 0
    let a <- gate name "-h" off no
    let b <- gate name "--help" off a.no
    let u <- gate name "--usage" off b.no
    let .up short <- fixed p a.yes (messageAt path k c (.page true false)) 0
    let .up long <- fixed p b.yes (messageAt path k c (.page true false)) 0
    let .up synopsis <- fixed p u.yes (messageAt path k c (.page false true)) 0
    let .up children <- branches check c path off (depth+3) more c.children u.no
    return .up (by
      rw [shape.1]
      intro i j l t v eq argv args env size start arg
      refine select size start ?_ ?_ env arg
      . intro empty
        subst args
        exact fun _ _ => .inr (.intro _ (.intro _ (.intro (.missing more) missing.delivers)))
      intro x rest words
      subst args
      apply a.step size start
      . exact fun h _ _ => .inr (.intro _ (.intro _ (.intro (.help more (.inl h) (by rw [h]; exact shape.2.1)) short.delivers)))
      intro notShort
      apply b.step size start
      . exact fun h _ _ => .inr (.intro _ (.intro _ (.intro (.help more (.inr h) (by rw [h]; exact shape.2.2.1)) long.delivers)))
      intro notLong
      apply u.step size start
      . intro h
        subst x
        exact fun _ _ => .inr (.intro _ (.intro _ (.intro (.synopsis more shape.2.2.2) synopsis.delivers)))
      intro notUsage
      exact children i j l t v eq argv x rest size start
        (.intro notShort (.intro notLong notUsage)) rfl)
  throw "unexpected argc test or reserved child name in command group"

def checkNode (p : Program) (lib : Library) (name : String) (k : Policy) :
    Nat -> CheckNode p lib name k
  | 0 => fun _ _ _ _ _ => .error "command nesting limit reached"
  | n+1 => fun c path off depth s =>
    if last : c.children = [] then leafCheck p lib name k c path off depth s last
    else group (checkNode p lib name k n) c path off depth s last

/-- Every argument vector either selects an application according to the
reviewed grammar or has a specified early return at the selected node. -/
def Total (p : Program) (c : Command) (k : Policy) (argv : View) :=
  (exists out, Invocation c argv.words out /\ EntryAt p argv c out) \/
    exists m i, Early k argv c [c.name] 0 argv.words m i /\
      forall err q, EntryCase.Realized p (m.expected argv i err q)

theorem total (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    (entry : lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 s))
    (checked : At p lib name k c [c.name] 0 s)
    {a b u d : String} (v : Verified a b u d) (same : lib = v.lib) (size : Sized argv) :
    Total p c k argv := by
  have arg : (arguments name argv.words.length).lookup? name = some (.i32 (Int32.ofNat argv.words.length)) := by
    simp [arguments,EvalEnv.lookup?]
  rcases checked a b u d v same argv argv.words _ size (.mk (Nat.zero_add _) rfl) arg with ok | abort
  . let .intro out (.intro chosen reached) := ok
    exact .inl (.intro out (.intro chosen (.intro name (.intro s (.intro entry reached)))))
  let .intro msg (.intro j (.intro why delivered)) := abort
  refine .inr (.intro msg (.intro j (.intro why ?_)))
  intro err q
  let .intro _ (.intro valid run) := delivered err q
  exact Paths.realized typed covered entry valid run

def check (p : Program) (lib : Library) (c : Command) (k : Policy) :
    Except String (PLift (exists name s,
      lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 s) /\
      At p lib name k c [c.name] 0 s)) := do
  let some (.mk _ [(name,.i32)] .i32 s) := lookupFunction p p.entry | throw "expected CLI entry"
  if entry : lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 s) then
    let .up h <- checkNode p lib name k 256 c [c.name] 0 0 s
    return .up (.intro name (.intro s (.intro entry h)))
  throw "invalid CLI entry name"

end Gnosis.Verifier.Cli.OptionCode.Tree
