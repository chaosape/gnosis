import Verifier.OptionInhabited
import Verifier.ScanSummary
import Verifier.ScanEffects
import Verifier.ServiceTrace

/-! Instantiate a parametric R path claim after a successful leaf parse.
Only the reader summary is scan-specific. All observed requests and
their ordering come from the application. -/
namespace Gnosis.Verifier.Stream.Scan.Paths
open Gnosis.Language Gnosis.Language.Tokens
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli.OptionCode (options Sized Linked ParsedExit)
open Gnosis.Verifier.Cli.OptionCode.Paths (base keys flags visible resume lengths Matches length_case parameterAt correct Valid valid
  Reachable inhabit)
open Symbolic (Domain Family World Every subsets checkAll)
open Gnosis.Prover.Reasoning

structure Plan where
  switches : List String
  channel : Channel
  failure : String
  theory : Symbolic.Theory

def parse (name : String) (n : Names) : Parser (Option Plan) := do
  if !(<- accept "paths") then return none
  expect "flags"
  let switches <- EntryCase.items identifier
  expect "block"
  expect name
  let fd := Int32.ofInt (<- EntryCase.number 32)
  let buf := Int64.ofInt (<- EntryCase.number 64)
  let some cap := (<- nextToken).toNat? | throw "expected capacity"
  if bounds : cap < 2^63 /\ 0 < cap then
    expect "error"
    let key <- identifier
    let t <- Symbolic.theory name [n.x,n.y,n.z] (key :: switches)
    return some (.mk switches (.mk fd buf cap bounds.1 bounds.2) key t)
  throw "capacity must be positive and fit i64"

def outline (plan : Option Plan) : Parser Ground.Outline :=
  EntryCase.proofSection (plan.map (fun d => d.theory.atoms.map Prod.fst) |>.getD []) "paths"

def conditions (plan : Plan) (active extra : List String) (err : Bool) :=
  active ++ extra ++ (if err then [plan.failure] else [])

def row (plan : Plan) (s : Spec) (f : Family) (argv : View) (r : Gnosis.Verifier.Cli.Result)
    (active extra : List String)
    (err : Bool) (xs : List UInt8) (cs : Calls) : EntryCase :=
  let tests := conditions plan active extra err
  .mk argv (Symbolic.calls {resultWorld s xs cs with params := parameterAt argv r} (f.trace tests)) (f.status.eval tests)

variable {p : Program} {s : Spec} {a : Strategy} {rows : Table} {plan : Plan}
  {cmd : Cli.Command} {provider : Cli.Library} {spec proof : String}

private theorem queries {cs : Calls} {xs : List UInt8} {err : Bool} {i : Input}
    (argv : View) (run : Reads i cs xs err) : Valid argv cs := by
  have eq := (run.preserve []).1
  intro e mem kind
  rw [<- eq] at mem
  have hit := (List.mem_filter.mp mem).2
  simp [Symbolic.Resource.memory, kind] at hit

def HoldsUsing (run : EntryCase -> Prop) (s : Spec) (plan : Plan) (spec : String) (provider : Cli.Library)
    (cmd : Cli.Command) (f : Family) :=
  Reachable spec cmd f /\
  forall i j k l (lib : Gnosis.Verifier.Cli.Verified i j k l), provider = lib.lib ->
  forall (argv : View) path (r : Gnosis.Verifier.Cli.Result), Sized argv ->
    Gnosis.Verifier.Cli.Grammar.Admits spec argv.words (path,r) ->
    forall domain, List.Mem domain f.domains -> Matches domain r ->
    forall (choose : String -> Bool) err xs cs, Reads plan.channel.input cs xs err ->
      xs.length < 2^63 ->
      let active := flags (options cmd) r
      let extra := domain.tags ++ f.choices.filter choose
      let actual := row plan s f argv r active extra err xs cs
      run actual /\ Valid argv actual.calls /\ OutputTrace.Guarantee actual.calls /\
      forall limit, plan.channel.capacity <= limit -> (err = true -> Canonical plan.channel.input cs) ->
        let input := Symbolic.Resource.data xs (f.trace (conditions plan active extra err))
        Symbolic.Resource.Accounted limit actual.calls input /\
        ServiceTrace.Complete argv limit actual.calls input

def Holds (p : Program) := HoldsUsing (EntryCase.Realized p)

def Obligation (p : Program) (s : Spec) (a : Strategy) (plan : Plan) (cmd : Cli.Command)
    (tail : Stmt) (f : Family) (domain : Domain) (length : Symbolic.Term) (active extra : List String) (err : Bool) :=
  let use := conditions plan active (domain.tags ++ extra) err
  (f.trace use).all (correct domain) = true /\
  plan.channel.handle = 1 /\
  Symbolic.Resource.Safe plan.channel.capacity .empty (f.trace use) /\
  visible (f.trace use) = true /\
  Symbolic.Returns p (base (options cmd) length active)
    (summary s a plan.channel err) tail (f.trace use) (f.status.eval use)

def Cases (p : Program) (s : Spec) (a : Strategy) (plan : Plan) (cmd : Cli.Command)
    (tail : Stmt) (f : Family) :=
  Every f.domains fun domain =>
  Every (lengths cmd.minimum domain.count) fun length =>
  Every (subsets (keys (options cmd))) fun active =>
    Every (subsets f.choices) fun extra =>
      Every [false,true] (Obligation p s a plan cmd tail f domain length active extra)

private def verifyCase (p : Program) (s : Spec) (a : Strategy) (plan : Plan)
    (cmd : Cli.Command) (tail : Stmt) (f : Family) (domain : Domain) (length : Symbolic.Term) (active extra : List String) (err : Bool) :
    Except String (PLift (Obligation p s a plan cmd tail f domain length active extra err)) := do
  let use := conditions plan active (domain.tags ++ extra) err
  let t := f.trace use
  if good : t.all (correct domain) = true /\ plan.channel.handle = 1 then
    if ok : visible t then
      let .up resources <- (Symbolic.Resource.check plan.channel.capacity .empty t).mapError
        (fun msg => s!"path {use}: {msg}")
      let .up h <- (Symbolic.check p (base (options cmd) length active)
        (summary s a plan.channel err) tail t (f.status.eval use) 512).mapError
          (fun msg => s!"path {use}: {msg}")
      return .up (.intro good.1 (.intro good.2 (.intro resources (.intro ok h))))
    throw "path exposes a private option index"
  throw "invalid operand query or first allocation handle"

theorem cases_sound (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    (safe : s.names.safe) (steps : validates s a rows)
    (reviewed : Gnosis.Verifier.Cli.Grammar.Reviewed spec (some cmd))
    (rules : LinkProof.Checked (Gnosis.Verifier.Cli.Grammar.claims spec) proof [LinkProof.parsing])
    (leaf : cmd.children = []) (e : Linked provider p p.entry cmd)
    {f : Family} (reachable : Reachable spec cmd f) (cases : Cases p s a plan cmd e.tail f) : Holds p s plan spec provider cmd f := by
  refine .intro reachable ?_
  intro i j k l lib same argv path r size ok domain listed matchesDomain choose err xs cs reads small
  subst provider
  have parsed : ParsedExit e argv path r := rules.parsingRule _
    (Gnosis.Verifier.Cli.Invocation cmd argv.words (path,r)) _
    (Gnosis.Verifier.Cli.Grammar.reviewed_iff reviewed lib ..).mp (e.parse lib leaf size) ok
  have hits : List.Mem (flags (options cmd) r) (subsets (keys (options cmd))) :=
    Symbolic.exhaustive _ _
  have status : List.Mem err [false,true] := by cases err <;> first | exact .head _ | exact .tail _ (.head _)
  have invocation := (Gnosis.Verifier.Cli.Grammar.reviewed_iff reviewed lib ..).mp ok
  have bound : r.operands.length < 2^31 := by
    let .intro _ (.intro _ (.intro _ (.intro eq _))) := invocation.accounting
    have h := size.1
    rw [Gnosis.Verifier.Cli.fits, eq, List.length_append] at h
    omega
  have lower : cmd.minimum <= r.operands.length := by
    rw [parsed.root] at invocation
    generalize argv.words = raw at invocation
    cases invocation with
    | leaf _ _ _ lo _ => exact lo
  let .intro length (.intro member matchesLength) :=
    length_case (argv := argv) lower bound matchesDomain.1
  let .intro probes (.intro first (.intro resources (.intro shown run))) :=
    cases domain listed length member _ hits _ (Symbolic.exhaustive _ choose) _ status
  refine .intro (resume typed covered parsed size length matchesLength run shown (resultWorld s xs cs)
    (summary_valid safe steps reads small)) ?_
  have args := valid invocation size matchesDomain (resultWorld s xs cs) (queries argv reads) probes
  let w := {resultWorld s xs cs with params := parameterAt argv r}
  have output := resources.output w (reads.preserve []).1
  refine .intro args (.intro output ?_)
  intro limit room codes
  have used := resources.accounted (w := w) plan.channel.positive plan.channel.small
    room (reads.segment first codes limit)
  exact .intro used (ServiceTrace.complete (resources.routed w (reads.preserve []).1) args output used)

/-- For each declared flag and operand case, and every bounded input,
there is an actual invocation and a compatible transfer history. -/
theorem realized {i j k l : String} (lib : Gnosis.Verifier.Cli.Verified i j k l)
    {f : Family} (proved : Holds p s plan spec lib.lib cmd f)
    {domain : Domain} (listed : List.Mem domain f.domains) {active : List String}
    (mask : List.Mem active (subsets (keys (options cmd))))
    (choose : String -> Bool) (err : Bool) (xs : List UInt8) (small : xs.length < 2^63) :
    exists (argv : View) (path : List String) (r : Gnosis.Verifier.Cli.Result) (cs : Calls),
      Sized argv /\ Gnosis.Verifier.Cli.Grammar.Admits spec argv.words (path,r) /\
      Matches domain r /\ flags (options cmd) r = active /\
      Reads plan.channel.input cs xs err /\
      let extra := domain.tags ++ f.choices.filter choose
      let actual := row plan s f argv r active extra err xs cs
      EntryCase.Realized p actual /\ Valid argv actual.calls /\ OutputTrace.Guarantee actual.calls /\
      let input := Symbolic.Resource.data xs (f.trace (conditions plan active extra err))
      Symbolic.Resource.Accounted plan.channel.capacity actual.calls input /\
      ServiceTrace.Complete argv plan.channel.capacity actual.calls input := by
  let .intro argv (.intro path (.intro r (.intro size (.intro admitted (.intro hit eq))))) :=
    proved.1.2 domain listed active mask
  let .intro cs (.intro reads codes) := Reads.coverCanonical plan.channel.input xs err
  have h := proved.2 _ _ _ _ lib rfl argv path r size admitted domain listed hit choose err xs cs reads small
  rw [eq] at h
  exact .intro argv (.intro path (.intro r (.intro cs (.intro size (.intro admitted (.intro hit
    (.intro eq (.intro reads (.intro h.1 (.intro h.2.1
      (.intro h.2.2.1 (h.2.2.2 _ (Nat.le_refl _) (fun _ => codes)))))))))))))

structure Context (p : Program) (s : Spec) (a : Strategy) (spec proof : String)
    (provider : Cli.Library) (cmd : Cli.Command) where
  typed : checkProgram p = .ok ()
  covered : Statement.covers p
  safe : s.names.safe
  steps : exists rows, validates s a rows
  reviewed : Gnosis.Verifier.Cli.Grammar.Reviewed spec (some cmd)
  rules : LinkProof.Checked (Gnosis.Verifier.Cli.Grammar.claims spec) proof [LinkProof.parsing]
  leaf : cmd.children = []
  entry : Linked provider p p.entry cmd

def oracle (ctx : Context p s a spec proof provider cmd) (plan : Plan) :
    Ground.Oracle (Holds p s plan spec provider cmd) := fun f => do
  let .up populated <- inhabit spec cmd ctx.reviewed f
  let .up all <- checkAll (fun domain => checkAll (fun length => checkAll (fun active => checkAll
    (fun extra => checkAll (verifyCase p s a plan cmd ctx.entry.tail f domain length active extra) [false,true])
    (subsets f.choices)) (subsets (keys (options cmd)))) (lengths cmd.minimum domain.count)) f.domains
  return .up (by
    let .intro _ steps := ctx.steps
    exact cases_sound ctx.typed ctx.covered ctx.safe steps ctx.reviewed ctx.rules ctx.leaf ctx.entry populated all)

inductive Checked (p : Program) (s : Spec) (spec : String) (o : Ground.Outline) :
    Option Cli.Library -> Option Cli.Command -> Option Plan -> Type where
  | empty {lib command} : Checked p s spec o lib command none
  | proved {lib command d} :
    d.switches = keys (options command) ->
    Ground.Certified d.theory (Holds p s d spec lib command) o ->
    Checked p s spec o (some lib) (some command) (some d)

theorem Checked.conclusions {o : Ground.Outline}
    (h : Checked p s spec o (some provider) (some cmd) (some plan)) :
    plan.switches = keys (options cmd) /\
    Ground.Supported (plan.theory.meaning (Holds p s plan spec provider cmd)) plan.theory.claims := by
  cases h with
  | proved same evidence => exact .intro same evidence.sound

def check (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    (safe : s.names.safe) (steps : validates s a rows)
    (lib : Library) (o : Ground.Outline) (plan : Option Plan)
    (service : Option Cli.Library) (command : Option Cli.Command)
    (reviewed : Gnosis.Verifier.Cli.Grammar.Reviewed spec command)
    (rules : LinkProof.Checked (Gnosis.Verifier.Cli.Grammar.claims spec) proof
      (LinkProof.required [LinkProof.parsing] command)) :
    Except String (Checked p s spec o service command plan) :=
  match plan with
  | none => .ok .empty
  | some d =>
    match service, command, reviewed, rules with
    | some provider, some cmd, review, rs => do
      if leaf : cmd.children = [] then
        if same : d.switches = keys (options cmd) then
          let e <- Gnosis.Verifier.Cli.OptionCode.link provider p p.entry cmd
          let ctx : Context p s a spec proof provider cmd :=
            .mk typed covered safe (.intro rows steps) review
              (by simpa [LinkProof.required, leaf] using rs) leaf e
          let cert <- Ground.check d.theory (oracle ctx d) o lib
          return .proved same cert
        throw "path flags differ from declared switches"
      throw "symbolic paths require a leaf command"
    | _, _, _, _ => .error "symbolic paths require a linked parser"

end Gnosis.Verifier.Stream.Scan.Paths
