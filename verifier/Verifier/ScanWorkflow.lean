import Verifier.FoldProof
import Verifier.CliExitProof
import Verifier.EntryWitness
import Verifier.OptionEntry
import Verifier.ScanReads
import Verifier.StatementCoverage
import Language.Cli
import Compiler.Render

/-! A four-file interface for verified buffered scans. The binding selects
one loop in a typed ML function. Optional reviewed executions cover
the whole entry on specific scripts only. -/
namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language Gnosis.Language.Tokens

def scanModule := "Gnosis.Scan"

def isScan (text : String) : Bool :=
  match Tokens.splitHeader text with
  | .ok (h, _) => h.imports.contains scanModule
  | .error _ => false

structure Contract where
  ns : String
  key : String
  spec : Spec
  paths : Option Paths.Plan
  fold : Option Fold.Contract
  exits : Option Exits.Contract

private def byteLit : Parser UInt8 := do
  let some k := (<- nextToken).toNat? | throw "expected byte"
  if k > 255 then throw "byte exceeds 255"
  return UInt8.ofNat k

private def items {A : Type} (one : Parser A) : Parser (List A) := do
  expect "["
  if <- accept "]" then return []
  let mut xs := [<- one]
  while <- accept "," do xs := (<- one) :: xs
  expect "]"
  return xs.reverse

private def byteSet : Parser (List UInt8) := do
  let bs <- items byteLit
  if !decide bs.Nodup then throw "duplicate byte in class"
  return bs

private def boolean : Parser Bool := do
  if <- accept "true" then return true
  expect "false"
  return false

private partial def test (cls flag : String) (values : List UInt8) : Parser Test := do
  if <- accept "true" then return .all
  if <- accept "not" then return .neg (<- test cls flag values)
  if <- accept "(" then
    let a <- test cls flag values
    let op <- nextToken
    let b <- test cls flag values
    expect ")"
    match op with
    | "and" => return .both a b
    | "or" => return .either a b
    | _ => throw "expected a binary connective (and, or)"
  if <- accept "b" then
    if <- accept "=" then return .member [<- byteLit]
    expect "in"
    return .member (<- byteSet)
  if <- accept flag then
    expect "prior"
    return .previous
  expect cls
  expect "b"
  return .member values

private def counter (cls flag : String) (values : List UInt8) : Parser (Prod String Test) := do
  expect "ensures"
  let key <- identifier
  expectWords "= count b in input where"
  return (key, <- test cls flag values)

def parseSpec := parseAll (do
  let h <- header
  if h.ns.isEmpty || h.imports != [scanModule] then throw "expected namespace and import Gnosis.Scan"
  discard Gnosis.Verifier.Cli.Grammar.parse
  expect "spec"
  let key <- identifier
  expect "def"
  let cls <- identifier
  expectWords "(b : byte) : prop = b in"
  let values <- byteSet
  expect "def"
  let flag <- identifier
  if [cls, flag].any (["b","not","prior","true","false","and","or"].contains) || cls == flag then
    throw "ambiguous class or flag"
  expectWords "(prior : bytes) : prop = previous"
  expect cls
  expectWords "prior default"
  let start <- boolean
  expectWords "forall input : bytes requires length input < 9223372036854775808"
  let (x, a) <- counter cls flag values
  let (y, b) <- counter cls flag values
  let (z, c) <- counter cls flag values
  expect "end"
  let names := Names.mk x y z flag ""
  if names.slots.contains cls then throw "class conflicts with a register"
  let paths <- Paths.parse key names
  return Contract.mk h.ns key (.mk names start values a b c) paths (<- Fold.parse key names paths) (<- Exits.parse))

def parseBinding (c : Contract) := parseAll (do
  expect "namespace"
  if (<- qualified) != c.ns then throw "binding namespace differs"
  expect "bind"
  expect c.key
  expectWords "= gnosis_main : i32 -> i32 loop"
  identifier)

/-- The loop selector is an implementation name supplied by the binding.
It cannot alter the meaning of the counter predicates. -/
def resolve (text binding : String) : Except String Contract := do
  let c <- parseSpec text
  let key <- parseBinding c binding
  return {c with spec.names.active := key}

private def bump (n : Names) : Parser String := do
  let k <- identifier
  if ![n.x,n.y,n.z].contains k then throw s!"unknown counter '{k}'"
  return k

private def delta (n : Names) : Parser Counts := do
  expect "add"
  let xs <- items (bump n)
  if !decide xs.Nodup then throw "duplicate counter"
  expect "set"
  expect n.flag
  return .mk (xs.contains n.x).toNat (xs.contains n.y).toNat (xs.contains n.z).toNat (<- boolean)

private def row (n : Names) (bs : List UInt8) : Parser Row := do
  expectWords "=>"
  if <- accept "if" then
    expect n.flag
    expect "then"
    let on <- delta n
    expect "else"
    return .mk bs (<- delta n) on
  let both <- delta n
  return .mk bs both both

def parseCases (s : Spec) : Parser Table := do
  let n := s.names
  expectWords "show counts by induction input case empty =>"
  let base <- delta n
  if base != Counts.start s.initial then throw "base case does not establish initial state"
  expectWords "case step =>"
  let mut rows := []
  let mut used := []
  while <- accept "when" do
    let bs <- byteSet
    if bs.isEmpty || bs.any used.contains then throw "empty or overlapping byte cases"
    used := bs ++ used
    rows := (<- row n bs) :: rows
  if <- accept "otherwise" then
    let bs := ((List.range 256).map UInt8.ofNat).filter (fun b => !used.contains b)
    if bs.isEmpty then throw "unreachable default case"
    rows := (<- row n bs) :: rows
  expect "end"
  return rows

def parseEvidence (c : Contract) (text : String) (symbols : List String := []) := parseAll (do
  let h <- header
  if h.ns != c.ns || h.imports != [scanModule] then throw "proof namespace or imports differ"
  discard LinkProof.block
  discard (EntryCase.proofSection symbols)
  expect "proof"
  expect c.key
  let n := c.spec.names
  let assertion <- if <- accept "invariant" then
    ReasoningProof.formula [n.active, "readError"]
    else pure standard
  let rows <- parseCases c.spec
  expect "end"
  return (assertion, rows, <- Paths.outline c.paths, <- Fold.parseProof n c.fold, <- Exits.parseProof c.exits)) text

def parseProof (c : Contract) (text : String) (symbols : List String := []) :=
  (parseEvidence c text symbols).map (fun e => e.2.1)

private def decode (n : Names) : Stmt -> Option Action
  | .discard .unit => some .skip
  | .assign _ (.boolLit b) => some (.set b)
  | .assign x _ =>
    if x == n.x then some .incX else if x == n.y then some .incY
    else if x == n.z then some .incZ else none
  | .seq l r => do return .seq (<- decode n l) (<- decode n r)
  | .ite (.binary .i64Eq _ (.i64Lit v)) l r => do return .test v (<- decode n l) (<- decode n r)
  | .ite (.var _) l r => do return .branch (<- decode n l) (<- decode n r)
  | _ => none

private def condition (n : Names) : Expr -> Option Condition
  | .boolLit b => some (.constant b)
  | .unary .i64SgtZero (.var "remaining") => some .positive
  | .unary .i64SltZero (.var "remaining") => some .negative
  | .var x => if x == n.active then some .running else if x == "readError" then some .failed else none
  | _ => none

private def decisionCode (n : Names) : Stmt -> Option (Decision.Code Bool Condition)
  | .discard .unit => some .skip
  | .assign x v => do
    if x != n.active && x != "readError" then none
    else return .set (x == n.active) (<- condition n v)
  | .seq a b => do return .seq (<- decisionCode n a) (<- decisionCode n b)
  | .ite t a b => do return .branch (<- condition n t) (<- decisionCode n a) (<- decisionCode n b)
  | _ => none

private def splitDispatch (n : Names) : Stmt -> Option (Prod Dispatch Action)
  | .seq a b => do
    let (xs,step) <- splitDispatch n b
    return ((<- decisionCode n a) :: xs,step)
  | .whileDo _ (.bind _ _ (.seq code _)) _ => do return ([], <- decode n code)
  | _ => none

/-- Check the loop invariant for all possible signed read outcomes.
The outer check still requires exact reconstruction of every statement. -/
private def recover (n : Names) (code : Stmt) (q : Gnosis.Prover.Reasoning.Form) :
    Except String { a : Strategy // a.assertion = q } := do
  let .whileDo _ (.bind _ _ (.local _ _ _ (.local _ _ _ dispatch))) _ := code
    | throw "cannot decode the reader frame"
  let some (xs,a) := splitDispatch n dispatch | throw "cannot decode byte scan"
  if init : allowed q false = true then
    if pos : forall old, allowed q old = true -> preserves q xs old = true then
      if stop : forall old, allowed q old = true ->
          forall neg, outcome xs old false neg = (false,neg) then
        return .mk (.mk a xs q init pos stop) rfl
      throw "reader invariant failed at EOF or on a negative read"
    throw "reader invariant failed on a positive read"
  throw "reader invariant failed at entry"

abbrev Scope := List (Prod String Expr)

def sites (active : String) (scope : Scope) : Stmt -> List (Prod Scope Stmt)
  | .bind x e k | .local x _ e k => sites active ((x,e) :: scope) k
  | .invoke _ _ _ x _ k => sites active ((x,.unit) :: scope) k
  | .effect _ k => sites active scope k
  | .ite _ a b | .seq a b => sites active scope a ++ sites active scope b
  | .whileDo c a b =>
    let more := sites active scope a ++ sites active scope b
    if c == .var active then (scope.take 6, .whileDo c a b) :: more else more
  | _ => []

def seeds (s : Spec) : Scope :=
  [(s.names.flag, .boolLit s.initial), (s.names.z, .i64Lit 0), (s.names.y, .i64Lit 0),
   (s.names.x, .i64Lit 0), (s.names.active, .boolLit true), ("readError", .boolLit false)]

def selected (active : String) (p : Program) : List (Prod Scope Stmt) :=
  match lookupFunction p "gnosis_main" with
  | some (.mk _ [(_, .i32)] .i32 body) => sites active [] body
  | _ => []

def ParserLinked (provider : Option Cli.Library) (p : Program) (command : Option Cli.Command) :=
  forall lib, provider = some lib ->
    Gnosis.Verifier.Cli.OptionCode.Certified lib p "gnosis_main" command

private def checkParser (p : Program) (command : Option Cli.Command) :
    (provider : Option Cli.Library) -> Except String (PLift (ParserLinked provider p command))
  | none => .ok (.up (by intro _ bad; cases bad))
  | some lib => do
    let .up linked <- Gnosis.Verifier.Cli.OptionCode.check lib p "gnosis_main" command
    return .up (by intro _ eq; cases eq; exact linked)

structure Verified (impl spec binding proof : String) (provider : Option Cli.Library := none) where
  source : Program
  contract : Contract
  action : Strategy
  table : Table
  command : Option Cli.Command
  expanded : Cli.detailed provider impl = .ok (source, command)
  reviewed : Gnosis.Verifier.Cli.Grammar.Reviewed spec command
  declared : command.isSome = provider.isSome
  parsed : Cli.parseProgram provider impl = .ok source
  typed : checkProgram source = .ok ()
  coverage : Statement.covers source = true
  audited : resolve spec binding = .ok contract
  bound : parseBinding contract binding = .ok contract.spec.names.active
  named : source.moduleName = contract.ns /\ source.entry = "gnosis_main"
  outline : Gnosis.Prover.Reasoning.Ground.Outline
  inductionProof : Option Fold.Outline
  exitProof : Option Gnosis.Prover.Reasoning.Ground.Outline
  exits : Exits.Checked source spec provider command contract.exits exitProof
  evidence : parseEvidence contract proof (Gnosis.Verifier.Cli.Grammar.executionNames spec) =
    .ok (action.assertion, table, outline, inductionProof, exitProof)
  fold : Fold.Checked source contract.spec spec provider command contract.fold inductionProof
  paths : Paths.Checked source contract.spec spec outline provider command contract.paths
  safe : contract.spec.names.safe
  layout : List Nat
  allowed : Exchange.allowed layout (seeds contract.spec)
  exactLoop : selected contract.spec.names.active source =
    [(Exchange.reorder layout (seeds contract.spec), reader contract.spec.names action)]
  steps : validates contract.spec action table = true
  examples : EntryCase.Checked spec source proof
  proofs : LinkProof.Checked (Gnosis.Verifier.Cli.Grammar.claims spec) proof
    (LinkProof.required [LinkProof.parsing] command)
  linked : ParserLinked provider source command

private def checked {A : Type} (name : String) (x : Except String A) :
    Except String {y : A // x = .ok y} :=
  match x with
  | .error e => .error (name ++ ": " ++ e)
  | .ok y => .ok (.mk y rfl)

instance (n : Names) : Decidable n.safe := by unfold Names.safe; infer_instance

def verify (impl spec binding proof : String) (provider : Option Cli.Library := none)
    (lib : Gnosis.Prover.Reasoning.Library := [])
    (depth : Nat := Limits.depth) : Except String (Verified impl spec binding proof provider) := do
  let .mk c audit <- checked "interface" (resolve spec binding)
  have linkedGuard : parseBinding c binding = .ok c.spec.names.active := by
    unfold resolve at audit
    simp only [bind, Except.bind, pure, Except.pure] at audit
    split at audit
    . contradiction
    . split at audit
      . contradiction
      . rename_i base key eq
        cases audit
        exact eq
  let .mk (assertion, rows, outline, inductionProof, exitProof) evidence <- checked "proof" (parseEvidence c proof (Gnosis.Verifier.Cli.Grammar.executionNames spec))
  let .mk (p, command) expanded <- checked "impl" (Cli.detailed provider impl)
  let .up reviewed <- Gnosis.Verifier.Cli.Grammar.check spec command
  let .up declared <- Cli.checkMode provider.isSome command
  let proofs <- LinkProof.check (Gnosis.Verifier.Cli.Grammar.claims spec) proof
    (LinkProof.required [LinkProof.parsing] command) lib
  let .mk () typed <- checked "types" (checkProgram p)
  let .up coverage <- Statement.checkCoverage p
  if named : p.moduleName = c.ns /\ p.entry = "gnosis_main" then
    let n := c.spec.names
    if safe : n.safe then
      let [(scope, code)] := selected n.active p | throw s!"bind: expected one loop guarded by {n.active} in gnosis_main"
      let .mk a claim <- recover n code assertion
      let layout := Exchange.plan (seeds c.spec) scope
      if attached : Exchange.allowed layout (seeds c.spec) = true /\
          selected n.active p = [(Exchange.reorder layout (seeds c.spec), reader n a)] then
        if ok : validates c.spec a rows = true then
          let .up linked <- checkParser p command provider
          let examples <- EntryCase.check spec typed depth proof lib
          let paths <- Paths.check typed coverage safe ok lib outline c.paths provider command reviewed proofs
          let fold <- Fold.check typed coverage safe ok lib inductionProof c.fold provider command reviewed proofs
          let exits <- Exits.check typed coverage lib exitProof c.exits provider command reviewed
          return .mk p c a rows command expanded reviewed declared (Cli.projected expanded)
            typed coverage audit linkedGuard named outline inductionProof exitProof exits
            (by rw [claim]; exact evidence) fold paths safe layout attached.1 attached.2 ok examples proofs linked
        else throw "step case missing or differs from the counter predicates or implementation"
      else throw "reader, initial values or counter updates differ from proof"
    else throw "duplicate or reserved scan register"
  else throw "entry or namespace differs from binding"

variable {impl spec binding proof : String} {provider : Option Cli.Library}

/-- The inline command implements the specified reference grammar.
A paths section can use this result in a proof of the driver. -/
theorem Verified.arguments {i s b p : String} (lib : Gnosis.Verifier.Cli.Verified i s b p)
    (v : Verified impl spec binding proof (some lib.lib)) :
    exists cmd, v.command = some cmd /\
      forall args out, Gnosis.Verifier.Cli.Grammar.Admits spec args out <->
        Gnosis.Verifier.Cli.Invocation cmd args out := by
  have present := v.declared
  have reviewed := v.reviewed
  cases h : v.command with
  | none => rw [h] at present; contradiction
  | some cmd =>
    rw [h] at reviewed
    exact .intro cmd (.intro rfl (Gnosis.Verifier.Cli.Grammar.reviewed_iff reviewed lib))

/-- This covers the driver as well as the selected loop. Only the
reader has a separate specification of what it computes. -/
theorem Verified.correspondence (v : Verified impl spec binding proof provider) :
    Statement.Corresponds v.source :=
  Statement.coveredEntry v.coverage

/-- The actual selected scope is a permutation of the initialized
bindings. Each value stays paired with its name. -/
theorem Verified.selection (v : Verified impl spec binding proof provider) :
    exists scope, selected v.contract.spec.names.active v.source =
      [(scope, reader v.contract.spec.names v.action)] /\ scope.Perm (seeds v.contract.spec) :=
  .intro _ (.intro v.exactLoop (Exchange.reorder_perm ..))

theorem Verified.legal (v : Verified impl spec binding proof provider) (i : Input) :
    let s := v.contract.spec
    Exchange.allowed v.layout (i.env s.names (.start s.initial) true false).locals = true := by
  let initial : Expr -> Value := fun e => match e with
    | .boolLit b => .bool b
    | .i64Lit n => .i64 n
    | _ => .unit
  exact (Exchange.lift v.allowed initial i.outer.locals).1

/-- Transfer the reader derivation to the exact declaration order
found in the program, including the output frame on failure. -/
theorem Verified.run (v : Verified impl spec binding proof provider)
    {i : Input} {cs : Calls} {xs : List UInt8} {err : Bool}
    (path : Reads i cs xs err) (small : xs.length < 2^63) (rest : Calls) :
    let s := v.contract.spec
    Runs v.source (reader s.names v.action)
      (Exchange.arrange v.layout (i.env s.names (.start s.initial) true false)) (cs ++ rest)
      (.continued (Exchange.arrange v.layout (i.env s.names (s.result xs) false err))) rest := by
  exact Exchange.transport (env := i.env v.contract.spec.names (.start v.contract.spec.initial) true false)
    (js := v.layout) (v.legal i) (scan_correct v.safe v.steps path small).1

/-- The three signed output registers match the independent counts
of positions. This is a claim about the reader selected by the binding,
assuming a valid initial frame and the specified input service. -/
def Correct (p : Program) (s : Spec) :=
  exists code layout, Exchange.allowed layout (seeds s) = true /\
    selected s.names.active p = [(Exchange.reorder layout (seeds s), code)] /\
  forall (i : Input) (cs rest : Calls) (xs : List UInt8) (err : Bool),
    Reads i cs xs err -> xs.length < 2^63 ->
    let start := Exchange.arrange layout (i.env s.names (.start s.initial) true false)
    let out := s.result xs
    let stop := EvalResult.continued (Exchange.arrange layout (i.env s.names out false err))
    Runs p code start (cs ++ rest) stop rest /\
    Evaluates p code start (cs ++ rest) stop rest /\
    (Int64.ofNat out.x).toInt = count s.classOf s.first s.initial xs /\
    (Int64.ofNat out.y).toInt = count s.classOf s.second s.initial xs /\
    (Int64.ofNat out.z).toInt = count s.classOf s.third s.initial xs

theorem Verified.guarantee (v : Verified impl spec binding proof provider) :
    Cli.parseProgram provider impl = .ok v.source /\ checkProgram v.source = .ok () /\
    resolve spec binding = .ok v.contract /\
    parseBinding v.contract binding = .ok v.contract.spec.names.active /\
    parseProof v.contract proof (Gnosis.Verifier.Cli.Grammar.executionNames spec) = .ok v.table /\ Correct v.source v.contract.spec := by
  refine .intro v.parsed (.intro v.typed (.intro v.audited (.intro v.bound
    (.intro (by rw [parseProof, v.evidence]; rfl) (.intro _ (.intro v.layout (.intro v.allowed (.intro v.exactLoop ?_))))))))
  intro i cs rest xs err path small
  let s := v.contract.spec
  have run := v.run path small rest
  refine .intro run (.intro run.sound ?_)
  have eq := s.meaning xs (.start s.initial)
  simp only [Counts.start, Nat.zero_add] at eq
  have bounded := s.noOverflow xs small
  exact .intro (bounded.1.trans (congrArg Int.ofNat eq.1))
    (.intro (bounded.2.1.trans (congrArg Int.ofNat eq.2.1))
      (bounded.2.2.trans (congrArg Int.ofNat eq.2.2)))

structure Emitted (v : Verified impl spec binding proof provider) where
  ir : String
  emitted : Compiler.Machine.checked v.source = .ok ir

def Verified.emit (v : Verified impl spec binding proof provider) : Except String (Emitted v) := do
  let .mk ir h <- checked "compiler" (Compiler.Machine.checked v.source)
  return .mk ir h

theorem Emitted.guarantee {v : Verified impl spec binding proof provider} (e : Emitted v) :
    Compiler.compileProgram v.source = .ok e.ir /\
    Compiler.Machine.render (Compiler.Machine.lower v.source) = .ok e.ir /\
    Correct v.source v.contract.spec /\
    selected v.contract.spec.names.active v.source =
      [(Exchange.reorder v.layout (seeds v.contract.spec), reader v.contract.spec.names v.action)] /\
    forall i cs rest xs err, Reads i cs xs err -> xs.length < 2^63 ->
      Simulated v.source v.contract.spec v.action i cs rest xs err v.layout := by
  have both := Compiler.Machine.checked_ok e.emitted
  exact .intro both.1 (.intro both.2 (.intro v.guarantee.2.2.2.2.2
    (.intro v.exactLoop (fun _ _ rest _ _ path small => target v.safe v.steps path small v.typed rest v.layout (v.legal _)))))

/-- The exact program sent for emission satisfies the submitted R entry
claims. Each path atom quantifies over the linked library, parser result,
reply choices, input bytes and read partition. -/
theorem Emitted.pathClaims {lib : Cli.Library} {cmd : Cli.Command} {plan : Paths.Plan}
    {v : Verified impl spec binding proof (some lib)} (e : Emitted v)
    (command : v.command = some cmd) (declared : v.contract.paths = some plan) :
    Compiler.compileProgram v.source = .ok e.ir /\
    Compiler.Machine.render (Compiler.Machine.lower v.source) = .ok e.ir /\
    plan.switches = Gnosis.Verifier.Cli.OptionCode.Paths.keys
      (Gnosis.Verifier.Cli.OptionCode.options cmd) /\
    Gnosis.Prover.Reasoning.Ground.Supported
      (plan.theory.meaning (Paths.Holds v.source v.contract.spec plan spec lib cmd))
      plan.theory.claims := by
  have both := Compiler.Machine.checked_ok e.emitted
  have paths := v.paths
  rw [command, declared] at paths
  exact .intro both.1 (.intro both.2 paths.conclusions)

theorem Emitted.foldClaims {lib : Cli.Library} {cmd : Cli.Command} {plan : Fold.Contract}
    {v : Verified impl spec binding proof (some lib)} (e : Emitted v)
    (command : v.command = some cmd) (declared : v.contract.fold = some plan) :
    Compiler.compileProgram v.source = .ok e.ir /\
    Compiler.Machine.render (Compiler.Machine.lower v.source) = .ok e.ir /\
    plan.flags = Gnosis.Verifier.Cli.OptionCode.Paths.keys
      (Gnosis.Verifier.Cli.OptionCode.options cmd) /\
    Gnosis.Prover.Reasoning.Ground.Supported
      (plan.theory.meaning (Fold.Holds v.source v.contract.spec spec lib cmd))
      plan.theory.claims := by
  have both := Compiler.Machine.checked_ok e.emitted
  have checked := v.fold
  rw [command, declared] at checked
  generalize v.inductionProof = o at checked
  cases checked with
  | proved same cert => exact .intro both.1 (.intro both.2 (.intro same cert.sound))

theorem Emitted.exitClaims {lib : Cli.Library} {cmd : Cli.Command} {plan : Exits.Contract}
    {v : Verified impl spec binding proof (some lib)} (e : Emitted v)
    (command : v.command = some cmd) (declared : v.contract.exits = some plan) :
    Compiler.compileProgram v.source = .ok e.ir /\
    Compiler.Machine.render (Compiler.Machine.lower v.source) = .ok e.ir /\
    Gnosis.Prover.Reasoning.Ground.Supported
      (plan.meaning (Exits.Holds v.source spec lib cmd)) plan.claims := by
  have both := Compiler.Machine.checked_ok e.emitted
  have checked := v.exits
  rw [command, declared] at checked
  generalize v.exitProof = o at checked
  cases checked with
  | proved cert => exact .intro both.1 (.intro both.2 cert.sound)

end Gnosis.Verifier.Stream.Scan
