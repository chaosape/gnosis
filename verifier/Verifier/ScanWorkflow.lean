import Verifier.ScanReads
import Verifier.StatementCoverage
import Language.Cli
import Compiler.Render

/-! A four-file interface for verified buffered scans. The binding selects
one loop in a typed ML function. It deliberately makes no claim about
code preceding or following the loop. -/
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
  let names := Names.mk x y z flag
  if names.slots.contains cls then throw "class conflicts with a register"
  return Contract.mk h.ns key (.mk names start values a b c))

def parseBinding (c : Contract) := parseAll (do
  expect "namespace"
  if (<- qualified) != c.ns then throw "binding namespace differs"
  discard Cli.bindingCommand
  expect "bind"
  expect c.key
  expectWords "= gnosis_main : i32 -> i32 loop reading")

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

def parseProof (c : Contract) := parseAll (do
  let h <- header
  if h.ns != c.ns || h.imports != [scanModule] then throw "proof namespace or imports differ"
  expect "proof"
  expect c.key
  expectWords "show counts by induction input case empty =>"
  let n := c.spec.names
  let base <- delta n
  if base != Counts.start c.spec.initial then throw "base case does not establish initial state"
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
  expectWords "end end"
  return rows)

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

/-- Recover a candidate only. Acceptance below requires literal equality
of the complete reconstructed reader, including expressions and updates. -/
private def recover (n : Names) : Stmt -> Option Action
  | .whileDo _ (.bind _ _ (.local _ _ _ (.local _ _ _
      (.seq _ (.seq _ (.whileDo _ (.bind _ _ (.seq code _)) _)))))) _ => decode n code
  | _ => none

abbrev Scope := List (Prod String Expr)

def sites (scope : Scope) : Stmt -> List (Prod Scope Stmt)
  | .bind x e k | .local x _ e k => sites ((x,e) :: scope) k
  | .invoke _ _ _ x _ k => sites ((x,.unit) :: scope) k
  | .effect _ k => sites scope k
  | .ite _ a b | .seq a b => sites scope a ++ sites scope b
  | .whileDo c a b =>
    let more := sites scope a ++ sites scope b
    if c == .var "reading" then (scope.take 6, .whileDo c a b) :: more else more
  | _ => []

def seeds (s : Spec) : Scope :=
  [(s.names.flag, .boolLit s.initial), (s.names.z, .i64Lit 0), (s.names.y, .i64Lit 0),
   (s.names.x, .i64Lit 0), ("reading", .boolLit true), ("readError", .boolLit false)]

def selected (p : Program) : List (Prod Scope Stmt) :=
  match lookupFunction p "gnosis_main" with
  | some (.mk _ [(_, .i32)] .i32 body) => sites [] body
  | _ => []

structure Verified (impl spec binding proof : String) (provider : Option Cli.Library := none) where
  source : Program
  contract : Contract
  action : Action
  table : Table
  command : Option Cli.Command
  expanded : Cli.detailed provider impl = .ok (source, command)
  reviewed : Cli.declared binding = .ok command
  declared : command.isSome = provider.isSome
  parsed : Cli.parseProgram provider impl = .ok source
  typed : checkProgram source = .ok ()
  coverage : Statement.covers source = true
  audited : parseSpec spec = .ok contract
  bound : parseBinding contract binding = .ok ()
  named : source.moduleName = contract.ns /\ source.entry = "gnosis_main"
  evidence : parseProof contract proof = .ok table
  safe : contract.spec.names.safe
  exactLoop : selected source = [(seeds contract.spec, reader contract.spec.names action)]
  steps : accepts contract.spec action table = true

private def checked {A : Type} (name : String) (x : Except String A) :
    Except String {y : A // x = .ok y} :=
  match x with
  | .error e => .error (name ++ ": " ++ e)
  | .ok y => .ok (.mk y rfl)

instance (n : Names) : Decidable n.safe := by unfold Names.safe; infer_instance

def verify (impl spec binding proof : String) (provider : Option Cli.Library := none) : Except String (Verified impl spec binding proof provider) := do
  let .mk c audit <- checked "spec" (parseSpec spec)
  let .mk () bound <- checked "bind" (parseBinding c binding)
  let .mk rows evidence <- checked "proof" (parseProof c proof)
  let .mk (p, command) expanded <- checked "impl" (Cli.detailed provider impl)
  let .up reviewed <- Cli.checkCommand binding command
  let .up declared <- Cli.checkMode provider.isSome command
  let .mk () typed <- checked "types" (checkProgram p)
  let .up coverage <- Statement.checkCoverage p
  if named : p.moduleName = c.ns /\ p.entry = "gnosis_main" then
    let n := c.spec.names
    if safe : n.safe then
      let [(_, code)] := selected p | throw "expected one reading loop in gnosis_main"
      let some a := recover n code | throw "cannot decode byte scan"
      if attached : selected p = [(seeds c.spec, reader n a)] then
        if ok : accepts c.spec a rows = true then
          return .mk p c a rows command expanded reviewed declared (Cli.projected expanded)
            typed coverage audit bound named evidence safe attached ok
        else throw "step case missing or differs from the counter predicates or implementation"
      else throw "reader, initial values or counter updates differ from proof"
    else throw "duplicate or reserved scan register"
  else throw "entry or namespace differs from binding"

variable {impl spec binding proof : String} {provider : Option Cli.Library}

/-- This covers the driver as well as the selected loop. Only the
reader has a separate specification of what it computes. -/
theorem Verified.correspondence (v : Verified impl spec binding proof provider) :
    Statement.Corresponds v.source :=
  Statement.coveredEntry v.coverage

/-- The three signed output registers match the independent counts
of positions. This is a claim about the reader selected by the binding,
assuming a valid initial frame and the specified input service. -/
def Correct (p : Program) (s : Spec) :=
  exists code, selected p = [(seeds s, code)] /\
  forall (i : Input) (cs rest : Calls) (xs : List UInt8) (err : Bool),
    Reads i cs xs err -> xs.length < 2^63 ->
    let start := i.env s.names (.start s.initial) true false
    let out := s.result xs
    let stop := EvalResult.continued (i.env s.names out false err)
    Runs p code start (cs ++ rest) stop rest /\
    Evaluates p code start (cs ++ rest) stop rest /\
    (Int64.ofNat out.x).toInt = count s.classOf s.first s.initial xs /\
    (Int64.ofNat out.y).toInt = count s.classOf s.second s.initial xs /\
    (Int64.ofNat out.z).toInt = count s.classOf s.third s.initial xs

theorem Verified.guarantee (v : Verified impl spec binding proof provider) :
    Cli.parseProgram provider impl = .ok v.source /\ checkProgram v.source = .ok () /\
    parseSpec spec = .ok v.contract /\ parseBinding v.contract binding = .ok () /\
    parseProof v.contract proof = .ok v.table /\ Correct v.source v.contract.spec := by
  refine .intro v.parsed (.intro v.typed (.intro v.audited (.intro v.bound
    (.intro v.evidence (.intro _ (.intro v.exactLoop ?_))))))
  intro i cs rest xs err path small
  let s := v.contract.spec
  have both := scan_correct (p := v.source) (rest := rest) v.safe v.steps path small
  refine .intro both.1 (.intro both.2 ?_)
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
    selected v.source = [(seeds v.contract.spec, reader v.contract.spec.names v.action)] /\
    forall i cs rest xs err, Reads i cs xs err -> xs.length < 2^63 ->
      Simulated v.source v.contract.spec v.action i cs rest xs err := by
  have both := Compiler.Machine.checked_ok e.emitted
  exact .intro both.1 (.intro both.2 (.intro v.guarantee.2.2.2.2.2
    (.intro v.exactLoop (fun _ _ rest _ _ path small => target v.safe v.steps path small v.typed rest))))

end Gnosis.Verifier.Stream.Scan
