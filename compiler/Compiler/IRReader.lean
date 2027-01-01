import Compiler.IR
import Compiler.LLVM

/-! A reader for the fixed emitted dialect, not the full LLVM grammar.
Parse declarations separately from calls. The fixed non-stream prelude
and the private formatting helper are required verbatim. -/
namespace Gnosis.Compiler.Machine.IR
open Gnosis.Language

structure Signature where
  name : String
  result : Ty
  inputs : List Ty
  deriving DecidableEq, Repr

def services : List Signature :=
  StreamOp.all.map fun op => .mk op.signature.symbol op.signature.result op.signature.args

namespace Reader

def tokens (s : String) : List String :=
  let spaced := ["(",")",",","{",":","="].foldl (fun t c => t.replace c (" " ++ c ++ " ")) s
  (spaced.splitOn " ").filter (!String.isEmpty .)

def width : String -> Option Ty
  | "i1" => some .bool
  | "i32" => some .i32
  | "i64" => some .i64
  | "ptr" => some .ptr
  | _ => none

def result (s : String) : Option Ty :=
  if s == "void" then some .unit else width s

def numbered (stem s : String) : Option Nat := do
  let n <- (s.drop stem.length).toString.toNat?
  guard (s == stem ++ toString n)
  return n

def pointer (s : String) : Option String := do
  guard (s == "%rng.scratch" || (numbered "%p" s).isSome || (numbered "%t" s).isSome)
  return s

def global (s : String) : Option String := do
  guard (s.startsWith "@")
  let raw := (s.drop 1).toString
  let quoted := raw.startsWith "\"" && raw.endsWith "\""
  let name := if quoted then ((raw.drop 1).dropEnd 1).toString else raw
  guard (!name.isEmpty && name.toList.all (fun c => c.isAlphanum || "_.$-'".toList.contains c))
  guard (quoted || (!name.contains '\'' && !name.toList.head?.any Char.isDigit))
  return name

def decimal (n : Nat) (s : String) : Option (BitVec n) := do
  let i <- s.toInt?
  guard (toString i == s && -(2 ^ (n-1) : Int) <= i && i < (2 ^ n : Int))
  return BitVec.ofInt n i

def atom (ty : Ty) (s : String) : Option Atom := do
  if let some i := numbered "%t" s then return .reg i
  match ty, s with
  | .bool, "true" => return .imm (.bit 1)
  | .bool, "false" => return .imm (.bit 0)
  | .ptr, "null" => return .imm (.ptr 0)
  | .i32, _ => return .imm (.w32 (<- decimal 32 s))
  | .i64, _ => return .imm (.w64 (<- decimal 64 s))
  | _, _ => none

def opcode : String -> String -> Option Op
  | "slt", "i32" => some .slt32
  | "sge", "i32" => some .sge32
  | "eq", "i32" => some .eq32
  | "sgt", "i32" => some .sgt32
  | "slt", "i64" => some .slt64
  | "sgt", "i64" => some .sgt64
  | "ule", "i64" => some .ule64
  | "eq", "i64" => some .eq64
  | "eq", "ptr" => some .eqPtr
  | "xor", "i1" => some .xor1
  | "add", "i32" => some .add32
  | "sub", "i32" => some .sub32
  | "add", "i64" => some .add64
  | "sub", "i64" => some .sub64
  | _, _ => none

def args : List String -> Option Args
  | [")"] => some []
  | [t,x,")"] => do
    let w <- width t
    return [(w, <- atom w x)]
  | t :: x :: "," :: u :: rest => do
    guard (u != ")")
    let w <- width t
    return (w, <- atom w x) :: (<- args (u :: rest))
  | _ => none

def callWith (api : List Signature) (dst : Option Nat) (t name : String) (xs : List String) : Option Line := do
  let sym <- global name
  let ret <- result t
  guard (dst.isNone == (ret == .unit))
  let actual <- args xs
  if let some sig := api.find? (fun sig => sig.name == sym) then
    guard (sig.inputs == actual.map Prod.fst && sig.result == ret)
    return .assign dst (.service sym ret actual)
  let some n := dst | none
  guard (ret == .i32)
  match actual with
  | [(.i32,a)] => return .call sym false a (.imm .void) n
  | [(.i64,a),(.i64,b)] => return .call sym true a b n
  | _ => none

def binary (dst : Nat) (op t a b : String) (cmp : Bool) : Option Line := do
  let code <- opcode op t
  guard (cmp == (!["add","sub","xor"].contains op))
  let ty <- width t
  return .assign (some dst) (.op code (<- atom ty a) (<- atom ty b))

def rhsWith (api : List Signature) (dst : Nat) : List String -> Option Line
  | ["load",t,",","ptr",p] => do return .assign (some dst) (.load (<- pointer p, <- width t))
  | ["sext","i32",a,"to","i64"] => do return .assign (some dst) (.op .sext (<- atom .i32 a) (.imm .void))
  | ["icmp",op,t,a,",",b] => binary dst op t a b true
  | "call" :: t :: name :: "(" :: xs => callWith api (some dst) t name xs
  | [op,t,a,",",b] => binary dst op t a b false
  | _ => none

def lineWith (api : List Signature) : List String -> Option Line
  | [name,":"] => do return .label (<- numbered "L" name)
  | ["br","label",l] => do return .jump (<- numbered "%L" l)
  | ["br","i1",a,",","label",yes,",","label",no] => do
    return .branch (<- atom .bool a) (<- numbered "%L" yes) (<- numbered "%L" no)
  | ["ret","void"] => some (.ret .unit (.imm .void))
  | ["ret",t,a] => do
    let ty <- width t
    return .ret ty (<- atom ty a)
  | ["store",t,v,",","ptr",p] => do
    let ty <- width t
    let slot := (<- pointer p,ty)
    if let some i := numbered "%arg." v then return .parameter slot i
    return .store slot (<- atom ty v)
  | "call" :: t :: name :: "(" :: xs => callWith api none t name xs
  | dest :: "=" :: rest => do rhsWith api (<- numbered "%t" dest) rest
  | _ => none

def types : List String -> Option (List Ty)
  | [t,")"] => do return [<- width t]
  | t :: "," :: more => do return (<- width t) :: (<- types more)
  | _ => none

def decl : List String -> Option Signature
  | "declare" :: t :: name :: "(" :: xs => do
    return .mk (<- global name) (<- result t) (<- types xs)
  | _ => none

def formals (n : Nat) : List String -> Option (List Ty)
  | [")","{"] => some []
  | [t,x,")","{"] => do
    guard (numbered "%arg." x == some n)
    return [<- width t]
  | t :: x :: "," :: y :: rest => do
    guard (numbered "%arg." x == some n && y != ")")
    return (<- width t) :: (<- formals (n+1) (y :: rest))
  | _ => none

def layoutWith (api : List Signature) (rows : List (List String)) : Option Layout := do
  let mut slots := []
  let mut code := []
  for row in rows do
    match row with
    | [p,"=","alloca",ty] =>
      guard code.isEmpty
      slots := ((<- pointer p),(<- width ty)) :: slots
    | _ => code := (<- lineWith api row) :: code
  return .mk slots.reverse code.reverse

def procedureWith (api : List Signature) (s : String) : Option Proc := do
  let hdr :: "entry:" :: rows := s.splitOn "\n" | none
  let "define" :: t :: raw :: "(" :: xs := tokens hdr | none
  let name <- global raw
  guard (!nativeReserved name)
  return .mk name (<- result t) (<- formals 0 xs) (<- layoutWith api (rows.map tokens))

def strip (s hdr : String) : Option String := do
  guard (s.startsWith hdr)
  return (s.drop hdr.length).toString

/-- Parse the declared interface before using it to classify calls.
The final newline and closing brace are part of the grammar. -/
def readWith (api : List Signature) (s : String) : Option Module := do
  let text <- strip s prelude
  let lines := text.splitOn "\n"
  let ds <- (lines.take api.length).mapM (fun l => decl (tokens l))
  guard (decide (ds = api))
  let rest <- strip (String.intercalate "\n" (lines.drop api.length)) formatDecimalHelper
  let defs := rest.splitOn "\n}\n"
  guard (defs.getLast? == some "")
  let fs <- defs.dropLast.mapM (procedureWith api)
  guard (!fs.isEmpty && decide (fs.map Proc.name).Nodup)
  return fs

def call := callWith services
def rhs := rhsWith services
def line := lineWith services
def layout := layoutWith services
def procedure := procedureWith services
def read := readWith services

end Reader
end Gnosis.Compiler.Machine.IR
