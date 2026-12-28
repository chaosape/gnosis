import Logic.Reasoning.Adequacy.Quantified.File
import Logic.Certificate.BoundedInput

/-! The command reader is separate from both checkers. All tactics,
including saved sessions, must generate ordinary external evidence. -/
namespace Prover
open Logic.Reasoning
open Higher.Wire (Raw)
export Logic.Reasoning.Higher.Wire.Raw (num pair)
abbrev W := Raw
abbrev Result := Except String

def require (test : Bool) (message : String) : Result Unit :=
  if test then .ok () else .error message

def need {X : Type} (value : Option X) (message : String) : Result X :=
  match value with
  | some x => .ok x
  | none => .error message

inductive Arg where
  | atom (s : String)
  | group (xs : List Arg)
  deriving Inhabited, Repr

def Arg.word : Arg -> Result String
  | .atom s => pure s
  | _ => throw "expected a word"

def Arg.items : Arg -> Result (List Arg)
  | .group xs => pure xs
  | _ => throw "expected a bracketed list"

def decimal (s : String) : Result Nat := do
  require (s.length <= 9) "number is too large"
  need s.toNat? s!"expected a natural number, got {s}"

def Arg.nat (x : Arg) : Result Nat := do decimal (<- x.word)

def command (line : String) : Result (List Arg) := do
  let line := (line.splitOn "#").headD ""
  require (line.length <= 65536 && line.toList.all fun c => c.toNat < 128)
    "commands must be ASCII and at most 65536 characters"
  let spaced := ["(", ")", "[", "]"].foldl (fun s t => s.replace t (" " ++ t ++ " ")) line
  let mut stack : List (Prod String (List Arg)) := []
  let mut now : List Arg := []
  for s in (spaced.replace "\t" " ").splitOn " " do
    match s with
    | "" => pure ()
    | "(" | "[" =>
      require (stack.length < 160) "expression nesting limit exceeded"
      stack := (if s == "(" then ")" else "]", now) :: stack
      now := []
    | ")" | "]" =>
      let (wanted, prev) :: rest := stack | throw "unmatched closing delimiter"
      require (wanted == s) s!"expected {wanted}"
      stack := rest
      now := .group now.reverse :: prev
    | _ => now := .atom s :: now
  require stack.isEmpty "missing closing delimiter"
  return now.reverse

def fields (xs : List W) (last : W) : W := xs.foldr pair last
def vec (xs : List W) : W := fields xs (num 0)
def node (tag : Nat) (xs : List W) (last : W) := pair (num tag) (fields xs last)

def pos : Nat -> W
  | 0 => num 0
  | i+1 => pair (num 1) (pos i)

def subscript (s : String) : Result Nat :=
  decimal (s.drop 1).toString

def names := "pqrstuvwxyzabcdefghijklmno".toList

def atomId (s : String) : Result Nat := do
  if s.length == 1 then
    let i := names.idxOf (s.toList.headD ' ')
    require (i < names.length) s!"unknown atom {s}"
    return i
  if s.startsWith "p" then return <- subscript s
  throw "use a lowercase letter or p followed by a number"

def label (n : Nat) := (names[n]?.map String.singleton).getD s!"p{n}"

def bracket (xs : List String) := "[" ++ String.intercalate " " xs ++ "]"
def showWord (name : String) (xs : List String) :=
  if xs.isEmpty then name else "(" ++ String.intercalate " " (name :: xs) ++ ")"

def mode : String -> Result Nat
  | "free" => pure 0
  | "full" => pure 1
  | _ => throw "choose free or full mode"

def parameter {X : Type} (xs : List X) (i : Nat) : Result X :=
  need xs[i]? s!"position {i} outside a list of size {xs.length}"

def atPosition {X : Type} (xs : List X) (i : Arg) : Result X := do
  parameter xs (<- i.nat)

def indices (xs : List Arg) (size : Nat) : Result (List Nat) := do
  let ns <- xs.mapM Arg.nat
  require (ns.all (fun n => n < size) && ns.eraseDups.length == ns.length)
    "positions must be distinct and in range"
  return ns

def select {X : Type} (xs : List X) (ns : List Nat) : Result (List X) :=
  ns.mapM (parameter xs)

def rest (n : Nat) (ns : List Nat) := (List.range n).filter fun i => !ns.contains i

end Prover
