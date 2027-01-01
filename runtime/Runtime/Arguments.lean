/-! Small executable adapter language for the two POSIX argument services.
A missing result means that the model could not justify a C operation.
The printer and execution use the same programs. -/
namespace Gnosis.Runtime.Arguments

-- raw omits argv[0]. The pointer still addresses the slot immediately
-- before the first argument. count includes that slot, as in main.
structure State where
  raw : List (List UInt8)
  base : Nat
  count : Int
  used : Bool

def initial (ws : List (List UInt8)) : State := .mk ws 0 (ws.length + 1) false

structure Result where
  answer : Int
  after : State
  invalid : Bool

inductive Amount where
  | index
  | count
  | one
  | sub (left right : Amount)

def checked (i : Int) : Option Int :=
  if -(2^31) <= i /\ i < 2^31 then some i else none

def Amount.eval (s : State) (i : Int) : Amount -> Option Int
  | .index => some i
  | .count => some s.count
  | .one => some 1
  | .sub a b => do checked ((<- a.eval s i) - (<- b.eval s i))

def Amount.text : Amount -> String
  | .index => "index"
  | .count => "argument_count"
  | .one => "1"
  | .sub a b => "(" ++ a.text ++ " - " ++ b.text ++ ")"

inductive Test where
  | used
  | less (x y : Amount)
  | atLeast (x y : Amount)
  | negativeOffset
  | pastString

def word (s : State) (i : Int) : Option (List UInt8) :=
  if i < 1 then none else s.raw[s.base + (i.toNat - 1)]?

def Test.eval (s : State) (i k : Int) : Test -> Option Bool
  | .used => some s.used
  | .less x y => do return (<- x.eval s i) < (<- y.eval s i)
  | .atLeast x y => do return (<- y.eval s i) <= (<- x.eval s i)
  | .negativeOffset => some (decide (k < 0))
  | .pastString => do
    let xs <- word s i
    if k < 0 || xs.length >= 2^64 then none
    else some (decide (xs.length <= k.toNat))

def Test.text : Test -> String
  | .used => "input_view"
  | .less x y => x.text ++ " < " ++ y.text
  | .atLeast x y => x.text ++ " >= " ++ y.text
  | .negativeOffset => "offset < 0"
  | .pastString => "(uint64_t)offset >= argument_length(arguments[index])"

inductive Body where
  | reject (test : Test) (setErrno : Bool) (next : Body)
  | move (n : Amount) (next : Body)
  | count (n : Amount) (next : Body)
  | mark (next : Body)
  | ret (n : Amount)
  | byte

def Body.run (s : State) (i k : Int) : Body -> Option Result
  | .reject test flag next => do
    if <- test.eval s i k then some (.mk (-1) s flag) else next.run s i k
  | .move n next => do
    let delta <- n.eval s i
    if delta < 0 || s.base + delta.toNat > s.raw.length then none
    else next.run {s with base := s.base + delta.toNat} i k
  | .count n next => do
    let total <- n.eval s i
    next.run {s with count := total} i k
  | .mark next => next.run {s with used := true} i k
  | .ret n => do return .mk (<- n.eval s i) s false
  | .byte => do
    if k < 0 then none else
      let xs <- word s i
      let b <- xs[k.toNat]?
      return .mk b.toNat s false

def Body.text : Body -> String
  | .reject test flag next =>
    "    if (" ++ test.text ++ ") {" ++
    (if flag then " errno = EINVAL;" else "") ++ " return -1; }\n" ++ next.text
  | .move n next => "    arguments += " ++ n.text ++ ";\n" ++ next.text
  | .count n next => "    argument_count = " ++ n.text ++ ";\n" ++ next.text
  | .mark next => "    input_view = 1;\n" ++ next.text
  | .ret n => "    return " ++ n.text ++ ";\n"
  | .byte => "    return (unsigned char)arguments[index][offset];\n"

def skip : Amount := .sub .index .one

def select : Body :=
  .reject .used true <|
  .reject (.less .index .one) true <|
  .reject (.less .count .index) true <|
  .move skip <| .count (.sub .count skip) <| .mark <| .ret (.sub .count .one)

def read : Body :=
  .reject (.less .index .one) false <|
  .reject (.atLeast .index .count) false <|
  .reject .negativeOffset false <|
  .reject .pastString false .byte

def source :=
  "/* Generated from Runtime.Arguments. Included once by entry.c. */\n" ++
  "int32_t gnosis_select_inputs(int32_t index) {\n" ++ select.text ++ "}\n\n" ++
  "int64_t gnosis_arg_byte(int32_t index, int64_t offset) {\n" ++ read.text ++ "}\n"

end Gnosis.Runtime.Arguments
