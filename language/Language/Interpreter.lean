import Language.Core
import Language.Operational

/-! Deterministic executable interpreter for the first typed fragment.

The environment script supplies every externally chosen reply: opening, draws,
allocation failures, close status and writes.  The interpreter is a test model.
It is kept separate from the future specification-level operational theory and
does not establish a universal correctness theorem by itself. -/

namespace Gnosis.Language

/-- A call witnessed by the independent stream trace checker. The
ordinary interpreter starts with no external stream replies. -/
structure StreamCall where
  op : StreamOp
  args : List Value
  result : Value
  deriving Repr, DecidableEq

structure RuntimeState where
  history : ApiHistory := ApiHistory.empty
  remainingCalls : List StreamCall := []
  nextId : Nat := 1
  allocationRequests : Nat := 0
  drawCount : Nat := 0
  writeCount : Nat := 0

def Script.allocFails (script : Script) (request : Nat) : Bool :=
  script.allocationFailures.contains request

def listNth? {alpha : Type} : List alpha -> Nat -> Option alpha
  | [], _ => none
  | value :: _, 0 => some value
  | _ :: rest, index + 1 => listNth? rest index

def Script.drawReply? (script : Script) (index : Nat) : Option DrawReply :=
  listNth? script.drawReplies index

def Script.writeReply? (script : Script) (index : Nat) : Option WriteReply :=
  listNth? script.writeReplies index

structure EvalEnv where
  locals : List (Prod String Value) := []

namespace EvalEnv

def lookup? (env : EvalEnv) (name : String) : Option Value :=
  (env.locals.find? (fun entry => entry.1 == name)).map (fun entry => entry.2)

def bind (env : EvalEnv) (name : String) (value : Value) : EvalEnv :=
  { locals := (name, value) :: env.locals }

def assign (env : EvalEnv) (name : String) (value : Value) : Option EvalEnv :=
  let rec go : List (Prod String Value) -> Option (List (Prod String Value))
    | [] => none
    | entry :: rest =>
        if entry.1 == name then
          some ((name, value) :: rest)
        else
          match go rest with
          | none => none
          | some updated => some (entry :: updated)
  match go env.locals with
  | none => none
  | some locals => some { locals := locals }

end EvalEnv

abbrev Eval (alpha : Type) := ExceptT String (StateM RuntimeState) alpha

def failEval {alpha : Type} (message : String) : Eval alpha := throw message

def recordEvent (event : Event) : Eval Unit := do
  let state <- get
  match checkedStep state.history.final event with
  | none => failEval s!"event violates the logical API model: {repr event}"
  | some step =>
      set { state with
        history := state.history.record event step.1 step.2 }

def valueOfType (ty : Ty) (value : Value) : Bool :=
  match ty, value with
  | .unit, .unit => true
  | .bool, .bool _ => true
  | .i32, .i32 _ => true
  | .i64, .i64 _ => true
  | .u32, .u32 _ => true
  | .ptr, .ptr _ => true
  | .draw, .draw _ => true
  | .bytes, .bytes _ => true
  | _, _ => false

def requireValue (expected : Ty) (value : Value) : Eval Value := do
  if valueOfType expected value then
    pure value
  else
    failEval s!"runtime value does not have type {expected}"

def decimalBytes (value : Int64) : List UInt8 :=
  (toString value).toList.map (fun char => char.toNat.toUInt8) ++ [10]

private def dropBytes (count : Nat) (bytes : List UInt8) : List UInt8 :=
  bytes.drop count

def receive (op : StreamOp) (values : List Value) : Eval Value := do
  let state <- get
  match state.remainingCalls with
  | [] => failEval s!"missing stream evidence for {op.signature.name}"
  | call :: rest =>
    if call.op != op || call.args != values then
      failEval s!"unexpected {op.signature.name} call with {repr values}"
    let checked <- requireValue op.signature.result call.result
    set { state with remainingCalls := rest }
    pure checked


mutual

def evalExpr (script : Script) (program : Program) (env : EvalEnv) :
    Nat -> Expr -> Eval Value
  | 0, _ => failEval "expression fuel exhausted"
  | fuel + 1, expression =>
      match expression with
      | .var name =>
          match env.lookup? name with
          | some value => pure value
          | none => failEval s!"runtime read of unbound variable {name}"
      | .unit => pure .unit
      | .boolLit value => pure (.bool value)
      | .i32Lit value => pure (.i32 value)
      | .i64Lit value => pure (.i64 value)
      | .u32Lit value => pure (.u32 value)
      | .null => pure (.ptr Ptr.null)
      | .unary op arg => do
          let value <- evalExpr script program env fuel arg
          evalUnary op value
      | .binary op left right => do
          let leftValue <- evalExpr script program env fuel left
          let rightValue <- evalExpr script program env fuel right
          evalBinary op leftValue rightValue
      | .builtin op args => do
          let values <- evalExprList script program env fuel args
          evalBuiltin script op values
      | .stream op args => do
          let values <- evalExprList script program env fuel args
          receive op values

def evalExprList (script : Script) (program : Program) (env : EvalEnv) :
    Nat -> List Expr -> Eval (List Value)
  | _, [] => pure []
  | 0, _ :: _ => failEval "argument evaluation fuel exhausted"
  | fuel + 1, expression :: rest => do
      let head <- evalExpr script program env fuel expression
      let tail <- evalExprList script program env fuel rest
      pure (head :: tail)

def evalUnary (op : UnOp) (value : Value) : Eval Value :=
  match op, value with
  | .i32LtZero, .i32 value => pure (.bool (decide (value < 0)))
  | .i32GeZero, .i32 value => pure (.bool (decide (value >= 0)))
  | .i32EqZero, .i32 value => pure (.bool (value == 0))
  | .i32SgtZero, .i32 value => pure (.bool (decide (value > 0)))
  | .i32ToI64, .i32 value => pure (.i64 value.toInt64)
  | .i64Neg, .i64 value => pure (.i64 (-value))
  | .i64SltZero, .i64 value => pure (.bool (decide (value < 0)))
  | .i64SgtZero, .i64 value => pure (.bool (decide (value > 0)))
  | .ptrIsNull, .ptr value => pure (.bool value.isNull)
  | .boolNot, .bool value => pure (.bool (!value))
  | _, _ => failEval s!"invalid operand for {repr op}"

def evalBinary (op : BinOp) (left right : Value) : Eval Value :=
  match op, left, right with
  | .u32Sub, .u32 left, .u32 right => pure (.u32 (left - right))
  | .u32Eq, .u32 left, .u32 right => pure (.bool (left == right))
  | .i32Add, .i32 left, .i32 right => pure (.i32 (left + right))
  | .i32Sub, .i32 left, .i32 right => pure (.i32 (left - right))
  | .i64Add, .i64 left, .i64 right => pure (.i64 (left + right))
  | .i64Sub, .i64 left, .i64 right => pure (.i64 (left - right))
  | .i64Ule, .i64 left, .i64 right => pure (.bool (left.toUInt64 <= right.toUInt64))
  | .i64Eq, .i64 left, .i64 right => pure (.bool (left == right))
  | _, _, _ => failEval s!"invalid operands for {repr op}"

def evalBuiltin (script : Script) : Builtin -> List Value -> Eval Value
  | .rngOpen, [] => do
      let status := script.openResult
      let handle := if status >= 0 then some status else none
      recordEvent (.rngOpen status handle)
      pure (.i32 status)
  | .drawIsOk, [.draw result] =>
      pure (.bool (match result with | .ok _ => true | .error => false))
  | .drawValue, [.draw (.ok value)] => pure (.i32 value)
  | .drawValue, [.draw .error] => failEval "read of an unsuccessful draw"
  | .rngDraw, [.i32 handle] => do
      let state <- get
      match state.history.final.openRng with
      | none => failEval "draw requested without an open RNG"
      | some current =>
          if current != handle then
            failEval "draw handle does not match the open RNG"
          else
            let reply := match script.drawReply? state.drawCount with
              | some reply => reply
              | none => .failure
            let result := match reply with
              | .ok value => DrawResult.ok value
              | .failure => DrawResult.error
            recordEvent (.draw handle result)
            let updated <- get
            set { updated with drawCount := updated.drawCount + 1 }
            pure (.draw result)
  | .rngClose, [.i32 handle] => do
      let state <- get
      match state.history.final.openRng with
      | none => failEval "close requested without an open RNG"
      | some current =>
          if current != handle then
            failEval "close handle does not match the open RNG"
          else
            let status := script.closeResult
            recordEvent (.rngClose handle status)
            pure (.i32 status)
  | .allocNode, [] => do
      let state <- get
      let request := state.allocationRequests
      if script.allocFails request then
        set { state with allocationRequests := request + 1 }
        recordEvent (.alloc none)
        pure (.ptr Ptr.null)
      else
        let id := state.nextId
        let cell : Ptr := { id := id }
        recordEvent (.alloc (some cell))
        let updated <- get
        set { updated with
          nextId := id + 1
          allocationRequests := request + 1 }
        pure (.ptr cell)
  | .releaseNode, [.ptr cell] => do
      recordEvent (.release cell)
      pure .unit
  | .loadValue, [.ptr cell] => do
      let state <- get
      match state.history.final.heap.find? (fun entry => entry.1 == cell.id) with
      | none => failEval "read of an unowned cell"
      | some (_, node) =>
          match node.value? with
          | none => failEval "read of an uninitialized value field"
          | some value =>
              recordEvent (.loadValue cell value)
              pure (.i32 value)
  | .storeValue, [.ptr cell, .i32 value] => do
      let state <- get
      match state.history.final.heap.find? (fun entry => entry.1 == cell.id) with
      | none => failEval "store to an unowned cell"
      | some (_, node) =>
          match node with
          | .raw =>
              recordEvent (.storeValue cell value)
              pure .unit
          | _ => failEval "value field already initialized"
  | .loadNext, [.ptr cell] => do
      let state <- get
      match state.history.final.heap.find? (fun entry => entry.1 == cell.id) with
      | none => failEval "read of an unowned cell"
      | some (_, node) =>
          match node.next? with
          | none => failEval "read of an uninitialized next field"
          | some next =>
              recordEvent (.loadNext cell next)
              pure (.ptr next)
  | .storeNext, [.ptr cell, .ptr next] => do
      let state <- get
      match state.history.final.heap.find? (fun entry => entry.1 == cell.id) with
      | none => failEval "store to an unowned cell"
      | some (_, node) =>
          match node with
          | .value _ =>
              recordEvent (.storeNext cell next)
              pure .unit
          | _ => failEval "next field requires an initialized value field"
  | .decimal, [.i64 value] => pure (.bytes (decimalBytes value))
  | .bytesLength, [.bytes bytes] => pure (.i64 (Int64.ofNat bytes.length))
  | .bytesDrop, [.bytes bytes, .i64 count] =>
      if count < 0 then failEval "negative byte drop"
      else pure (.bytes (dropBytes count.toInt.toNat bytes))
  | .stdoutWrite, [.bytes bytes] => do
      let state <- get
      if bytes.isEmpty then failEval "stdout write requires nonempty bytes"
      else
        let reply := match script.writeReply? state.writeCount with
          | some reply => reply
          | none => .accept bytes.length
        let returned : Int64 := match reply with
          | .accept count => Int64.ofNat (min count bytes.length)
          | .zero => 0
          | .failure => -1
          | .overAccept count => Int64.ofNat (max (bytes.length + 1) count)
        recordEvent (.stdoutWrite bytes returned)
        let updated <- get
        set { updated with writeCount := updated.writeCount + 1 }
        pure (.i64 returned)
  | .memory _, _ => failEval "use the checked memory interpreter"
  | op, _ => failEval s!"arguments do not match builtin {repr op}"

end

inductive EvalResult where
  | continued (env : EvalEnv)
  | returned (value : Value)

/-- Leaving a local scope removes just its own entry. Writes to older
bindings survive and a return bypasses all enclosing continuations. -/
def EvalResult.leaveScope : EvalResult -> EvalResult
  | .continued env => .continued { locals := env.locals.tail }
  | .returned value => .returned value

def Target.frame (t : Target) (a b : Value) : EvalEnv :=
  match t.second with
  | none => .mk [(t.first, a)]
  | some y => .mk [(t.first, a), (y, b)]

def evalStmt (script : Script) (program : Program) (resultType : Ty)
    (env : EvalEnv) :
    Nat -> Stmt -> Eval EvalResult
  | 0, _ => failEval "statement fuel exhausted"
  | fuel + 1, statement =>
      match statement with
      | .discard value => do
          discard <| evalExpr script program env fuel value
          pure (.continued env)
      | .bind name value body => do
          let evaluated <- evalExpr script program env fuel value
          let result <- evalStmt script program resultType (env.bind name evaluated) fuel body
          pure result.leaveScope
      | .local name ty initial body => do
          let evaluated <- evalExpr script program env fuel initial
          let checked <- requireValue ty evaluated
          let result <- evalStmt script program resultType (env.bind name checked) fuel body
          pure result.leaveScope
      | .assign name value => do
          let evaluated <- evalExpr script program env fuel value
          match env.assign name evaluated with
          | none => failEval s!"assignment to undeclared variable {name}"
          | some updated => pure (.continued updated)
      | .effect value body => do
          let _ <- evalExpr script program env fuel value
          evalStmt script program resultType env fuel body
      | .return value => do
          let evaluated <- evalExpr script program env fuel value
          let checked <- requireValue resultType evaluated
          pure (.returned checked)
      | .ite condition thenBranch elseBranch => do
          let conditionValue <- evalExpr script program env fuel condition
          match conditionValue with
          | .bool true => evalStmt script program resultType env fuel thenBranch
          | .bool false => evalStmt script program resultType env fuel elseBranch
          | _ => failEval "condition is not Boolean"
      | .whileDo condition body after =>
          let rec loop (remaining : Nat) (current : EvalEnv) : Eval EvalResult :=
            match remaining with
            | 0 => failEval "loop fuel exhausted"
            | remaining + 1 => do
                let conditionValue <- evalExpr script program current fuel condition
                match conditionValue with
                | .bool true =>
                    let result <- evalStmt script program resultType current fuel body
                    match result with
                    | .continued updated => loop remaining updated
                    | .returned value => pure (.returned value)
                | .bool false => evalStmt script program resultType current fuel after
                | _ => failEval "loop condition is not Boolean"
          loop fuel env
      | .seq first second => do
          let result <- evalStmt script program resultType env fuel first
          match result with
          | .returned value => pure (.returned value)
          | .continued updated => evalStmt script program resultType updated fuel second
      | .invoke t a b x callee next => do
          let left <- evalExpr script program env fuel a
          let right <- evalExpr script program env fuel b
          let result <- evalStmt script program .i32 (t.frame left right) fuel callee
          match result with
          | .continued _ => failEval s!"function {t.name} fell through"
          | .returned v =>
              let r <- evalStmt script program resultType (env.bind x v) fuel next
              pure r.leaveScope
      | .unresolved => failEval "unresolved import"

def finishState (state : RuntimeState) (outcome : Outcome) : RunResult :=
  { outcome := outcome
    heap := state.history.final.heap
    openRng := state.history.final.openRng
    trace := state.history.events
    stdout := state.history.final.stdout }

def executeWithFuel (program : Program) (entryArgs : List Value)
    (script : Script) (fuel : Nat) (calls : List StreamCall := []) :
    Prod Outcome RuntimeState :=
  let action : Eval Value := do
      match lookupFunction program program.entry with
      | none => failEval s!"entry function {program.entry} is missing"
      | some fn =>
          if fn.params.length != entryArgs.length then
            failEval s!"wrong argument count for {fn.name}"
          else
            let initial : EvalEnv :=
              { locals := (fn.params.zip entryArgs).map (fun entry => (entry.1.1, entry.2)) }
            let result <- evalStmt script program fn.result initial fuel fn.body
            match result with
            | .returned value => pure value
            | .continued _ => failEval s!"function {fn.name} fell through"
  let (result, state) := action.run { remainingCalls := calls }
  match result with
  | .ok value => (.returned value, state)
  | .error message => (.failed message, state)

/-- An interpreter run together with the checked API history built while the
run executed.  The history remains present even when evaluation fails after
some API calls.  The two agreement fields are Lean proofs, not booleans that a
caller must trust. -/
structure CheckedRun where
  run : RunResult
  history : ApiHistory
  traceAgrees : run.trace = history.events
  stateAgrees : history.final.matchesRun run = true

theorem CheckedRun.apiTrace (checked : CheckedRun) :
    ApiTrace ApiState.initial checked.run.trace checked.history.final := by
  rw [checked.traceAgrees]
  exact checked.history.trace

def runWithFuelHistory (program : Program) (entryArgs : List Value)
    (script : Script) (fuel : Nat) : CheckedRun :=
  let (outcome, state) := executeWithFuel program entryArgs script fuel
  let result := finishState state outcome
  { run := result
    history := state.history
    traceAgrees := rfl
    stateAgrees := by
      change state.history.final.matchesRun (finishState state outcome) = true
      simp [ApiState.matchesRun, finishState] }

def runWithFuel (program : Program) (entryArgs : List Value) (script : Script)
    (fuel : Nat) : RunResult :=
  (runWithFuelHistory program entryArgs script fuel).run

theorem runWithFuel_apiTrace (program : Program) (entryArgs : List Value)
    (script : Script) (fuel : Nat) :
    ApiTrace ApiState.initial
      (runWithFuel program entryArgs script fuel).trace
      (runWithFuelHistory program entryArgs script fuel).history.final :=
  (runWithFuelHistory program entryArgs script fuel).apiTrace

theorem runWithFuel_stateAgrees (program : Program) (entryArgs : List Value)
    (script : Script) (fuel : Nat) :
    (runWithFuelHistory program entryArgs script fuel).history.final.matchesRun
      (runWithFuel program entryArgs script fuel) = true :=
  (runWithFuelHistory program entryArgs script fuel).stateAgrees

theorem runWithFuel_allocatorSound (program : Program) (entryArgs : List Value)
    (script : Script) (fuel : Nat) :
    (runWithFuelHistory program entryArgs script fuel).history.final.allocatorSound :=
  (runWithFuelHistory program entryArgs script fuel).history.trace.preservesAllocatorSound
    ApiState.initial_allocatorSound

/-- The low-level execution relation can be queried on arbitrary values.
Checked callers also have to supply the declared types, even for unused
parameters. Check length before zipping so extra inputs cannot disappear. -/
def entryMatches (program : Program) (args : List Value) : Bool :=
  match lookupFunction program program.entry with
  | none => false
  | some fn =>
      fn.params.length == args.length &&
        (fn.params.zip args).all (fun pair => valueOfType pair.1.2 pair.2)

def runChecked (program : Program) (entryArgs : List Value) (script : Script)
    (fuel : Nat) : Except String RunResult :=
  match checkProgram program with
  | .error message => .error message
  | .ok () =>
      if entryMatches program entryArgs then .ok (runWithFuel program entryArgs script fuel)
      else .error "entry arguments disagree with the declared signature"

def defaultFuel : Nat := 100000

end Gnosis.Language
