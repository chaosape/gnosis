import Verifier.Decision
import Verifier.FrameExchange
import Verifier.ByteScan
import Verifier.MachineAgreement

/-! Compositional semantics for a buffered scan. The environment chooses
arbitrary nonempty short reads and ends with EOF or a negative result.
Only the latest read can supply indexed bytes. -/
namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language
open Gnosis.Prover.Reasoning (Form)

structure Input where
  outer : EvalEnv
  fd : Int32
  handle : Int64
  capacity : Nat
  small : capacity < 2^63
  positive : 0 < capacity
  descriptor : outer.lookup? "input" = some (.i32 fd)
  buffer : outer.lookup? "buffer" = some (.i64 handle)
  size : outer.lookup? "capacity" = some (.i64 (Int64.ofNat capacity))

def Input.base (i : Input) (n : Names) (active failed : Bool) : List (Prod String Value) :=
  (n.active, .bool active) :: ("readError", .bool failed) :: i.outer.locals

def Input.env (i : Input) (n : Names) (c : Counts) (active failed : Bool) : EvalEnv :=
  .mk ((n.flag, .bool c.flag) :: (n.z, .i64 (Int64.ofNat c.z)) ::
    (n.y, .i64 (Int64.ofNat c.y)) :: (n.x, .i64 (Int64.ofNat c.x)) :: i.base n active failed)

def Input.reply (i : Input) (v : Int64) : StreamCall :=
  .mk .read [.i32 i.fd, .i64 i.handle, .i64 (Int64.ofNat i.capacity)] (.i64 v)

/-- A finite sequence of reads. A failing read contributes no bytes. -/
inductive Reads (i : Input) : Calls -> List UInt8 -> Bool -> Prop where
  | eof : Reads i [i.reply 0] [] false
  | error {v : Int64} : v < 0 -> Reads i [i.reply v] [] true
  | more {bs : List UInt8} {cs xs err} : 0 < bs.length -> bs.length <= i.capacity ->
    Reads i cs xs err ->
    Reads i (i.reply (Int64.ofNat bs.length) :: (loads i.handle 0 bs ++ cs)) (bs ++ xs) err

def Names.safe (n : Names) :=
  (n.slots ++ [n.active,"readError","input","buffer","capacity"]).Nodup

def readExpr := Expr.stream .read [.var "input", .var "block", .var "capacity"]

inductive Condition where
  | constant (value : Bool)
  | positive
  | negative
  | running
  | failed

def Condition.expr (n : Names) : Condition -> Expr
  | .constant b => .boolLit b
  | .positive => guard
  | .negative => .unary .i64SltZero (.var "remaining")
  | .running => .var n.active
  | .failed => .var "readError"

abbrev Flags := Prod Bool Bool
abbrev Dispatch := List (Decision.Code Bool Condition)

def switches (n : Names) : Decision.Syntax Bool Condition where
  name := fun k => if k then n.active else "readError"
  expr := Condition.expr n

def decision (pos neg : Bool) : Decision.Machine Bool Condition Flags where
  test := fun s t => match t with
    | .constant b => b
    | .positive => pos
    | .negative => neg
    | .running => s.1
    | .failed => s.2
  put := fun s k b => if k then (b,s.2) else (s.1,b)

/-- The guard is true at entry to the body. The invariant constrains
the incoming error bit. The byte induction separately tracks counters
and the previous byte class. -/
def allowed (q : Form) (old : Bool) : Bool :=
  Decision.satisfies (fun | 0 => true | 1 => old | _ => false) q

def standard : Form := .both (.atom 0) (.arrow (.atom 1) .bottom)

def outcome (xs : Dispatch) (old pos neg : Bool) :=
  xs.foldl (Decision.run (decision pos neg)) (true,old)

def preserves (q : Form) (xs : Dispatch) (old : Bool) : Bool :=
  let after := outcome xs old true false
  after.1 && allowed q after.2

structure Strategy where
  code : Action
  control : Dispatch
  assertion : Form
  initial : allowed assertion false = true
  positive : forall old, allowed assertion old = true -> preserves assertion control old = true
  stop : forall old, allowed assertion old = true ->
    forall neg, outcome control old false neg = (false,neg)

def validates (s : Spec) (a : Strategy) (rows : Table) := accepts s a.code rows

def readerBody (n : Names) (a : Strategy) : Stmt :=
  .bind "block" (.var "buffer")
    (.local "remaining" .i64 readExpr
      (.local "offset" .i64 (.i64Lit 0)
        (Decision.attach (switches n) a.control (loop n a.code))))

def reader (n : Names) (a : Strategy) : Stmt :=
  .whileDo (.var n.active) (readerBody n a) (.discard .unit)

variable {n : Names} {p : Program} {s : Spec} {a : Strategy} {rows : Table}
  {cs rest : Calls} {i : Input}

theorem Names.distinct (h : n.safe) : n.slots.Nodup :=
  (List.nodup_append.mp h).1

private theorem activeTest (h : n.safe) (c : Counts) (active failed : Bool) :
    Calculates (.var n.active) (i.env n c active failed) cs (.bool active) cs := by
  apply Calculates.var
  simp [Names.safe, Names.slots] at h
  simp [Input.env, Input.base, EvalEnv.lookup?, h]

private theorem fetchBlock (h : n.safe) (c : Counts) (old : Bool) :
    Calculates (.var "buffer") (i.env n c true old) cs (.i64 i.handle) cs := by
  apply Calculates.var
  simp [Names.safe, Names.slots] at h
  simpa [Input.env, Input.base, EvalEnv.lookup?, h] using i.buffer

private theorem fetchChunk (h : n.safe) (c : Counts) (old : Bool) (v : Int64) :
    Calculates readExpr ((i.env n c true old).bind "block" (.i64 i.handle))
      (i.reply v :: cs) (.i64 v) cs := by
  apply Calculates.call (values := [.i32 i.fd, .i64 i.handle, .i64 (Int64.ofNat i.capacity)]) _ rfl
  refine .cons (.var ?_) (.cons (.var rfl) (.cons (.var ?_) .nil))
  all_goals simp [Names.safe, Names.slots] at h
  . simpa [Input.env, Input.base, EvalEnv.bind, EvalEnv.lookup?, h] using i.descriptor
  . simpa [Input.env, Input.base, EvalEnv.bind, EvalEnv.lookup?, h] using i.size

def Input.window (i : Input) (n : Names) (c : Counts) (active failed : Bool) (v : Int64) : EvalEnv :=
  (((i.env n c active failed).bind "block" (.i64 i.handle)).bind "remaining" (.i64 v)).bind
    "offset" (.i64 0)

private theorem windowView (h : n.safe) (i : Input) (c : Counts) (v : Int64) :
    Decision.Represents (switches n) (decision (decide (0 < v)) (decide (v < 0)))
      (fun flags => i.window n c flags.1 flags.2 v) := by
  constructor
  . intro flags t k
    cases t with
    | constant b => exact .bool
    | positive => exact .gt64 (.var rfl) rfl
    | negative => exact .lt64 (.var rfl) rfl
    | running | failed =>
      apply Calculates.var
      simp [Names.safe, Names.slots] at h
      simp [decision, Input.window, Input.env, Input.base, EvalEnv.bind, EvalEnv.lookup?, h]
  . intro flags k b
    simp [Names.safe, Names.slots] at h
    cases k <;>
      simp [decision, switches, Input.window, Input.env, Input.base, EvalEnv.bind, EvalEnv.assign, EvalEnv.assign.go, h]

theorem Strategy.dispatch (a : Strategy) {old : Bool} (ok : allowed a.assertion old = true)
    (v : Int64) :
    let after := outcome a.control old (decide (0 < v)) (decide (v < 0))
    if 0 < v then after.1 = true /\ allowed a.assertion after.2 = true
    else after = (false,decide (v < 0)) := by
  dsimp only
  split
  . rename_i lt
    have neg : Not (v < 0) := by
      rw [Int64.lt_iff_toInt_lt] at lt
      rw [Int64.lt_iff_toInt_lt]; omega
    rw [decide_eq_true lt, decide_eq_false neg]
    simpa only [preserves, Bool.and_eq_true] using a.positive old ok
  . rename_i lt
    rw [decide_eq_false lt]
    exact a.stop old ok _

private theorem readBody (h : n.safe) (c out : Counts) {v : Int64} {old active failed : Bool}
    (post : outcome a.control old (decide (0 < v)) (decide (v < 0)) = (active,failed))
    (last : EvalEnv)
    (pop : last.locals.tail.tail.tail = (i.env n out active failed).locals)
    (inner : Runs p (loop n a.code) (i.window n c active failed v) cs (.continued last) rest) :
    Runs p (readerBody n a) (i.env n c true old) (i.reply v :: cs)
      (.continued (i.env n out active failed)) rest := by
  have eq : (EvalResult.continued last).leaveScope.leaveScope.leaveScope =
      .continued (i.env n out active failed) := by
    simp only [EvalResult.leaveScope, pop]
  rw [<- eq]
  apply Runs.bind "block" (fetchBlock h c old)
  apply Runs.slot "remaining" (fetchChunk h c old v) rfl
  apply Runs.slot "offset" .i64 rfl
  apply Decision.before (windowView h i c v) (true,old) a.control (body := loop n a.code)
  unfold outcome at post
  rw [post]
  exact inner

private theorem finish (h : n.safe) (c : Counts) {old : Bool}
    (ok : allowed a.assertion old = true) (v : Int64) (last : v <= 0) :
    Runs p (reader n a) (i.env n c true old) (i.reply v :: rest)
      (.continued (i.env n c false (decide (v < 0)))) rest := by
  have stop : decide (0 < v) = false := by
    rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at last
    simp [Int64.lt_iff_toInt_lt]; omega
  let out := i.window n c false (decide (v < 0)) v
  have inner : Runs p (loop n a.code) out rest (.continued out) rest :=
    Iterates.done (.gt64 (.var rfl) stop)
  have post := a.dispatch ok v
  rw [ite_eq_right (of_decide_eq_false stop)] at post
  exact Iterates.step (activeTest h c true old)
    (readBody h c c post out rfl inner)
    (Iterates.done (activeTest h c false _))

/-- General prefix invariant. A new read extends the already counted
prefix. Each iteration consumes just the loads for that read. -/
theorem reads {xs : List UInt8} {err : Bool} (valid : s.names.safe)
    (ok : validates s a rows = true) (path : Reads i cs xs err) (before : List UInt8)
    (small : (before ++ xs).length < 2^63) {old : Bool} (inv : allowed a.assertion old = true) :
    Runs p (reader s.names a) (i.env s.names (s.result before) true old) (cs ++ rest)
      (.continued (i.env s.names (s.result (before ++ xs)) false err)) rest := by
  induction path generalizing before old with
  | eof =>
    rw [List.append_nil]
    exact finish valid _ inv 0 (by decide)
  | @error v bad =>
    rw [List.append_nil]
    have le : v <= 0 := by
      rw [Int64.lt_iff_toInt_lt] at bad
      rw [Int64.le_iff_toInt_le]; omega
    have endAt := finish (i := i) (p := p) (a := a) (rest := rest) valid (s.result before) inv v le
    rw [decide_eq_true bad] at endAt
    exact endAt
  | @more bs cs xs err pos fit _ ih =>
    have hi := i.small
    have positive : decide (0 < Int64.ofNat bs.length) = true := by
      rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero,
        Int64.toInt_ofNat_of_lt (by omega)]
      omega
    rw [<- List.append_assoc] at small
    have head : (before ++ bs).length < 2^63 := by
      rw [List.length_append] at small; omega
    let after := outcome a.control old (decide (0 < Int64.ofNat bs.length))
      (decide (Int64.ofNat bs.length < 0))
    have post := a.dispatch inv (Int64.ofNat bs.length)
    rw [ite_eq_left (of_decide_eq_true positive)] at post
    have result : after = (true,after.2) := Prod.ext post.1 rfl
    have process := chunk (a := a.code) (p := p) (cs := cs ++ rest) (Names.distinct valid) ok i.handle
      (i.base s.names true after.2) before bs head
    rw [List.cons_append, List.append_assoc, <- List.append_assoc before]
    exact Iterates.step (activeTest valid _ true old)
      (readBody valid (s.result before) (s.result (before ++ bs)) result _ rfl process)
      (ih _ small post.2)

theorem scan_correct {xs : List UInt8} {err : Bool} (valid : s.names.safe)
    (ok : validates s a rows = true) (path : Reads i cs xs err) (small : xs.length < 2^63) :
    Runs p (reader s.names a) (i.env s.names (.start s.initial) true false) (cs ++ rest)
      (.continued (i.env s.names (s.result xs) false err)) rest /\
    Evaluates p (reader s.names a) (i.env s.names (.start s.initial) true false) (cs ++ rest)
      (.continued (i.env s.names (s.result xs) false err)) rest := by
  have path' := reads (p := p) (rest := rest) valid ok path [] small a.initial
  exact .intro path' path'.sound

/-- Every byte string is possible, even with a one-byte buffer. -/
theorem Reads.cover (i : Input) (xs : List UInt8) (err : Bool) :
    exists cs, Reads i cs xs err := by
  induction xs with
  | nil =>
    cases err
    . exact .intro _ .eof
    . exact .intro _ (.error (v := -1) (by decide))
  | cons b bs ih =>
    let .intro cs path := ih
    exact .intro _ (.more (bs := [b]) (Nat.zero_lt_succ 0) i.positive path)

theorem supported (p : Program) (n : Names) (a : Strategy) :
    Fragment false (reader n a) /\ Linking.Resolved p (reader n a) := by
  have inner : Fragment false (a.code.stmt n) /\ Linking.Resolved p (a.code.stmt n) := by
    induction a.code <;> simp_all [Action.stmt, increment, Fragment, StreamOnly, Linking.Resolved]
  have tail : Fragment false (loop n a.code) /\ Linking.Resolved p (loop n a.code) := by
    simp [loop, body, advance, increment, guard, fetch, Fragment, StreamOnly, StreamArgs, Linking.Resolved, inner]
  have control := Decision.supported (v := switches n) p
    (by intro t; cases t <;> simp [switches, Condition.expr, guard, StreamOnly]) a.control tail
  simp [reader, readerBody, readExpr, Fragment, StreamOnly, StreamArgs, Linking.Resolved, control]

def Simulated (p : Program) (s : Spec) (a : Strategy) (i : Input) (cs rest : Calls)
    (xs : List UInt8) (err : Bool) (layout : List Nat := []) :=
    let start := Exchange.arrange layout (i.env s.names (.start s.initial) true false)
    let stop := EvalResult.continued (Exchange.arrange layout (i.env s.names (s.result xs) false err))
    Statement.Finishes .i32 (reader s.names a) start (cs ++ rest) stop rest /\
    Lowering.Preserved p (reader s.names a) start
      {remainingCalls := cs ++ rest} stop {remainingCalls := rest}

theorem target {xs : List UInt8} {err : Bool} (valid : s.names.safe)
    (ok : validates s a rows = true) (path : Reads i cs xs err) (small : xs.length < 2^63)
    (typed : checkProgram p = .ok ()) (rest : Calls) (layout : List Nat := [])
    (legal : Exchange.allowed layout (i.env s.names (.start s.initial) true false).locals := by rfl) :
    Simulated p s a i cs rest xs err layout := by
  have checked := Exchange.transport (js := layout) legal
    (scan_correct (p := p) (rest := rest) valid ok path small).1
  let .intro k enough := checked.sound
  have scope := supported p s.names a
  exact .intro ((Runs.statement scope.1 p ..).mp checked)
    (Lowering.preserve typed scope.1 scope.2 (.intro k enough))

end Gnosis.Verifier.Stream.Scan
