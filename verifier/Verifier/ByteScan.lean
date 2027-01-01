import Verifier.StreamControl

/-! Three counters and one bit of history over arbitrary byte streams.
A client supplies its byte class, counting predicates and step table.
The code side is a decision tree recovered from ordinary ML statements.
No predicate or character class is specific to an application. -/
namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language

structure Names where
  x : String
  y : String
  z : String
  flag : String
  active : String
  deriving DecidableEq

def Names.slots (n : Names) :=
  ["byte", "offset", "remaining", "block", n.flag, n.z, n.y, n.x]

structure Counts where
  x : Nat
  y : Nat
  z : Nat
  flag : Bool
  deriving DecidableEq, Repr

def Counts.start (flag : Bool) : Counts := .mk 0 0 0 flag

def Counts.plus (s d : Counts) : Counts := .mk (s.x + d.x) (s.y + d.y) (s.z + d.z) d.flag

inductive Test where
  | all
  | member (set : List UInt8)
  | previous
  | neg (p : Test)
  | both (p q : Test)
  | either (p q : Test)
  deriving DecidableEq

def Test.holds (prev : Bool) (b : UInt8) : Test -> Bool
  | .all => true
  | .member xs => xs.contains b
  | .previous => prev
  | .neg p => !(p.holds prev b)
  | .both p q => p.holds prev b && q.holds prev b
  | .either p q => p.holds prev b || q.holds prev b

structure Spec where
  names : Names
  initial : Bool
  classOf : List UInt8
  first : Test
  second : Test
  third : Test

def Spec.delta (s : Spec) (q : Bool) (b : UInt8) : Counts :=
  .mk (s.first.holds q b).toNat (s.second.holds q b).toNat (s.third.holds q b).toNat
    (s.classOf.contains b)

def Spec.scan (s : Spec) (xs : List UInt8) (c : Counts) : Counts :=
  xs.foldl (fun a b => a.plus (s.delta a.flag b)) c

def Spec.result (s : Spec) (xs : List UInt8) := s.scan xs (.start s.initial)

/-- Count matching positions using the previous byte class. The virtual
predecessor at the start of input is chosen by the specification. -/
def count (classes : List UInt8) (test : Test) (prev : Bool) : List UInt8 -> Nat
  | [] => 0
  | b :: bs => (test.holds prev b).toNat + count classes test (classes.contains b) bs

theorem Spec.meaning (s : Spec) (xs : List UInt8) (c : Counts) :
    (s.scan xs c).x = c.x + count s.classOf s.first c.flag xs /\
    (s.scan xs c).y = c.y + count s.classOf s.second c.flag xs /\
    (s.scan xs c).z = c.z + count s.classOf s.third c.flag xs := by
  induction xs generalizing c with
  | nil => simp [scan, count]
  | cons b bs ih =>
    change (s.scan bs (c.plus (s.delta c.flag b))).x = _ /\ _ /\ _
    simpa only [scan, List.foldl_cons, Counts.plus, delta, count, Nat.add_assoc] using
      ih (c.plus (s.delta c.flag b))

theorem count_le (classes : List UInt8) (test : Test) (prev : Bool) (xs : List UInt8) :
    count classes test prev xs <= xs.length := by
  induction xs generalizing prev with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [count, List.length_cons]
    have tail := ih (classes.contains b)
    cases test.holds prev b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

theorem Spec.append (s : Spec) (xs ys : List UInt8) :
    s.result (xs ++ ys) = s.scan ys (s.result xs) := by
  simp only [result, scan, List.foldl_append]

inductive Action where
  | skip
  | incX
  | incY
  | incZ
  | set (v : Bool)
  | seq (l r : Action)
  | test (v : Int64) (yes no : Action)
  | branch (yes no : Action)

def word (b : UInt8) := Int64.ofNat b.toNat

def Action.perform (b : UInt8) (s : Counts) : Action -> Counts
  | .skip => s
  | .incX => {s with x := s.x + 1}
  | .incY => {s with y := s.y + 1}
  | .incZ => {s with z := s.z + 1}
  | .set f => {s with flag := f}
  | .seq a k => k.perform b (a.perform b s)
  | .test v a k => if word b == v then a.perform b s else k.perform b s
  | .branch a k => if s.flag then a.perform b s else k.perform b s

private theorem shift (a : Action) (b : UInt8) (d c : Counts) :
    a.perform b (c.plus d) = c.plus (a.perform b d) := by
  induction a generalizing d with
  | seq _ _ l r => rw [Action.perform, Action.perform, l, r]
  | test v _ _ l r => rw [Action.perform, Action.perform]; split <;> simp only [l, r]
  | branch _ _ l r =>
    rw [Action.perform, Action.perform]
    change (if d.flag then _ else _) = _
    split <;> simp only [l, r]
  | _ => rfl

def increment (x : String) := Stmt.assign x (.binary .i64Add (.var x) (.i64Lit 1))

def Action.stmt (n : Names) : Action -> Stmt
  | .skip => .discard .unit
  | .incX => increment n.x
  | .incY => increment n.y
  | .incZ => increment n.z
  | .set v => .assign n.flag (.boolLit v)
  | .seq a k => .seq (a.stmt n) (k.stmt n)
  | .test v a k => .ite (.binary .i64Eq (.var "byte") (.i64Lit v)) (a.stmt n) (k.stmt n)
  | .branch a k => .ite (.var n.flag) (a.stmt n) (k.stmt n)

structure Row where
  bytes : List UInt8
  off : Counts
  on : Counts

abbrev Table := List Row

def select (rows : Table) (q : Bool) (b : UInt8) : Option Counts :=
  match rows.filter (fun r => r.bytes.contains b) with
  | [r] => some (if q then r.on else r.off)
  | _ => none

def checkStep (s : Spec) (a : Action) (rows : Table) (q : Bool) (b : UInt8) : Bool :=
  decide (select rows q b = some (s.delta q b)) &&
  decide (select rows q b = some (a.perform b (.start q)))

def accepts (s : Spec) (a : Action) (rows : Table) :=
  (List.range 256).all fun i =>
    checkStep s a rows true (UInt8.ofNat i) && checkStep s a rows false (UInt8.ofNat i)

theorem transition {s : Spec} {a : Action} {rows : Table} (ok : accepts s a rows = true)
    (c : Counts) (b : UInt8) : a.perform b c = c.plus (s.delta c.flag b) := by
  have both := List.all_eq_true.mp ok b.toNat (List.mem_range.mpr b.toNat_lt)
  simp only [UInt8.ofNat_toNat, Bool.and_eq_true, checkStep, decide_eq_true_eq] at both
  have agree (q : Bool) : a.perform b (.start q) = s.delta q b := by
    cases q
    . exact Option.some.inj (both.2.2.symm.trans both.2.1)
    . exact Option.some.inj (both.1.2.symm.trans both.1.1)
  rw [<- agree, <- shift]
  simp [Counts.plus, Counts.start]

structure Window where
  handle : Int64
  offset : Nat
  left : Nat
  outer : List (Prod String Value)

def Window.env (w : Window) (n : Names) (c : Counts) : EvalEnv :=
  .mk (("offset", .i64 (Int64.ofNat w.offset)) :: ("remaining", .i64 (Int64.ofNat w.left)) ::
    ("block", .i64 w.handle) :: (n.flag, .bool c.flag) :: (n.z, .i64 (Int64.ofNat c.z)) ::
    (n.y, .i64 (Int64.ofNat c.y)) :: (n.x, .i64 (Int64.ofNat c.x)) :: w.outer)

def Window.atByte (w : Window) (n : Names) (c : Counts) (b : UInt8) :=
  (w.env n c).bind "byte" (.i64 (word b))

variable {n : Names} {p : Program} {cs : Calls}

theorem Action.runs (a : Action) (distinct : n.slots.Nodup) (w : Window) (c : Counts) (b : UInt8) :
    Runs p (a.stmt n) (w.atByte n c b) cs (.continued (w.atByte n (a.perform b c) b)) cs := by
  induction a generalizing c with
  | skip => exact .discard .unit
  | seq _ _ l r => exact .seq (l c) (r _)
  | test v yes no l r =>
    have test : Calculates (.binary .i64Eq (.var "byte") (.i64Lit v)) (w.atByte n c b)
        cs (.bool (word b == v)) cs :=
      .binary (.var (v := .i64 (word b)) rfl) .i64 rfl
    rw [Action.stmt, Action.perform]
    apply Runs.branch test
    split
    . exact l _
    . exact r _
  | branch yes no l r =>
    have test : Calculates (.var n.flag) (w.atByte n c b) cs (.bool c.flag) cs := by
      apply Calculates.var
      simp [Names.slots] at distinct
      simp [EvalEnv.lookup?, Window.atByte, Window.env, EvalEnv.bind, distinct]
    rw [Action.stmt, Action.perform]
    apply Runs.branch test
    split
    . exact l _
    . exact r _
  | set v =>
    apply Runs.assign Calculates.bool
    simp [Names.slots] at distinct
    simp [Window.atByte, Window.env, EvalEnv.bind, EvalEnv.assign, EvalEnv.assign.go,
      Action.perform, distinct]
  | incX | incY | incZ =>
    rw [Action.stmt, increment, Action.perform]
    simp only [Window.atByte, Window.env, EvalEnv.bind, Int64.ofNat_add]
    simp [Names.slots] at distinct
    first
    | apply Runs.assign (Calculates.add64 (u := Int64.ofNat c.x) (.var ?_) .i64) <;>
        solve | simp [EvalEnv.lookup?, EvalEnv.assign, EvalEnv.assign.go, distinct]
    | apply Runs.assign (Calculates.add64 (u := Int64.ofNat c.y) (.var ?_) .i64) <;>
        solve | simp [EvalEnv.lookup?, EvalEnv.assign, EvalEnv.assign.go, distinct]
    | apply Runs.assign (Calculates.add64 (u := Int64.ofNat c.z) (.var ?_) .i64) <;>
        solve | simp [EvalEnv.lookup?, EvalEnv.assign, EvalEnv.assign.go, distinct]

def guard := Expr.unary .i64SgtZero (.var "remaining")
def fetch := Expr.stream .bufferByte [.var "block", .var "offset"]
def advance := Stmt.seq (increment "offset")
  (.assign "remaining" (.binary .i64Sub (.var "remaining") (.i64Lit 1)))
def body (n : Names) (a : Action) := Stmt.bind "byte" fetch (.seq (a.stmt n) advance)
def loop (n : Names) (a : Action) := Stmt.whileDo guard (body n a) (.discard .unit)

def loads (handle : Int64) (offset : Nat) : List UInt8 -> Calls
  | [] => []
  | b :: bs => .mk .bufferByte [.i64 handle, .i64 (Int64.ofNat offset)] (.i64 (word b)) ::
      loads handle (offset + 1) bs

variable {s : Spec} {a : Action} {rows : Table}

theorem iteration (distinct : s.names.slots.Nodup) (ok : accepts s a rows = true)
    (h : Int64) (i k : Nat) (outer : List (Prod String Value)) (c : Counts) (b : UInt8) :
    Runs p (body s.names a) ((Window.mk h i (k+1) outer).env s.names c)
      (.mk .bufferByte [.i64 h, .i64 (Int64.ofNat i)] (.i64 (word b)) :: cs)
      (.continued ((Window.mk h (i+1) k outer).env s.names (c.plus (s.delta c.flag b)))) cs := by
  let w := Window.mk h i (k+1) outer
  let out := a.perform b c
  have act := a.runs (p := p) (cs := cs) distinct w c b
  let mid := (Window.mk h (i+1) (k+1) outer).atByte s.names out b
  let last := (Window.mk h (i+1) k outer).atByte s.names out b
  have inc : Runs p (increment "offset") (w.atByte s.names out b) cs (.continued mid) cs := by
    apply Runs.assign (Calculates.add64 (u := Int64.ofNat i) (.var rfl) .i64)
    rw [show (1 : Int64) = Int64.ofNat 1 from rfl, <- Int64.ofNat_add]
    rfl
  have dec : Runs p (.assign "remaining" (.binary .i64Sub (.var "remaining") (.i64Lit 1)))
      mid cs (.continued last) cs := by
    apply Runs.assign (Calculates.sub64 (u := Int64.ofNat (k+1)) (.var rfl) .i64)
    rw [Int64.ofNat_add, show Int64.ofNat 1 = 1 from rfl, Int64.add_sub_cancel]
    rfl
  rw [<- transition ok]
  exact Runs.bind (r := .continued last) "byte" (.call (.cons (.var rfl) (.cons (.var rfl) .nil)) rfl)
    (.seq act (.seq inc dec))

theorem loop_runs (distinct : s.names.slots.Nodup) (ok : accepts s a rows = true)
    (h : Int64) (outer : List (Prod String Value)) (i : Nat) (xs : List UInt8) (c : Counts)
    (small : i + xs.length < 2^63) :
    Runs p (loop s.names a) ((Window.mk h i xs.length outer).env s.names c)
      (loads h i xs ++ cs)
      (.continued ((Window.mk h (i+xs.length) 0 outer).env s.names (s.scan xs c))) cs := by
  induction xs generalizing c i with
  | nil =>
    exact Iterates.done (.gt64 (y := 0) (.var rfl) rfl)
  | cons b bs ih =>
    rw [List.length_cons] at small
    have positive : decide (0 < Int64.ofNat (bs.length+1)) = true := by
      rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero,
        Int64.toInt_ofNat_of_lt (by omega)]
      omega
    rw [List.length_cons, show i+(bs.length+1) = i+1+bs.length by omega]
    exact Iterates.step (.gt64 (.var rfl) positive)
      (iteration distinct ok h i bs.length outer c b)
      (ih (i+1) (c.plus (s.delta c.flag b)) (by omega))

theorem Spec.noOverflow (s : Spec) (xs : List UInt8) (small : xs.length < 2^63) :
    let r := s.result xs
    (Int64.ofNat r.x).toInt = r.x /\ (Int64.ofNat r.y).toInt = r.y /\
    (Int64.ofNat r.z).toInt = r.z := by
  have eq := s.meaning xs (.start s.initial)
  simp only [Counts.start, Nat.zero_add] at eq
  simp only [result, eq.1, eq.2.1, eq.2.2, Counts.start]
  exact .intro (Int64.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt (count_le ..) small))
    (.intro (Int64.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt (count_le ..) small))
      (Int64.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt (count_le ..) small)))

/-- The incoming counters can summarize any prior bytes. In particular
the proof does not reset the class flag at a buffer boundary. -/
theorem chunk (distinct : s.names.slots.Nodup) (ok : accepts s a rows = true)
    (h : Int64) (outer : List (Prod String Value)) (before xs : List UInt8)
    (small : (before ++ xs).length < 2^63) :
    Runs p (loop s.names a) ((Window.mk h 0 xs.length outer).env s.names (s.result before))
      (loads h 0 xs ++ cs)
      (.continued ((Window.mk h xs.length 0 outer).env s.names (s.result (before ++ xs)))) cs := by
  rw [List.length_append] at small
  rw [Spec.append]
  simpa only [Nat.zero_add] using
    loop_runs (p := p) (cs := cs) distinct ok h outer 0 xs (s.result before) (by omega)

end Gnosis.Verifier.Stream.Scan
