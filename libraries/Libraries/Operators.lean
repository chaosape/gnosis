import Libraries.Scalar
import Libraries.Evaluation

/-! Closed SL clauses for the pure rows of the expression evaluator.
Each numeric operand is checked at its declared width, including the
result of arithmetic. These clauses have no access to the call trace. -/
namespace Gnosis.Libraries.Operators
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (event pack3 tagTerm v0)

abbrev slots : Slots := [U] :: Scalar.slots
def opSlot : Slot slots [U] := .here
def includeScalar : Labels Scalar.slots slots := fun i => .there i

inductive Kind where
  | i32 | i64 | u32

def Kind.tag : Kind -> Nat
  | .i32 => 2 | .i64 => 3 | .u32 => 4

def Kind.width : Kind -> Nat
  | .i64 => 64 | _ => 32

def boolean (b : Bool) := taggedCode 1 (taggedCode (if b then 1 else 0) .leaf)

variable {G : Scope}
private def unary (op : Nat) (a v : Expr G) := event 1 (pack3 (tagTerm op) a v)
private def binary (op : Nat) (a b v : Expr G) :=
  event 2 (.fork (tagTerm op) (pack3 a b v))

private def unsigned (n : Nat) (a x : Expr G) : Body slots G :=
  .call (includeScalar Scalar.unsignedSlot) (pack3 (.lit (natCode n)) a x)

private def has : Kind -> Expr G -> Expr G -> Body slots G
  | .u32, a, x => unsigned 32 a x
  | .i32, a, x => .call (includeScalar Scalar.signedSlot) (pack3 (.lit (natCode 31)) a x)
  | .i64, a, x => .call (includeScalar Scalar.signedSlot) (pack3 (.lit (natCode 63)) a x)

private def sum (x y w : Expr G) : Body slots G :=
  .call (includeScalar Scalar.addSlot) (.fork x (pack3 y .leaf w))

private def le (x y : Expr G) : Body slots G :=
  .call (includeScalar Scalar.orderSlot) (.fork x y)

def arith (op : Nat) (k : Kind) (sub : Bool) : Body slots [U] :=
  ruleFor q with a x b y c z =>
    .both (has k a x) (.both (has k b y) (.both (has k c z)
      (.both (if sub then sum z y x else sum x y z)
        (.equal q (binary op (event k.tag a) (event k.tag b) (event k.tag c))))))

def neg : Body slots [U] :=
  ruleFor q with a x b y =>
    .both (has .i64 a x) (.both (has .i64 b y)
      (.both (sum x y (.lit (Word.bits 64 0))) (.equal q (unary 5 (event 3 a) (event 3 b)))))

def widen : Body slots [U] :=
  ruleFor q with a x =>
    .both (has .i32 a x) (.equal q (unary 4 (event 2 a) (event 3 a)))

def sign (op : Nat) (k : Kind) (lt eq gt : Bool) : Body slots [U] :=
  ruleFor q with a x m =>
    .both (has k a x)
      (.either (.both (.equal a (.fork (.fork .leaf .leaf) m))
        (.equal q (unary op (event k.tag a) (.lit (boolean lt)))))
      (.either (.both (.equal a (.fork .leaf .leaf))
        (.equal q (unary op (event k.tag a) (.lit (boolean eq)))))
        (.both (.equal a (.fork .leaf (.fork .leaf m)))
          (.equal q (unary op (event k.tag a) (.lit (boolean gt)))))))

def isNull : Body slots [U] :=
  .either (.equal v0 (unary 8 (event 5 .leaf) (.lit (boolean true))))
    (ruleFor q with a x => .both (.call (includeScalar Scalar.doubleSlot) (.fork a x))
      (.equal q (unary 8 (event 5 (.fork .leaf a)) (.lit (boolean false)))))

def invert : Body slots [U] :=
  .either (.equal v0 (unary 9 (.lit (boolean true)) (.lit (boolean false))))
    (.equal v0 (unary 9 (.lit (boolean false)) (.lit (boolean true))))

def compareWords (op : Nat) (k : Kind) (order : Bool) : Body slots [U] :=
  ruleFor q with a x b y u v =>
    .both (has k a x) (.both (has k b y)
      (.both (unsigned k.width u x) (.both (unsigned k.width v y)
        (.either (.both (if order then le u v else .equal u v)
          (.equal q (binary op (event k.tag a) (event k.tag b) (.lit (boolean true)))))
          (.both (if order then le (.fork .leaf v) u else
            .either (le (.fork .leaf v) u) (le (.fork .leaf u) v))
            (.equal q (binary op (event k.tag a) (event k.tag b) (.lit (boolean false)))))))))

def unaryBody : Body slots [U] :=
  .either (sign 0 .i32 true false false)
  (.either (sign 1 .i32 false true true)
  (.either (sign 2 .i32 false true false)
  (.either (sign 3 .i32 false false true)
  (.either widen (.either neg
  (.either (sign 6 .i64 true false false)
  (.either (sign 7 .i64 false false true) (.either isNull invert))))))))

def binaryBody : Body slots [U] :=
  .either (arith 0 .u32 true) (.either (compareWords 1 .u32 false)
  (.either (arith 2 .i32 false) (.either (arith 3 .i32 true)
  (.either (arith 4 .i64 false) (.either (arith 5 .i64 true)
  (.either (compareWords 6 .i64 true) (compareWords 7 .i64 false)))))))

def theory : Program slots where
  body := fun i => match i with
    | .here => .either unaryBody binaryBody
    | .there j => (Scalar.theory.body j).map includeScalar

def Accept (d : Data) := Holds theory opSlot d

theorem accept (d : Data) : Accept d <->
    Run theory (single d) unaryBody \/ Run theory (single d) binaryBody :=
  Run.choice

theorem imported (i : Slot Scalar.slots [U]) (d : Data) :
    Holds theory (includeScalar i) d <-> Holds Scalar.theory i d := by
  rw [<- adequate, <- adequate]
  apply transport (f := @includeScalar)
  intro K j
  rfl

def Has : Kind -> Data -> Data -> Prop
  | .i32 => Scalar.Signed 31
  | .i64 => Scalar.Signed 63
  | .u32 => Scalar.Unsigned 32

private theorem getHas (r : Inputs G) (k : Kind) (a x : Expr G) :
    Run theory r (has k a x) <-> Has k (a.get r) (x.get r) := by
  cases k <;> simp only [has, unsigned, Run.invoke, imported, Has, Scalar.Unsigned,
    Scalar.Signed, pack3, Services.pair, Services.fork, Expr.get, Expr.getLit]

local macro "peelOp" : tactic => `(tactic|
  simp only [Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke, imported, getHas,
    pack3, event, tagTerm, Services.quote, Services.pair, Services.fork,
    v0, Expr.get, Expr.getLit, single, Api.bind, exists_and_left])

theorem invert_iff (d : Data) :
    Run theory (single d) invert <->
    exists b, d = Evaluation.unary (tagCode 9) (boolean b) (boolean (!b)) := by
  unfold invert unary Evaluation.unary taggedCode
  peelOp
  simp [Bool.exists_bool, or_comm]

theorem arith_iff (d : Data) (op : Nat) (k : Kind) (sub : Bool) :
    Run theory (single d) (arith op k sub) <->
    exists a x, Has k a x /\ exists b y, Has k b y /\ exists c z, Has k c z /\
      (if sub then Scalar.Add z y x else Scalar.Add x y z) /\
      d = Evaluation.binary (tagCode op) (taggedCode k.tag a)
        (taggedCode k.tag b) (taggedCode k.tag c) := by
  cases sub <;> simp only [arith, Bool.false_eq_true, ite_false, ite_true, sum,
    binary, Evaluation.binary, taggedCode, Scalar.Add, Word.packet, Word.bit] <;> peelOp

theorem neg_iff (d : Data) :
    Run theory (single d) neg <->
    exists a x, Has .i64 a x /\ exists b y, Has .i64 b y /\
      Scalar.Add x y (Word.bits 64 0) /\
      d = Evaluation.unary (tagCode 5) (taggedCode 3 a) (taggedCode 3 b) := by
  unfold neg sum unary Evaluation.unary taggedCode Scalar.Add Word.packet Word.bit
  peelOp

theorem widen_iff (d : Data) :
    Run theory (single d) widen <->
    exists a x, Has .i32 a x /\
      d = Evaluation.unary (tagCode 4) (taggedCode 2 a) (taggedCode 3 a) := by
  unfold widen unary Evaluation.unary taggedCode
  peelOp

theorem null_iff (d : Data) :
    Run theory (single d) isNull <->
    exists i : Nat, d = Evaluation.unary (tagCode 8) (taggedCode 5 (natCode i))
      (boolean (i == 0)) := by
  unfold isNull unary Evaluation.unary taggedCode
  peelOp
  have natural := Scalar.natural
  unfold Scalar.Double at natural
  simp only [exists_and_right, natural]
  constructor
  . intro h
    rcases h with z | step
    . exact .intro 0 z
    let .intro a (.intro (.intro n val) eq) := step
    subst a
    exact .intro (n+1) (by simpa [natCode] using eq)
  . intro h
    let .intro i eq := h
    cases i with
    | zero => exact .inl eq
    | succ n => exact .inr (.intro _ (.intro (.intro n rfl) (by simpa [natCode] using eq)))

def SignCase (a : Data) (lt eq gt : Bool) (P : Bool -> Prop) :=
  exists m, (a = .fork (.fork .leaf .leaf) m /\ P lt) \/
    (a = .fork .leaf .leaf /\ P eq) \/ (a = .fork .leaf (.fork .leaf m) /\ P gt)

theorem sign_iff (d : Data) (op : Nat) (k : Kind) (lt eq gt : Bool) :
    Run theory (single d) (sign op k lt eq gt) <->
    exists a x, Has k a x /\ SignCase a lt eq gt (fun v =>
      d = Evaluation.unary (tagCode op) (taggedCode k.tag a) (boolean v)) := by
  unfold sign SignCase unary Evaluation.unary taggedCode
  peelOp

theorem signCase (i : Int) (lt eq gt : Bool) (P : Bool -> Prop) :
    SignCase (Scalar.signedCode i) lt eq gt P <->
    P (if i < 0 then lt else if i = 0 then eq else gt) := by
  letI : Nonempty Data := .intro .leaf
  cases i with
  | negSucc n => simp [SignCase, Scalar.signedCode]
  | ofNat n =>
    have ge : Not (Int.ofNat n < 0) := by change Not ((n : Int) < 0); omega
    simp only [SignCase, Scalar.signedCode, ge, ite_false, show (Int.ofNat n).natAbs = n from rfl]
    cases n with
    | zero => simp [natCode]
    | succ n =>
      have nz : Not (Int.ofNat (n+1) = 0) := by intro h; cases h
      simp only [nz, ite_false]
      simp [natCode]

def CompareCase (width : Nat) (order : Bool) (x y : Data) (P : Bool -> Prop) :=
  exists u v, Scalar.Unsigned width u x /\ Scalar.Unsigned width v y /\
    (((if order then Scalar.Le u v else u = v) /\ P true) \/
      ((if order then Scalar.Le (.fork .leaf v) u else
        Scalar.Le (.fork .leaf v) u \/ Scalar.Le (.fork .leaf u) v) /\ P false))

theorem compare_iff (d : Data) (op : Nat) (k : Kind) (order : Bool) :
    Run theory (single d) (compareWords op k order) <->
    exists a x, Has k a x /\ exists b y, Has k b y /\
      CompareCase k.width order x y (fun v =>
        d = Evaluation.binary (tagCode op) (taggedCode k.tag a) (taggedCode k.tag b)
          (boolean v)) := by
  cases order <;> simp only [compareWords, Bool.false_eq_true, ite_false, ite_true, le,
    unsigned, binary, Evaluation.binary, taggedCode, CompareCase, Scalar.Unsigned,
    Scalar.Le] <;> peelOp

theorem compareCase {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n)
    (order : Bool) (P : Bool -> Prop) :
    CompareCase n order (Word.bits n x) (Word.bits n y) P <->
      P (if order then decide (x <= y) else decide (x = y)) := by
  have inj : natCode x = natCode y <-> x = y := .intro Scalar.code_inj (congrArg _)
  simp only [CompareCase, Scalar.atWord hx, Scalar.atWord hy, exists_and_left, exists_eq_left,
    <- show natCode (x+1) = .fork .leaf (natCode x) from rfl,
    <- show natCode (y+1) = .fork .leaf (natCode y) from rfl, Scalar.le, inj]
  cases order
  . by_cases eq : x = y
    . simp [eq, show Not (y+1 <= y) by omega]
    . simp [eq, show y+1 <= x \/ x+1 <= y by omega]
  . by_cases lt : x <= y
    . simp [lt, show Not (y+1 <= x) by omega]
    . simp [lt, show y+1 <= x by omega]

end Gnosis.Libraries.Operators
