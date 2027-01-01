import Libraries.Operators
import Verifier.ExpressionCode

/-! Exact agreement on arbitrary raw operator rows. The target relation
is used only in the proof. Neither operand nor output is presumed to
have a well-formed encoding when inverting an SL derivation. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Language.ProgramLogic
open Gnosis.Libraries Gnosis.Libraries.Object Gnosis.Libraries.Operators

private theorem bits32 (i : Int32) :
    Scalar.asUnsigned 31 i.toInt = i.toUInt32.toNat := by
  have h := BitVec.toInt_eq_toNat_bmod i.toBitVec
  change i.toInt = (i.toUInt32.toNat : Int).bmod (2^32) at h
  rw [Int.bmod_def] at h
  have := i.toUInt32.toNat_lt
  unfold Scalar.asUnsigned
  split <;> split at h <;> omega

theorem withInt32 (P : Data -> Data -> Prop) :
    (exists a x, Has .i32 a x /\ P a x) <->
    exists i : Int32, P (ApiCode.int32 i) (Libraries.Word.bits 32 i.toUInt32.toNat) := by
  have shape (i : Int32) : Scalar.Signed 31 (ApiCode.int32 i) (Libraries.Word.bits 32 i.toUInt32.toNat) :=
    (Scalar.signed ..).mpr (.intro i.toInt (.intro i.le_toInt
      (.intro i.toInt_lt (.intro rfl (by rw [bits32])))))
  constructor
  . intro h
    let .intro a (.intro x (.intro ok use)) := h
    let .intro i (.intro lo (.intro hi (.intro val word))) := (Scalar.signed 31 ..).mp ok
    have eq := Int32.toInt_ofInt_of_le lo hi
    refine .intro (Int32.ofInt i) ?_
    rw [val, word, <- eq, bits32] at use
    exact use
  . intro h
    let .intro i use := h
    exact .intro _ (.intro _ (.intro (shape i) use))

private theorem bits64 (i : Int64) :
    Scalar.asUnsigned 63 i.toInt = i.toUInt64.toNat := by
  have h := BitVec.toInt_eq_toNat_bmod i.toBitVec
  change i.toInt = (i.toUInt64.toNat : Int).bmod (2^64) at h
  rw [Int.bmod_def] at h
  have := i.toUInt64.toNat_lt
  unfold Scalar.asUnsigned
  split <;> split at h <;> omega

theorem withInt64 (P : Data -> Data -> Prop) :
    (exists a x, Has .i64 a x /\ P a x) <->
    exists i : Int64, P (ApiCode.int64 i) (Libraries.Word.bits 64 i.toUInt64.toNat) := by
  have shape (i : Int64) : Scalar.Signed 63 (ApiCode.int64 i) (Libraries.Word.bits 64 i.toUInt64.toNat) :=
    (Scalar.signed ..).mpr (.intro i.toInt (.intro i.le_toInt
      (.intro i.toInt_lt (.intro rfl (by rw [bits64])))))
  constructor
  . intro h
    let .intro a (.intro x (.intro ok use)) := h
    let .intro i (.intro lo (.intro hi (.intro val word))) := (Scalar.signed 63 ..).mp ok
    have eq := Int64.toInt_ofInt_of_le lo hi
    refine .intro (Int64.ofInt i) ?_
    rw [val, word, <- eq, bits64] at use
    exact use
  . intro h
    let .intro i use := h
    exact .intro _ (.intro _ (.intro (shape i) use))

private theorem withUnsigned (P : Data -> Data -> Prop) :
    (exists a x, Has .u32 a x /\ P a x) <->
    exists i : UInt32, P (ApiCode.uint32 i) (Libraries.Word.bits 32 i.toNat) := by
  constructor
  . intro h
    let .intro a (.intro x (.intro ok use)) := h
    let .intro i (.intro lt (.intro val word)) := (Scalar.unsigned 32 ..).mp ok
    refine .intro (UInt32.ofNat i) ?_
    rw [val, word] at use
    simpa only [ApiCode.uint32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt lt] using use
  . intro h
    let .intro i use := h
    exact .intro _ (.intro _ (.intro ((Scalar.unsigned 32 ..).mpr
      (.intro i.toNat (.intro i.toNat_lt (.intro rfl rfl)))) use))

private theorem add32 (x y z : Int32) :
    Scalar.Add (Libraries.Word.bits 32 x.toUInt32.toNat) (Libraries.Word.bits 32 y.toUInt32.toNat)
      (Libraries.Word.bits 32 z.toUInt32.toNat) <-> Word.Add32 x y z := by
  rw [Scalar.add, Word.Add32, Word.add_iff]

private theorem add64 (x y z : Int64) :
    Scalar.Add (Libraries.Word.bits 64 x.toUInt64.toNat) (Libraries.Word.bits 64 y.toUInt64.toNat)
      (Libraries.Word.bits 64 z.toUInt64.toNat) <-> Word.Add64 x y z := by
  rw [Scalar.add, Word.Add64, Word.add_iff]

private theorem subtract (x y z : UInt32) :
    Scalar.Add (Libraries.Word.bits 32 z.toNat) (Libraries.Word.bits 32 y.toNat)
      (Libraries.Word.bits 32 x.toNat) <-> z = x - y := by
  rw [Scalar.add, Nat.mod_eq_of_lt x.toNat_lt, <- UInt32.toNat_add, UInt32.toNat_inj]
  constructor
  . intro eq; rw [eq, UInt32.add_sub_cancel]
  . intro eq; rw [eq, UInt32.sub_add_cancel]

private theorem negate (x y : Int64) :
    Scalar.Add (Libraries.Word.bits 64 x.toUInt64.toNat) (Libraries.Word.bits 64 y.toUInt64.toNat)
      (Libraries.Word.bits 64 0) <-> y = -x := by
  change Scalar.Add _ _ (Libraries.Word.bits 64 (0 : Int64).toUInt64.toNat) <-> _
  rw [add64 x y 0, Word.add64_iff, Int64.add_comm, <- Word.add64_iff,
    Word.sub64_iff, Int64.zero_sub]

private theorem values (P : Value -> Prop) :
    (exists a, P a) <->
    P .unit \/ (exists b, P (.bool b)) \/ (exists i, P (.i32 i)) \/ (exists i, P (.i64 i)) \/
    (exists i, P (.u32 i)) \/ (exists p, P (.ptr p)) \/ (exists r, P (.draw r)) \/
    (exists xs, P (.bytes xs)) := by
  constructor
  . intro h
    let .intro a test := h
    cases a <;> repeat' first
      | exact .inl test
      | exact .inl (.intro _ test)
      | exact .intro _ test
      | apply Or.inr
  . intro h
    rcases h with h | h | h | h | h | h | h | h
    . exact .intro _ h
    all_goals
      let .intro _ test := h
      exact .intro _ test

private def unaryRow (op : UnOp) (a : Value) (d : Data) :=
  exists v, d = Evaluation.unary (Embedded.un op) (valueCode a) (valueCode v) /\
    Primitive.Unary op a v

private def binaryRow (op : BinOp) (a b : Value) (d : Data) :=
  exists v, d = Evaluation.binary (Embedded.bin op) (valueCode a) (valueCode b)
    (valueCode v) /\ Binary op a b v

private def Unary (op : UnOp) (d : Data) := exists a, unaryRow op a d
private def BinaryRow (op : BinOp) (d : Data) := exists a b, binaryRow op a b d

private theorem invert (d : Data) :
    Api.Run Operators.theory (Api.single d) Operators.invert <-> Unary .boolNot d := by
  rw [Operators.invert_iff, Unary, values]
  simp [unaryRow, Primitive.Unary]
  rfl

private theorem signed32 (i : Int32) : ApiCode.int32 i = Scalar.signedCode i.toInt := rfl
private theorem signed64 (i : Int64) : ApiCode.int64 i = Scalar.signedCode i.toInt := rfl

private theorem i32LtZero (d : Data) :
    Api.Run Operators.theory (Api.single d) (sign 0 .i32 true false false) <->
      Unary .i32LtZero d := by
  rw [sign_iff, withInt32, Unary, values]
  simp only [signed32, signCase]
  simp [unaryRow, Primitive.Unary, Primitive.test_iff]
  rfl

private theorem i32GeZero (d : Data) :
    Api.Run Operators.theory (Api.single d) (sign 1 .i32 false true true) <->
      Unary .i32GeZero d := by
  rw [sign_iff, withInt32, Unary, values]
  simp only [signed32, signCase]
  simp [unaryRow, Primitive.Unary, Primitive.test_iff]
  rfl

private theorem i32EqZero (d : Data) :
    Api.Run Operators.theory (Api.single d) (sign 2 .i32 false true false) <->
      Unary .i32EqZero d := by
  rw [sign_iff, withInt32, Unary, values]
  simp only [signed32, signCase]
  simp [unaryRow, Primitive.Unary, Primitive.test_iff]
  rfl

private theorem i32SgtZero (d : Data) :
    Api.Run Operators.theory (Api.single d) (sign 3 .i32 false false true) <->
      Unary .i32SgtZero d := by
  rw [sign_iff, withInt32, Unary, values]
  simp only [signed32, signCase]
  simp [unaryRow, Primitive.Unary, Primitive.test_iff]
  rfl

private theorem i64SltZero (d : Data) :
    Api.Run Operators.theory (Api.single d) (sign 6 .i64 true false false) <->
      Unary .i64SltZero d := by
  rw [sign_iff, withInt64, Unary, values]
  simp only [signed64, signCase]
  simp [unaryRow, Primitive.Unary, Primitive.test_iff]
  rfl

private theorem i64SgtZero (d : Data) :
    Api.Run Operators.theory (Api.single d) (sign 7 .i64 false false true) <->
      Unary .i64SgtZero d := by
  rw [sign_iff, withInt64, Unary, values]
  simp only [signed64, signCase]
  simp [unaryRow, Primitive.Unary, Primitive.test_iff]
  rfl

private theorem i32ToI64 (d : Data) :
    Api.Run Operators.theory (Api.single d) widen <-> Unary .i32ToI64 d := by
  rw [widen_iff, withInt32, Unary, values]
  simp [unaryRow, Primitive.Unary, valueCode, signed32, signed64]
  rfl

private theorem i64Neg (d : Data) :
    Api.Run Operators.theory (Api.single d) neg <-> Unary .i64Neg d := by
  simp only [neg_iff, withInt64, negate, Unary, values]
  simp [unaryRow, Primitive.Unary]
  rfl

private theorem ptrIsNull (d : Data) :
    Api.Run Operators.theory (Api.single d) isNull <-> Unary .ptrIsNull d := by
  rw [null_iff, Unary, values]
  simp [unaryRow, Primitive.Unary]
  constructor
  . intro h
    let .intro i eq := h
    exact .intro (.mk i) eq
  . intro h
    let .intro p eq := h
    exact .intro p.id eq

private theorem i32Add (d : Data) :
    Api.Run Operators.theory (Api.single d) (arith 2 .i32 false) <->
      BinaryRow .i32Add d := by
  simp only [arith_iff, withInt32, Bool.false_eq_true, ite_false, add32, BinaryRow, values]
  simp [binaryRow, Binary, Word.add32_iff]
  rfl

private theorem i32Sub (d : Data) :
    Api.Run Operators.theory (Api.single d) (arith 3 .i32 true) <->
      BinaryRow .i32Sub d := by
  simp only [arith_iff, withInt32, ite_true, add32, BinaryRow, values]
  simp [binaryRow, Binary, Word.sub32_iff]
  rfl

private theorem i64Add (d : Data) :
    Api.Run Operators.theory (Api.single d) (arith 4 .i64 false) <->
      BinaryRow .i64Add d := by
  simp only [arith_iff, withInt64, Bool.false_eq_true, ite_false, add64, BinaryRow, values]
  simp [binaryRow, Binary, Word.add64_iff]
  rfl

private theorem i64Sub (d : Data) :
    Api.Run Operators.theory (Api.single d) (arith 5 .i64 true) <->
      BinaryRow .i64Sub d := by
  simp only [arith_iff, withInt64, ite_true, add64, BinaryRow, values]
  simp [binaryRow, Binary, Word.sub64_iff]
  rfl

private theorem u32Sub (d : Data) :
    Api.Run Operators.theory (Api.single d) (arith 0 .u32 true) <->
      BinaryRow .u32Sub d := by
  simp only [arith_iff, withUnsigned, ite_true, subtract, BinaryRow, values]
  simp [binaryRow, Binary]
  rfl

private theorem u32Eq (d : Data) :
    Api.Run Operators.theory (Api.single d) (compareWords 1 .u32 false) <->
      BinaryRow .u32Eq d := by
  have eq (x y : UInt32) : decide (x.toNat = y.toNat) = (x == y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, UInt32.toNat_inj, beq_iff_eq]
  simp only [compare_iff, withUnsigned, Kind.width, BinaryRow, values]
  simp only [compareCase (UInt32.toNat_lt _) (UInt32.toNat_lt _), eq]
  simp [binaryRow, Binary]
  rfl

private theorem i64Eq (d : Data) :
    Api.Run Operators.theory (Api.single d) (compareWords 7 .i64 false) <->
      BinaryRow .i64Eq d := by
  have eq (x y : Int64) : decide (x.toUInt64.toNat = y.toUInt64.toNat) = (x == y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, UInt64.toNat_inj, beq_iff_eq]
    exact .intro (fun h => congrArg UInt64.toInt64 h) (congrArg _)
  simp only [compare_iff, withInt64, Kind.width, BinaryRow, values]
  simp only [compareCase (UInt64.toNat_lt _) (UInt64.toNat_lt _), eq]
  simp [binaryRow, Binary]
  rfl

private theorem i64Ule (d : Data) :
    Api.Run Operators.theory (Api.single d) (compareWords 6 .i64 true) <->
      BinaryRow .i64Ule d := by
  have le (x y : UInt64) : decide (x.toNat <= y.toNat) = decide (x <= y) :=
    decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm
  simp only [compare_iff, withInt64, Kind.width, BinaryRow, values]
  simp only [compareCase (UInt64.toNat_lt _) (UInt64.toNat_lt _), le]
  simp [binaryRow, Binary]
  rfl

private theorem unaryCases (P : UnOp -> Prop) :
    (exists op, P op) <->
      P .i32LtZero \/ P .i32GeZero \/ P .i32EqZero \/ P .i32SgtZero \/
      P .i32ToI64 \/ P .i64Neg \/ P .i64SltZero \/ P .i64SgtZero \/
      P .ptrIsNull \/ P .boolNot := by
  constructor
  . intro h
    let .intro op test := h
    cases op <;> simp [test]
  . intro h
    rcases h with h | h | h | h | h | h | h | h | h | h <;> exact .intro _ h

private theorem binaryCases (P : BinOp -> Prop) :
    (exists op, P op) <->
      P .u32Sub \/ P .u32Eq \/ P .i32Add \/ P .i32Sub \/
      P .i64Add \/ P .i64Sub \/ P .i64Ule \/ P .i64Eq := by
  constructor
  . intro h
    let .intro op test := h
    cases op <;> simp [test]
  . intro h
    rcases h with h | h | h | h | h | h | h | h <;> exact .intro _ h

/-- Invert the entire operator slot, including the type tags and result.
The existential variables here range over language values. -/
theorem accept_iff (d : Data) : Operators.Accept d <->
    (exists op a v, d = Evaluation.unary (Embedded.un op) (valueCode a) (valueCode v) /\
      Primitive.Unary op a v) \/
    (exists op a b v, d = Evaluation.binary (Embedded.bin op) (valueCode a) (valueCode b)
      (valueCode v) /\ Binary op a b v) := by
  change Operators.Accept d <-> (exists op, Unary op d) \/ exists op, BinaryRow op d
  rw [accept, unaryCases, binaryCases]
  simp only [unaryBody, binaryBody, Api.Run.choice,
    i32LtZero, i32GeZero, i32EqZero, i32SgtZero, i32ToI64, i64Neg,
    i64SltZero, i64SgtZero, ptrIsNull, invert,
    u32Sub, u32Eq, i32Add, i32Sub, i64Add, i64Sub, i64Ule, i64Eq]

theorem unary_iff (op : UnOp) (a : Value) (out : Data) :
    Operators.Accept (Evaluation.unary (Embedded.un op) (valueCode a) out) <->
    exists v, out = valueCode v /\ Primitive.Unary op a v := by
  rw [<- Embedded.validUnary (env := {}), accept_iff]
  simp [Embedded.Valid, Evaluation.lookup, Evaluation.unary, taggedCode, tagCode]

theorem binary_iff (op : BinOp) (a b : Value) (out : Data) :
    Operators.Accept (Evaluation.binary (Embedded.bin op) (valueCode a) (valueCode b) out) <->
    exists v, out = valueCode v /\ Binary op a b v := by
  rw [<- Embedded.validBinary (env := {}), accept_iff]
  simp [Embedded.Valid, Evaluation.lookup, Evaluation.binary, taggedCode, tagCode]

end Gnosis.Verifier.Stream.Statement
