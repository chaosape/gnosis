import Verifier.StreamExpression

/-! Compositional introduction rules for ML expressions. No bound or
interpreter run is required as a premise. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language

variable {env : EvalEnv} {cs more rest : Calls}
  {e l r : Expr} {x : String} {a b v : Value}

def Supplies (es : List Expr) (env : EvalEnv) (cs : Calls) (vs : List Value) (rest : Calls) :=
  exists n, Arguments noService env n es {remainingCalls := cs} vs {remainingCalls := rest}

theorem Supplies.nil : Supplies [] env cs [] cs := .intro 0 (.intro rfl rfl)

theorem Supplies.cons {es vs} (head : Calculates e env cs v more)
    (tail : Supplies es env more vs rest) : Supplies (e :: es) env cs (v :: vs) rest := by
  let .intro n first := head
  let .intro m later := tail
  exact .intro (n+m+1) (.intro v (.intro _ (.intro ((weaken (svc := noService) env (Nat.le_add_right n m)).1 _ _ _ _ first)
    (.intro vs (.intro _ (.intro ((weaken (svc := noService) env (Nat.le_add_left m n)).2 _ _ _ _ later) (.intro rfl rfl)))))))

namespace Calculates

theorem var (h : env.lookup? x = some v) : Calculates (.var x) env cs v cs :=
  .intro 1 (.intro ((Local.read_iff ..).mpr h) rfl)

theorem unit : Calculates .unit env cs .unit cs := .intro 1 (.intro rfl rfl)
theorem bool {y} : Calculates (.boolLit y) env cs (.bool y) cs := .intro 1 (.intro rfl rfl)
theorem i32 {y} : Calculates (.i32Lit y) env cs (.i32 y) cs := .intro 1 (.intro rfl rfl)
theorem i64 {y} : Calculates (.i64Lit y) env cs (.i64 y) cs := .intro 1 (.intro rfl rfl)

theorem invoke {op : StreamOp} {args values}
    (supply : Supplies args env cs values (.mk op values v :: rest))
    (ty : valueOfType op.signature.result v = true) :
    Calculates (.stream op args) env cs v rest := by
  let .intro n h := supply
  exact .intro (n+1) (.intro values (.intro _ (.intro h
    (.intro ty (.intro rest (.intro ((Primitive.take_iff ..).mpr rfl) rfl))))))

theorem call {op : StreamOp} {args values}
    (supply : Supplies args env (.mk op values v :: rest) values (.mk op values v :: rest))
    (ty : valueOfType op.signature.result v = true) :
    Calculates (.stream op args) env (.mk op values v :: rest) v rest :=
  invoke supply ty

theorem unary {op} (operand : Calculates e env cs a rest) (ok : Primitive.Unary op a v) :
    Calculates (.unary op e) env cs v rest := by
  let .intro n h := operand
  exact .intro (n+1) (.intro _ (.intro _ (.intro h (.intro ok rfl))))

theorem binary {op} (left : Calculates l env cs a more) (right : Calculates r env more b rest)
    (ok : Binary op a b v) : Calculates (.binary op l r) env cs v rest := by
  let .intro n first := left
  let .intro m later := right
  exact .intro (n+m+1) (.intro a (.intro _ (.intro ((weaken (svc := noService) env (Nat.le_add_right n m)).1 _ _ _ _ first)
    (.intro b (.intro _ (.intro ((weaken (svc := noService) env (Nat.le_add_left m n)).1 _ _ _ _ later) (.intro ok rfl)))))))

theorem add32 {u w} (left : Calculates l env cs (.i32 u) more)
    (right : Calculates r env more (.i32 w) rest) :
    Calculates (.binary .i32Add l r) env cs (.i32 (u + w)) rest :=
  binary left right (.intro _ (.intro rfl ((Word.add32_iff ..).mpr rfl)))

theorem sub32 {u w} (left : Calculates l env cs (.i32 u) more)
    (right : Calculates r env more (.i32 w) rest) :
    Calculates (.binary .i32Sub l r) env cs (.i32 (u - w)) rest :=
  binary left right (.intro _ (.intro rfl ((Word.sub32_iff ..).mpr rfl)))

theorem lt32 {y : Int32} {flag : Bool} (arg : Calculates e env cs (.i32 y) rest)
    (test : decide (y < 0) = flag) :
    Calculates (.unary .i32LtZero e) env cs (.bool flag) rest := by
  apply unary arg
  rw [Primitive.Unary, Primitive.test_iff, <- test]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Int32.lt_iff_toInt_lt, Int32.toInt_zero]
  split <;> try split
  all_goals simp <;> omega

theorem gt32 {y : Int32} {flag : Bool} (arg : Calculates e env cs (.i32 y) rest)
    (test : decide (0 < y) = flag) :
    Calculates (.unary .i32SgtZero e) env cs (.bool flag) rest := by
  apply unary arg
  rw [Primitive.Unary, Primitive.test_iff, <- test]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Int32.lt_iff_toInt_lt, Int32.toInt_zero]
  split <;> try split
  all_goals simp <;> omega

theorem eq32 {y : Int32} {flag : Bool} (arg : Calculates e env cs (.i32 y) rest)
    (test : (y == 0) = flag) :
    Calculates (.unary .i32EqZero e) env cs (.bool flag) rest := by
  apply unary arg
  rw [Primitive.Unary, Primitive.test_iff, <- test]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, <- Int32.toInt_inj, Int32.toInt_zero]
  split <;> try split
  all_goals simp <;> omega

theorem add64 {u w} (left : Calculates l env cs (.i64 u) more)
    (right : Calculates r env more (.i64 w) rest) :
    Calculates (.binary .i64Add l r) env cs (.i64 (u + w)) rest :=
  binary left right (.intro _ (.intro rfl ((Word.add64_iff ..).mpr rfl)))

theorem sub64 {u w} (left : Calculates l env cs (.i64 u) more)
    (right : Calculates r env more (.i64 w) rest) :
    Calculates (.binary .i64Sub l r) env cs (.i64 (u - w)) rest :=
  binary left right (.intro _ (.intro rfl ((Word.sub64_iff ..).mpr rfl)))

theorem lt64 {y : Int64} {flag : Bool} (arg : Calculates e env cs (.i64 y) rest)
    (test : decide (y < 0) = flag) :
    Calculates (.unary .i64SltZero e) env cs (.bool flag) rest := by
  apply unary arg
  rw [Primitive.Unary, Primitive.test_iff, <- test]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split <;> try split
  all_goals simp <;> omega

theorem gt64 {y : Int64} {flag : Bool} (arg : Calculates e env cs (.i64 y) rest)
    (test : decide (0 < y) = flag) :
    Calculates (.unary .i64SgtZero e) env cs (.bool flag) rest := by
  apply unary arg
  rw [Primitive.Unary, Primitive.test_iff, <- test]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split <;> try split
  all_goals simp <;> omega

end Calculates
end Gnosis.Verifier.Stream
