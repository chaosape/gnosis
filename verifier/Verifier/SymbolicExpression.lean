import Verifier.Symbolic

namespace Gnosis.Verifier.Stream.Symbolic
open Gnosis.Language

abbrev Assumes (base : Cells) (w : World) := Satisfies w w.base base

structure Calculation (base g : Cells) (t : Trace) (e : Expr) where
  term : Term
  rest : Trace
  sound : forall w, Assumes base w ->
    Calculates e (frame w g) (calls w t) (term.val w) (calls w rest)

structure Arguments (base g : Cells) (t : Trace) (es : List Expr) where
  terms : List Term
  rest : Trace
  sound : forall w, Assumes base w ->
    Supplies es (frame w g) (calls w t) (terms.map (Term.val w)) (calls w rest)

variable {base g : Cells} {t : Trace} {e a b : Expr}

private def unary (u : Calculation base g t e) (op : UnOp) :
    Except String (Calculation base g t (.unary op e)) :=
  match u, op with
  | .mk (.charge n bad a) r h, .i32LtZero =>
    if ok : a.indices = List.range n /\ 0 < n /\ n < 2^31 then
      .ok (.mk (.lit (.bool bad)) r fun w pre =>
        .lt32 (h w pre) (Charge.test bad w.replies a ok))
    else .error "incomplete status test or possible signed overflow"
  | .mk (.param key lo off) r h, .i32EqZero =>
    if pos : 0 <= off /\ off < lo then
      .ok (.mk (.lit (.bool false)) r (by
        intro w ok
        exact Calculates.eq32 (h w ok) (beq_eq_false_iff_ne.mpr
          (Ne.symm (Int32.ne_of_lt (positive _ _ _ pos.1 pos.2))))))
    else .error "cannot exclude zero"
  | .mk (.param key lo off) r h, .i32SgtZero =>
    if pos : 0 <= off /\ off < lo then
      .ok (.mk (.lit (.bool true)) r fun w ok =>
        .gt32 (h w ok) (decide_eq_true (positive _ _ _ pos.1 pos.2)))
    else .error "cannot establish positivity"
  | .mk (.lit (.i32 i)) r h, .i32EqZero =>
    .ok (.mk (.lit (.bool (i == 0))) r fun w ok => .eq32 (h w ok) rfl)
  | .mk (.lit (.i32 i)) r h, .i32SgtZero =>
    .ok (.mk (.lit (.bool (decide (0 < i)))) r fun w ok => .gt32 (h w ok) rfl)
  | .mk (.index _ flag) r h, .i32SgtZero =>
    .ok (.mk (.lit (.bool flag)) r fun w ok => .gt32 (h w ok) (signed_test ..))
  | .mk (.param key lo off) r h, .i32LtZero =>
    if pos : 0 <= off /\ off <= lo then
      .ok (.mk (.lit (.bool false)) r (by
        intro w ok
        apply Calculates.lt32 (h w ok)
        apply decide_eq_false
        have lower : off <= parameter (w.params key) lo := by
          unfold parameter
          split <;> first | exact pos.2 | exact Int32.le_trans pos.2 (by assumption)
        rw [Int32.lt_iff_toInt_lt, Int32.toInt_zero, Int32.toInt_sub_of_le _ _ pos.1 lower]
        rw [Int32.le_iff_toInt_le] at lower
        omega))
    else .error "unknown parameter sign"
  | .mk .nonneg r h, .i64SltZero =>
    .ok (.mk (.lit (.bool false)) r (by
      intro w ok
      apply Calculates.lt64 (h w ok)
      split <;> simp_all))
  | .mk (.lit (.i32 i)) r h, .i32LtZero =>
    .ok (.mk (.lit (.bool (decide (i < 0)))) r fun w ok => .lt32 (h w ok) rfl)
  | .mk (.lit (.i64 i)) r h, .i64SltZero =>
    .ok (.mk (.lit (.bool (decide (i < 0)))) r fun w ok => .lt64 (h w ok) rfl)
  | .mk (.lit (.i64 i)) r h, .i64SgtZero =>
    .ok (.mk (.lit (.bool (decide (0 < i)))) r fun w ok => .gt64 (h w ok) rfl)
  | _, op => .error s!"unsupported symbolic test {repr op}"

private def binary (op : BinOp) (l : Calculation base g t a) (r : Calculation base g l.rest b) :
    Except String (Calculation base g t (.binary op a b)) :=
  match op, l, r with
  | .i32Add, .mk (.charge n err x) _ h, .mk (.charge m bad y) more k =>
    if eq : n = m /\ err = bad then
      .ok (.mk (.charge n err (.add x y)) more (by
        let .intro size flag := eq
        subst m bad
        intro w pre
        simp only [Term.val, Charge.sum]
        exact .add32 (h w pre) (k w pre)))
    else .error "mixed output groups"
  | .i32Add, .mk (.charge n bad x) _ h, .mk (.lit (.i32 0)) more k =>
    .ok (.mk (.charge n bad x) more (by
      intro w pre
      have add := Calculates.add32 (u := x.value (restrict n bad w.replies)) (w := 0)
        (h w pre) (k w pre)
      rw [Int32.add_zero] at add
      exact add))
  | .i32Add, .mk (.lit (.i32 0)) _ h, .mk (.charge n bad y) more k =>
    .ok (.mk (.charge n bad y) more (by
      intro w pre
      have add := Calculates.add32 (u := 0) (w := y.value (restrict n bad w.replies))
        (h w pre) (k w pre)
      rw [Int32.zero_add] at add
      exact add))
  | .i32Add, .mk (.param key lo off) _ h, .mk (.lit (.i32 i)) more k =>
    .ok (.mk (.param key lo (off - i)) more (by
      intro w ok
      have step := Calculates.add32 (u := parameter (w.params key) lo - off)
        (w := i) (h w ok) (k w ok)
      simp only [Term.val]
      rw [Int32.sub_eq_add_neg off i, <- Int32.sub_sub, Int32.sub_eq_add_neg _ (-i), Int32.neg_neg]
      exact step))
  | .i32Sub, .mk (.param key lo off) _ h, .mk (.lit (.i32 i)) more k =>
    .ok (.mk (.param key lo (off + i)) more (by
      intro w ok
      have step := Calculates.sub32 (u := parameter (w.params key) lo - off)
        (w := i) (h w ok) (k w ok)
      rw [Int32.sub_sub] at step
      exact step))
  | .i32Add, .mk (.lit (.i32 i)) _ h, .mk (.lit (.i32 j)) more k =>
    .ok (.mk (.lit (.i32 (i+j))) more fun w ok => .add32 (h w ok) (k w ok))
  | .i32Sub, .mk (.lit (.i32 i)) _ h, .mk (.lit (.i32 j)) more k =>
    .ok (.mk (.lit (.i32 (i-j))) more fun w ok => .sub32 (h w ok) (k w ok))
  | .i64Eq, .mk (.except x) _ h, .mk (.lit (.i64 y)) more k =>
    if same : x = y then .ok (.mk (.lit (.bool false)) more (by
      intro w ok
      subst y
      apply Calculates.binary (a := .i64 (if w.probe = x then x+1 else w.probe)) (b := .i64 x) (h w ok) (k w ok)
      split
      . have ne : Not (x+1 = x) := by rw [Int64.add_eq_left]; decide
        exact congrArg Value.bool (beq_eq_false_iff_ne.mpr ne).symm
      . rename_i ne
        exact congrArg Value.bool (beq_eq_false_iff_ne.mpr ne).symm))
    else .error "unknown comparison"
  | .i64Add, .mk (.prior x) _ h, .mk (.long y) more k =>
    .ok (.mk (.plus x y) more fun w ok => .add64 (h w ok) (k w ok))
  | .i64Eq, .mk (.lit (.i64 i)) _ h, .mk (.lit (.i64 j)) more k =>
    .ok (.mk (.lit (.bool (i == j))) more fun w ok =>
      Calculates.binary (a := .i64 i) (b := .i64 j) (h w ok) (k w ok) rfl)
  | .i64Add, .mk (.lit (.i64 i)) _ h, .mk (.lit (.i64 j)) more k =>
    .ok (.mk (.lit (.i64 (i+j))) more fun w ok => .add64 (h w ok) (k w ok))
  | .i64Add, .mk (.lit (.i64 i)) _ h, .mk (.long key) more k =>
    if z : i = 0 then .ok (.mk (.long key) more (by
      subst i
      intro w ok
      have sum := Calculates.add64 (u := 0) (w := w.longs key) (h w ok) (k w ok)
      rw [Int64.zero_add] at sum
      exact sum))
    else .error "unsupported symbolic offset"
  | .i64Sub, .mk (.lit (.i64 i)) _ h, .mk (.lit (.i64 j)) more k =>
    .ok (.mk (.lit (.i64 (i-j))) more fun w ok => .sub64 (h w ok) (k w ok))
  | _, _, _ => .error s!"unsupported symbolic operation {repr op}"

private def invoke {es : List Expr} (op : StreamOp) (args : Arguments base g t es) :
    Except String (Calculation base g t (.stream op es)) :=
  match args with
  | .mk xs (.call op' ys v :: rest) h =>
    if hit : op' = op /\ ys = xs /\ v.check op.signature.result = true then
      .ok (.mk v rest (by
        let .intro ho (.intro hy ht) := hit
        subst op' ys
        intro w ok
        exact Calculates.invoke (values := xs.map (Term.val w)) (h w ok) (Term.typed ht w)))
    else .error s!"expected {op'.signature.name} {repr ys}, got {op.signature.name} {repr xs}"
  | _ => .error s!"unexpected {op.signature.name}"

mutual
def calculate (base g : Cells) (t : Trace) : (e : Expr) ->
    Except String (Calculation base g t e)
  | .unit => .ok (.mk (.lit .unit) t (fun _ _ => .unit))
  | .i32Lit i => .ok (.mk (.lit (.i32 i)) t (fun _ _ => .i32))
  | .i64Lit i => .ok (.mk (.lit (.i64 i)) t (fun _ _ => .i64))
  | .boolLit i => .ok (.mk (.lit (.bool i)) t (fun _ _ => .bool))
  | .var x =>
    if hit : ((get g x).or (get base x)).isSome then
      .ok (.mk (_root_.Option.get _ hit) t (fun _ ok => .var (lookup ok (Option.some_get hit).symm)))
    else .error s!"unknown caller variable '{x}'"
  | .unary op a => do unary (<- calculate base g t a) op
  | .binary op a b => do
    let l <- calculate base g t a
    binary op l (<- calculate base g l.rest b)
  | .stream op es => do invoke op (<- supply base g t es)
  | _ => .error "unsupported symbolic expression"

def supply (base g : Cells) (t : Trace) : (es : List Expr) ->
    Except String (Arguments base g t es)
  | [] => .ok (.mk [] t (fun _ _ => .nil))
  | a :: es => do
    let h <- calculate base g t a
    let k <- supply base g h.rest es
    return .mk (h.term :: k.terms) k.rest (fun w ok => .cons (h.sound w ok) (k.sound w ok))
end

end Gnosis.Verifier.Stream.Symbolic
