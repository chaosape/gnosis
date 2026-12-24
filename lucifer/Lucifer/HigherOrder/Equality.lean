import Lucifer.HigherOrder.Term

namespace Lucifer.HigherOrder

/-- Finite encodings support executable equality by enumerating each argument
    tuple. The checker does not evaluate arbitrary function equality. -/
inductive TypeCode where
  | param (i : Nat)
  | base (s : Nat)
  | con (c : Nat) (args : TypeCode)
  | arrow (A B : TypeCode)
  | nil
  | cons (head tail : TypeCode)
  deriving DecidableEq

def TypeCode.encodeList : List TypeCode -> TypeCode
  | [] => .nil
  | x :: xs => .cons x (encodeList xs)

theorem TypeCode.encodeListInjective {xs ys} (h : encodeList xs = encodeList ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases h; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      have pair := TypeCode.cons.inj h
      rw [pair.1, ih pair.2]

def TypeExpr.encode {a n} : TypeExpr a n -> TypeCode
  | .param i => .param i.val
  | .base s => .base s
  | .con c args => .con c (TypeCode.encodeList (List.ofFn (fun i => (args i).encode)))
  | .arrow A B => .arrow A.encode B.encode

theorem TypeExpr.encodeInjective {a n} (A : TypeExpr a n) :
    forall B : TypeExpr a n, A.encode = B.encode -> A = B := by
  induction A with
  | param i =>
    intro B h
    cases B <;> try cases h
    exact congrArg TypeExpr.param (Fin.ext (TypeCode.param.inj h))
  | base s =>
    intro B h
    cases B with
    | param _ | con _ _ | arrow _ _ => cases h
    | base r => exact congrArg TypeExpr.base (TypeCode.base.inj h)
  | con c args ih =>
    intro B h
    cases B with
    | param _ | base _ | arrow _ _ => cases h
    | con d bs =>
      have pair := TypeCode.con.inj h
      cases pair.1
      apply congrArg (TypeExpr.con c)
      funext i
      apply ih i
      have lists := congrArg (fun xs => xs[i.val]?) (TypeCode.encodeListInjective pair.2)
      simpa using lists
  | arrow A B ih jh =>
    intro C h
    cases C with
    | param _ | base _ | con _ _ => cases h
    | arrow C D =>
      have pair := TypeCode.arrow.inj h
      rw [ih C pair.1, jh D pair.2]

instance {a n} : DecidableEq (TypeExpr a n) := fun A B =>
  decidable_of_iff (A.encode = B.encode) (.intro (A.encodeInjective B) (congrArg TypeExpr.encode))

def Var.index {a G A} : Var (a := a) G A -> Nat
  | .here => 0
  | .there v => v.index + 1

theorem Var.indexInjective {a G A} (v : Var (a := a) G A) :
    forall {B} (w : Var G B), v.index = w.index -> A = B /\ HEq v w := by
  induction v with
  | here =>
    intro B w h
    cases w with
    | here => exact .intro rfl HEq.rfl
    | there w => cases h
  | there v ih =>
    intro B w h
    cases w with
    | here => cases h
    | there w =>
      have pair := ih w (Nat.succ.inj h)
      cases pair.1
      cases eq_of_heq pair.2
      exact .intro rfl HEq.rfl

inductive TermCode where
  | var (index : Nat)
  | const (c : Nat) (types : TypeCode)
  | app (f x : TermCode)
  | lam (domain : TypeCode) (body : TermCode)
  deriving DecidableEq

def Term.encode {S G A} : Term S G A -> TermCode
  | .var v => .var v.index
  | .const c types => .const c (TypeCode.encodeList (List.ofFn (fun i => (types i).encode)))
  | .app f x => .app f.encode x.encode
  | .lam (A := A) body => .lam A.encode body.encode

/-- Encoding determines both the term and its type in a fixed signature and
    context. Binder types and constant type instances are retained explicitly. -/
theorem Term.encodeInjective {S G A} (t : Term S G A) :
    forall {B} (u : Term S G B), t.encode = u.encode -> A = B /\ HEq t u := by
  induction t with
  | var v =>
    intro B u h
    cases u with
    | const _ _ | app _ _ | lam _ => cases h
    | var w =>
      have pair := v.indexInjective w (TermCode.var.inj h)
      cases pair.1
      cases eq_of_heq pair.2
      exact .intro rfl HEq.rfl
  | const c types =>
    intro B u h
    cases u with
    | var _ | app _ _ | lam _ => cases h
    | const d inst =>
      have pair := TermCode.const.inj h
      cases pair.1
      have same : types = inst := by
        funext i
        apply TypeExpr.encodeInjective
        have lists := congrArg (fun xs => xs[i.val]?) (TypeCode.encodeListInjective pair.2)
        simpa using lists
      cases same
      exact .intro rfl HEq.rfl
  | app f x ih jh =>
    intro B u h
    cases u with
    | var _ | const _ _ | lam _ => cases h
    | app g y =>
      have pair := TermCode.app.inj h
      have funcs := ih g pair.1
      have args := jh y pair.2
      have sorts := TypeExpr.arrow.inj funcs.1
      cases sorts.1
      cases sorts.2
      cases eq_of_heq funcs.2
      cases eq_of_heq args.2
      exact .intro rfl HEq.rfl
  | @lam G A B body ih =>
    intro C u h
    cases u with
    | var _ | const _ _ | app _ _ => cases h
    | lam b =>
      have pair := TermCode.lam.inj h
      have domain := A.encodeInjective _ pair.1
      cases domain
      have bodies := ih b pair.2
      cases bodies.1
      cases eq_of_heq bodies.2
      exact .intro rfl HEq.rfl

instance {S G A} : DecidableEq (Term S G A) := fun t u =>
  decidable_of_iff (t.encode = u.encode)
    (.intro (fun h => eq_of_heq (t.encodeInjective u h).2) (congrArg Term.encode))

end Lucifer.HigherOrder
