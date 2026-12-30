import Compiler.Replay
import Verifier.StreamExpression

namespace Gnosis.Verifier.Stream.Lowering
open Gnosis.Language Gnosis.Compiler.Machine Primitive

theorem unary_correct {op : UnOp} {a v : Value} {s t : RuntimeState}
    (h : Success (evalUnary op a) s v t) :
    (unary op (Word.encode a) (.w32 0) (.w64 0) (.ptr 0) (.bit 1)).eval =
      some (Word.encode v) /\ t = s := by
  cases op <;> cases a <;> simp only [evalUnary, fail_iff, pure_iff] at h <;> try contradiction
  all_goals
    refine .intro ?_ h.2
    rw [h.1]
    simp only [unary, Word.encode, Instr.eval, bit, Ptr.isNull, Int32.toInt_toBitVec,
      Int64.toInt_toBitVec, Int32.toBitVec_toInt64, Int64.toBitVec_neg]
    try rfl
  case boolNot.bool b => cases b <;> rfl
  all_goals
    congr 3
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    exact Int32.toBitVec_inj (b := 0)

theorem binary_correct {op : BinOp} {a b v : Value} {s t : RuntimeState}
    (h : Success (evalBinary op a b) s v t) :
    (binary op (Word.encode a) (Word.encode b)).eval = some (Word.encode v) /\ t = s := by
  cases op <;> cases a <;> cases b <;>
    simp only [evalBinary, fail_iff, pure_iff] at h <;> try contradiction
  all_goals
    refine .intro ?_ h.2
    rw [h.1]
    simp only [binary, Word.encode, Instr.eval, bit, Int32.toBitVec_add, Int32.toBitVec_sub,
      UInt32.toBitVec_sub, Int64.toBitVec_add, Int64.toBitVec_sub]
    try rfl
  all_goals
    congr 3
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Int64.toBitVec_inj]

abbrev Locals := List (Prod String Value)

def names (env : EvalEnv) := env.locals.map Prod.fst

/-- A slot above the active frame may still contain a dead local. -/
def Agree : Locals -> Store -> Prop
  | [], _ => True
  | (_, v) :: xs, m => m xs.length = some (Word.encode v) /\ Agree xs m

variable {xs : Locals} {env : EvalEnv} {m : Store} {x : String} {v : Value}

theorem Agree.above {i : Nat} {w : Compiler.Machine.Word} (h : Agree xs m)
    (ge : xs.length <= i) : Agree xs (store m i w) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rw [List.length_cons] at ge
    exact .intro (by simpa [store, show Not (xs.length = i) from by omega] using h.1)
      (ih h.2 (by omega))

theorem Agree.push (h : Agree env.locals m) (x : String) (v : Value) :
    Agree (env.bind x v).locals (store m (names env).length (Word.encode v)) := by
  simp only [names, List.length_map, EvalEnv.bind, Agree]
  exact .intro (by simp [store]) (h.above (Nat.le_refl _))

theorem Agree.load (h : Agree env.locals m) (hit : env.lookup? x = some v) :
    exists i, slot (names env) x = some i /\ m i = some (Word.encode v) := by
  cases env with
  | mk xs =>
    simp only [EvalEnv.lookup?, names] at *
    induction xs with
    | nil => cases hit
    | cons a xs ih =>
      simp only [List.map, slot, List.length_map]
      rw [List.find?_cons] at hit
      split
      . rename_i eq
        simp only [eq, Option.map_some, Option.some.injEq] at hit
        rw [<- hit]
        exact .intro _ (.intro rfl h.1)
      . rename_i ne
        simp only [ne] at hit
        exact ih h.2 hit

private theorem update {ys : Locals} (h : Agree xs m)
    (ok : EvalEnv.assign.go x v xs = some ys) :
    ys.map Prod.fst = xs.map Prod.fst /\
    exists i, slot (xs.map Prod.fst) x = some i /\ i < xs.length /\
      Agree ys (store m i (Word.encode v)) := by
  induction xs generalizing ys with
  | nil => cases ok
  | cons a xs ih =>
    rw [EvalEnv.assign.go] at ok
    simp only [List.map, slot, List.length_map, List.length_cons]
    split at ok
    . rename_i eq
      rw [ite_eq_left eq]
      cases ok
      refine .intro (by simp [eq_of_beq eq]) (.intro _ (.intro rfl (.intro (by omega) ?_)))
      exact .intro (by simp [store]) (h.2.above (Nat.le_refl _))
    . rename_i ne
      rw [ite_eq_right ne]
      split at ok
      . contradiction
      . rename_i zs eq
        cases ok
        let .intro same (.intro i (.intro idx (.intro lt rest))) := ih h.2 eq
        have len := congrArg List.length same
        simp only [List.length_map] at len
        refine .intro (by simp [same]) (.intro i (.intro idx (.intro (by omega) (.intro ?_ rest))))
        rw [len, store, ite_eq_right (by omega)]
        exact h.1

theorem Agree.assign {out : EvalEnv} (h : Agree env.locals m) (ok : env.assign x v = some out) :
    names out = names env /\ exists i, slot (names env) x = some i /\
      Agree out.locals (store m i (Word.encode v)) := by
  unfold EvalEnv.assign at ok
  split at ok
  . contradiction
  . rename_i ys eq
    cases ok
    let .intro same (.intro i (.intro idx (.intro _ rest))) := update h eq
    exact .intro same (.intro i (.intro idx rest))

theorem expressions (p : Program) (agree : Agree env.locals m) (f : Nat) :
    (forall e s v t, StreamOnly e -> Success (evalExpr {} p env f e) s v t ->
        Plays (eval m (term (names env) e)) (events s.remainingCalls) (Word.encode v)
          (events t.remainingCalls)) /\
    (forall es s vs t, StreamArgs es -> Success (evalExprList {} p env f es) s vs t ->
        Plays (arguments m (terms (names env) es)) (events s.remainingCalls) (vs.map Word.encode)
          (events t.remainingCalls)) := by
  induction f with
  | zero =>
    constructor
    . intro e s v t _ h; rw [evalExpr, fail_iff] at h; contradiction
    . intro es s vs t _ h
      cases es <;> simp only [evalExprList, pure_iff, fail_iff] at h
      . rw [h.1, h.2, terms, arguments]; exact .done
  | succ f ih =>
    constructor
    . intro e s v t scope h
      cases e <;> simp only [evalExpr, pure_iff, bind_iff] at h <;>
        simp only [StreamOnly] at scope
      case var x =>
        cases eq : env.lookup? x with
        | none => simp [eq, fail_iff] at h
        | some a =>
          simp only [eq, pure_iff] at h
          let .intro i (.intro hit loaded) := agree.load eq
          rw [h.1, h.2, term, hit]
          simp only [eval, loaded, Trace.read]
          exact .done
      case unary op e =>
        let .intro a (.intro u (.intro arg res)) := h
        have eq := unary_correct res
        rw [term, eval, eq.2]
        apply (ih.1 _ _ _ _ scope arg).bind
        rw [eq.1]
        exact .done
      case binary op l r =>
        let .intro a (.intro u (.intro left (.intro b (.intro w (.intro right res))))) := h
        have eq := binary_correct res
        rw [term, eval, eq.2]
        apply (ih.1 _ _ _ _ scope.1 left).bind
        apply (ih.1 _ _ _ _ scope.2 right).bind
        rw [eq.1]
        exact .done
      case stream op args =>
        let .intro vs (.intro u (.intro arg reply)) := h
        let .intro _ (.intro rest (.intro take eq)) := (receive_iff ..).mp reply
        rw [term, eval]
        apply (ih.2 _ _ _ _ scope arg).bind
        rw [(take_iff ..).mp take, eq]
        exact .ask .done
      all_goals
        rw [h.1, h.2, term, eval]
        exact .done
    . intro es s vs t scope h
      cases es <;> simp only [evalExprList, bind_iff, pure_iff] at h
      . rw [h.1, h.2, terms, arguments]; exact .done
      . let .intro a (.intro u (.intro arg (.intro b (.intro w (.intro rest eq))))) := h
        rw [terms, arguments, eq.1, eq.2]
        apply (ih.1 _ _ _ _ scope.1 arg).bind
        apply (ih.2 _ _ _ _ scope.2 rest).bind
        exact .done

theorem expression {p : Program} {e : Expr} {f : Nat} {s t : RuntimeState}
    (agree : Agree env.locals m) (scope : StreamOnly e) (h : Success (evalExpr {} p env f e) s v t) :
    Plays (eval m (term (names env) e)) (events s.remainingCalls) (Word.encode v)
      (events t.remainingCalls) :=
  (expressions p agree f).1 _ _ _ _ scope h

end Gnosis.Verifier.Stream.Lowering
