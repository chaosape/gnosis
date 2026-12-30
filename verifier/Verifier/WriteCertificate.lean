import Verifier.DrainStrategy
import Verifier.WriteArithmetic

/-! Local proof terms for the pending loop. The ghost variable sent
denotes the prefix of this chunk already accepted by the output API.
It cannot be used in an executable expression. -/
namespace Gnosis.Verifier.Stream.Copy.WriteCertificate
open Gnosis.Language
open Arithmetic Form

inductive Local where
  | n | offset | pending

def name : Local -> String
  | .n => "n"
  | .offset => "offset"
  | .pending => "pending"

abbrev Response := Option Local
def afterName : Response -> String
  | none => "k"
  | some v => name v

inductive Index where
  | sent | offset | pending

structure Proof where
  total : Term Index
  start : Term Local
  length : Term Local
  advance : Option (Term Response)
  next : Term Response
  stop : Term Response

namespace Proof

def cursor (a : Proof) (off : Nat) := if a.advance.isSome then off else 0
def stored (a : Proof) (offset : Form) := if a.advance.isSome then offset else const 0
def context (a : Proof) : Index -> Form
  | .sent => position
  | .offset => a.stored position
  | .pending => remaining

def before (a : Proof) : Local -> Form
  | .n => a.total.normalize a.context
  | .offset => a.stored position
  | .pending => remaining

def after (a : Proof) (moved : Bool) : Response -> Form
  | none => result
  | some .offset => a.stored (if moved then position.add result else position)
  | some .n => a.before .n
  | some .pending => a.before .pending

def update (a : Proof) : Stmt :=
  let set := Stmt.assign "pending" (a.next.expr afterName)
  match a.advance with
  | some e => .seq (.assign "offset" (e.expr afterName)) set
  | none => set

def block (a : Proof) : Stmt :=
  .bind "k" (.stream .write [.i32Lit 1, .var "buffer", a.start.expr name, a.length.expr name])
    (.ite (.unary .i64SgtZero (.var "k")) a.update
      (.seq (.discard (.stream .report [.i32Lit 0]))
        (.seq (.assign "status" (.i32Lit 1))
          (.seq (.assign "pending" (a.stop.expr afterName))
            (.seq (.assign "reading" (.boolLit false)) (.assign "left" (.i32Lit 1)))))))

def invariant (a : Proof) (n : Int64) (off len : Nat) : Prop :=
  n = eval (Int64.ofNat off) (Int64.ofNat len) 0 (a.total.normalize a.context)

def strategy (a : Proof) : Strategy := .mk a.block a.cursor a.invariant

structure Valid (a : Proof) : Prop where
  balance : a.total.normalize a.context = position.add remaining
  start : a.start.normalize a.before = position
  length : a.length.normalize a.before = remaining
  advance : forall e, a.advance = some e -> e.normalize (a.after false) = position.add result
  next : a.next.normalize (a.after true) = remaining.sub result
  stop : a.stop.normalize (a.after false) = const 0

private def requireLaw (claim : Prop) [Decidable claim] (msg : String) :
    Except String (PLift claim) :=
  if h : claim then .ok (.up h) else .error msg

def check (a : Proof) : Except String (PLift a.Valid) := do
  let .up h <- requireLaw (a.total.normalize a.context = position.add remaining)
    "loop invariant does not account for the whole read"
  let .up i <- requireLaw (a.start.normalize a.before = position)
    "write offset differs from the accepted prefix"
  let .up j <- requireLaw (a.length.normalize a.before = remaining)
    "write length differs from the pending byte count"
  let .up k <- requireLaw (a.advance.map (Term.normalize (a.after false)) =
    a.advance.map (fun _ => position.add result)) "positive write does not advance the cursor by k"
  let .up l <- requireLaw (a.next.normalize (a.after true) = remaining.sub result)
    "positive write does not restore pending"
  let .up m <- requireLaw (a.stop.normalize (a.after false) = const 0)
    "blocked write must clear pending"
  return .up (.mk h i j (by
    intro e eq
    simpa only [eq, Option.map_some, Option.some.injEq] using k) l m)

theorem supported (a : Proof) : Fragment false a.block := by
  cases h : a.advance <;>
    simp [block, update, h, Fragment, StreamOnly, StreamArgs, Term.pureExpr]

theorem straight (a : Proof) : Flow.Uniform.Straight a.strategy.pass := by
  cases h : a.advance <;>
    simp [strategy, Strategy.pass, Flow.Uniform.Straight, script, block, update, h]

variable {a : Proof} {n k : Int64} {off len : Nat}

theorem balance (ok : a.Valid) :
    a.invariant n off len <-> n = Int64.ofNat (off + len) := by
  simp [invariant, ok.balance, Int64.ofNat_add]

/-- The two mutable locals are shared by the inline loop and
the standalone writer. The surrounding environment supplies n and buffer. -/
def slots (env : EvalEnv) (off : Nat) (len : Int64) : EvalEnv :=
  (env.bind "offset" (.i64 (Int64.ofNat off))).bind "pending" (.i64 len)

variable {env : EvalEnv}

private theorem readLocal (size : env.lookup? "n" = some (.i64 n))
    (inv : a.invariant n off len) (v : Local) :
    (slots env (a.cursor off) (Int64.ofNat len)).lookup? (name v) =
    some (.i64 (eval (Int64.ofNat off) (Int64.ofNat len) 0 (a.before v))) := by
  cases v with
  | n => exact size.trans (congrArg (fun i => some (Value.i64 i)) inv)
  | offset => cases h : a.advance <;> simp only [before, stored, cursor, h] <;> simp <;> rfl
  | pending => rw [before, rem]; rfl

theorem readAfter (ok : a.Valid) (size : env.lookup? "n" = some (.i64 n))
    (inv : a.invariant n off len) (v : Response) :
    ((slots env (a.cursor off) (Int64.ofNat len)).bind "k" (.i64 k)).lookup? (afterName v) =
    some (.i64 (eval (Int64.ofNat off) (Int64.ofNat len) k (a.after false v))) := by
  cases v with
  | none => rw [after, amt]; rfl
  | some v =>
    cases v with
    | n =>
      rw [after, before, ok.balance, plus, pos, rem, <- Int64.ofNat_add, <- (balance ok).mp inv]
      exact size
    | offset => cases h : a.advance <;> simp [after, stored, cursor, h] <;> rfl
    | pending => rw [after, before, rem]; rfl

private theorem moved (ok : a.Valid) (size : env.lookup? "n" = some (.i64 n))
    (inv : a.invariant n off len) (i : Nat) (v : Response) :
    ((slots env (a.cursor (off+i)) (Int64.ofNat len)).bind "k" (.i64 (Int64.ofNat i))).lookup?
      (afterName v) =
    some (.i64 (eval (Int64.ofNat off) (Int64.ofNat len) (Int64.ofNat i) (a.after true v))) := by
  cases v with
  | none => rw [after, amt]; rfl
  | some v =>
    cases v with
    | n => exact readAfter (v := some .n) (k := Int64.ofNat i) ok size inv
    | offset => cases h : a.advance <;> simp [after, stored, cursor, h, <- Int64.ofNat_add] <;> rfl
    | pending => rw [after, before, rem]; rfl

variable {p : Program} {cs : Calls}

theorem submit (ok : a.Valid) (buf : env.lookup? "buffer" = some (.i64 1))
    (size : env.lookup? "n" = some (.i64 n))
    (inv : a.invariant n off len) :
    Calculates (.stream .write [.i32Lit 1, .var "buffer", a.start.expr name, a.length.expr name])
      (slots env (a.cursor off) (Int64.ofNat len)) (send off len k :: cs) (.i64 k) cs := by
  have start := a.start.calculates (cs := send off len k :: cs) (readLocal size inv)
  have size := a.length.calculates (cs := send off len k :: cs) (readLocal size inv)
  rw [ok.start, pos] at start
  rw [ok.length, rem] at size
  exact .call (.cons .i32 (.cons (.var buf) (.cons start (.cons size .nil)))) rfl

theorem success (ok : a.Valid) (size : env.lookup? "n" = some (.i64 n))
    (inv : a.invariant n off len) (i : Nat) :
    Runs p a.update ((slots env (a.cursor off) (Int64.ofNat len)).bind "k" (.i64 (Int64.ofNat i)))
      cs (.continued ((slots env (a.cursor (off+i)) (Int64.ofNat len - Int64.ofNat i)).bind
        "k" (.i64 (Int64.ofNat i)))) cs := by
  have pending := a.next.calculates (cs := cs) (moved ok size inv i)
  rw [ok.next, minus, rem, amt] at pending
  unfold update
  cases h : a.advance with
  | none =>
    have same : a.cursor off = a.cursor (off+i) := by simp [cursor, h]
    rw [same]
    exact Runs.assign pending rfl
  | some e =>
    have advance := e.calculates (cs := cs)
      (readAfter (k := Int64.ofNat i) ok size inv)
    have eq : a.cursor (off+i) = off+i := by simp [cursor, h]
    rw [ok.advance e h, plus, pos, amt, <- Int64.ofNat_add, <- eq] at advance
    exact Runs.seq (Runs.assign advance rfl) (Runs.assign pending rfl)

theorem laws (ok : a.Valid) (p : Program) : a.strategy.Laws p where
  plain := by
    cases h : a.advance <;> simp [strategy, block, update, h, script, unguarded]
  straight := a.straight
  zero := by simp [strategy, cursor]
  init len := (balance ok).mpr (by simp)
  positive := by
    intro w off k bs cs gt le bound inv
    change a.invariant w.n off bs.length at inv
    refine .intro ?_ ((balance ok).mpr ?_)
    . have hp := positive gt (by omega)
      change Runs p a.block (w.frame.writing w.fd w.n (a.cursor off) (Int64.ofNat bs.length))
        (send off bs.length (Int64.ofNat k) :: cs)
        (.continued (w.frame.writing w.fd w.n (a.cursor (off+k)) (Int64.ofNat (bs.drop k).length))) cs
      rw [List.length_drop, Int64.ofNat_sub _ _ le]
      apply Runs.bind "k" (v := .i64 (Int64.ofNat k)) (more := cs)
        (r := .continued ((w.frame.writing w.fd w.n (a.cursor (off+k))
          (Int64.ofNat bs.length - Int64.ofNat k)).bind "k" (.i64 (Int64.ofNat k))))
        (submit (env := (w.frame.reading w.fd true).bind "n" (.i64 w.n)) ok rfl rfl inv)
      apply Runs.branch (b := true) (more := cs)
      . exact .gt64 (y := Int64.ofNat k) (.var rfl) (decide_eq_true hp)
      exact success (env := (w.frame.reading w.fd true).bind "n" (.i64 w.n)) ok rfl inv k
    . rw [List.length_drop, show off+k+(bs.length-k) = off+bs.length by omega]
      exact (balance ok).mp inv
  blocked := by
    intro w off bs r cs bad _ inv
    change a.invariant w.n off bs.length at inv
    change Runs p a.block (w.frame.writing w.fd w.n (a.cursor off) (Int64.ofNat bs.length))
      (send off bs.length r :: report 0 :: cs)
      (.continued (w.frame.abort.writing w.fd w.n (a.cursor off) 0 false)) cs
    apply Runs.bind "k" (v := .i64 r) (more := report 0 :: cs)
      (r := .continued ((w.frame.abort.writing w.fd w.n (a.cursor off) 0 false).bind "k" (.i64 r)))
      (submit (env := (w.frame.reading w.fd true).bind "n" (.i64 w.n)) ok rfl rfl inv)
    apply Runs.branch (b := false) (more := report 0 :: cs)
    . exact .gt64 (y := r) (.var rfl) (decide_eq_false (by
        rw [Int64.le_iff_toInt_le] at bad; rw [Int64.lt_iff_toInt_lt]; omega))
    have stop := a.stop.calculates (cs := cs)
      (readAfter (env := (({w.frame with bad := true} : Frame).reading w.fd true).bind "n" (.i64 w.n))
        (k := r) ok rfl inv)
    rw [ok.stop, literal] at stop
    refine Runs.seq (Runs.discard (v := .unit) (rest := cs) (.call (.cons .i32 .nil) rfl)) ?_
    refine Runs.seq (Runs.assign (v := .i32 1) (rest := cs) .i32 rfl) ?_
    refine Runs.seq (Runs.assign (v := .i64 0) (rest := cs) stop rfl) ?_
    refine Runs.seq (Runs.assign (v := .bool false) (rest := cs) .bool rfl) ?_
    exact Runs.assign (v := .i32 1) .i32 rfl

end Proof
end Gnosis.Verifier.Stream.Copy.WriteCertificate
