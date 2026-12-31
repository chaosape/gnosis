import Verifier.EntrySafety
import Verifier.BufferEffects
import Language.ML

/-! A whole input function with two legal branches and a real ownership
obligation. The checker for this test is the generic safety judgment. -/
namespace Gnosis.Verifier.Stream.Statement.SafetyTests
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory (Heap Allocator.perform)
open Gnosis.Language.Memory (transition_iff)
open Buffers (Step request release)

def sample : String :=
  "fun gnosis_main (count' : i32) : i32 = let val b = bufferNew 1 " ++
  "in if b < 0 then 1 else (bufferFree b; 0) end"

def body : Stmt :=
  .bind "b" (.stream .newBuffer [.i64Lit 1])
    (.ite (.unary .i64SltZero (.var "b")) (.return (.i32Lit 1))
      (.seq (.discard (.stream .freeBuffer [.var "b"])) (.return (.i32Lit 0))))

def mainFn (a : Stmt) : Function := .mk "gnosis_main" [("count'", .i32)] .i32 a
def program (a : Stmt) : Program := .mk "gnosis_main" [mainFn a] ""

-- Parser smoke test. The proof below uses the explicit AST.
#eval show IO Unit from do
  match ML.parseProgram sample with
  | .error msg => throw (IO.userError msg)
  | .ok p => unless p = program body do throw (IO.userError "unexpected program")

def live : Heap := [some [none]]
def retired : Heap := [none]
def valid (h : Heap) := h = [] \/ h = live \/ h = retired
def result (v : Value) (h : Heap) :=
  (v = .i32 1 /\ h = []) \/ (v = .i32 0 /\ h = retired)

theorem alloc : Step 1 [] (request 1 1) live :=
  .alloc (n := 1) (id := 1) (by decide) (by decide) (by decide)
    ((transition_iff .rfl .rfl).mpr rfl)
theorem refused : Step 1 [] (request 1 (-1)) [] := .refused .rfl .rfl
theorem free : Step 1 live (release 1) retired :=
  .free (id := 1) (by decide) ((transition_iff .rfl .rfl).mpr rfl)

private theorem one {n : Nat} (hn : n < 2^63) (eq : (1 : Int64) = Int64.ofNat n) :
    n = 1 := by
  have h := congrArg Int64.toInt eq
  rw [Int64.toInt_ofNat_of_lt hn] at h
  change (1 : Int) = n at h
  omega

def allocated (v : Value) (h : Heap) :=
  (v = .i64 (-1) /\ h = []) \/ (v = .i64 1 /\ h = live)

theorem allAlloc {v : Value} {h : Heap} (move : Step 1 [] (.mk .newBuffer [.i64 1] v) h) :
    allocated v h := by
  generalize eq : StreamCall.mk .newBuffer [.i64 1] v = e at move
  cases move with
  | free => cases eq
  | refused => cases eq; exact .inl (.intro rfl rfl)
  | alloc hn _ _ move =>
    have amount := one hn (Value.i64.inj (List.cons.inj (StreamCall.mk.inj eq).2.1).1)
    subst_vars
    have run := (transition_iff .rfl .rfl).mp move
    change some (live, Memory.Allocator.Reply.address { id := 1 }) = _ at run
    cases run; cases eq
    exact .inr (.intro rfl rfl)

theorem allFree {v : Value} {h : Heap} (move : Step 1 live (.mk .freeBuffer [.i64 1] v) h) :
    v = .unit /\ h = retired := by
  generalize eq : StreamCall.mk .freeBuffer [.i64 1] v = e at move
  cases move with
  | alloc | refused => cases eq
  | free handle move =>
    have id := one handle (Value.i64.inj (List.cons.inj (StreamCall.mk.inj eq).2.1).1)
    subst_vars
    have run := (transition_iff .rfl .rfl).mp move
    change some (retired, Memory.Allocator.Reply.done) = _ at run
    cases run; cases eq
    exact .intro rfl rfl

private def isValue {A : Type} (x : A) (s : Heap) (v : A) (t : Heap) :=
  v = x /\ t = s

private theorem getBuffer (env : EvalEnv) :
    SafeExpr (Step 1) valid (program body) env [] (.stream .newBuffer [.i64Lit 1]) allocated := by
  refine .stream (r := isValue [.i64 1] []) ?_ ?_ ?_
  . refine .cons (q := isValue (.i64 1) []) ?_ ?_
    . exact .value (v := .i64 1) (.inl rfl) (fun _ => rfl) (.intro rfl rfl)
    . intro v t ht hv
      rw [hv.1, hv.2]
      exact .nil (.inl rfl) (.intro rfl rfl)
  . intro xs t _ eq
    rw [eq.1, eq.2]
    exact .intro _ (.intro _ alloc)
  . intro xs u v t _ eq h
    rw [eq.1, eq.2] at h
    have value := allAlloc h
    refine .intro ?_ (.intro ?_ value)
    . rcases value with refused | ok
      . rw [refused.1]; rfl
      . rw [ok.1]; rfl
    . rcases value with refused | ok
      . exact .inl refused.2
      . exact .inr (.inl ok.2)

private theorem releaseBuffer (env : EvalEnv) :
    SafeExpr (Step 1) valid (program body) (env.bind "b" (.i64 1)) live
      (.stream .freeBuffer [.var "b"]) (isValue .unit retired) := by
  refine .stream (r := isValue [.i64 1] live) ?_ ?_ ?_
  . refine .cons (q := isValue (.i64 1) live) ?_ ?_
    . exact .value (v := .i64 1) (.inr (.inl rfl)) (fun _ => rfl) (.intro rfl rfl)
    . intro v t ht hv
      rw [hv.1, hv.2]
      exact .nil (.inr (.inl rfl)) (.intro rfl rfl)
  . intro xs t _ eq
    rw [eq.1, eq.2]
    exact .intro _ (.intro _ free)
  . intro xs u v t _ eq h
    rw [eq.1, eq.2] at h
    have value := allFree h
    exact .intro (by rw [value.1]; rfl) (.intro (.inr (.inr value.2)) value)

private theorem safeBody (env : EvalEnv) :
    SafeStmt (Step 1) valid (program body) .i32 env [] body (exits result) := by
  refine .binding (getBuffer env) ?_
  intro v t ht hv
  rcases hv with bad | good
  . rw [bad.1, bad.2]
    refine .branch (q := isValue (.bool true) []) ?_ ?_
    . refine .unary (r := isValue (.i64 (-1)) []) ?_ ?_
      . exact .value (v := .i64 (-1)) (.inl rfl) (fun _ => rfl) (.intro rfl rfl)
      . intro a u _ hit
        rw [hit.1, hit.2]
        exact .intro (.bool true) (.intro rfl (.intro rfl rfl))
    . intro a u _ hit
      rw [hit.1, hit.2]
      refine SafeStmt.ret (q := isValue (.i32 1) []) ?_ ?_
      . exact .value (v := .i32 1) (.inl rfl) (fun _ => rfl) (.intro rfl rfl)
      . intro x w _ val; rw [val.1, val.2]
        exact .intro rfl (.inl (.intro rfl rfl))
  . rw [good.1, good.2]
    refine .branch (q := isValue (.bool false) live) ?_ ?_
    . refine .unary (r := isValue (.i64 1) live) ?_ ?_
      . exact .value (v := .i64 1) (.inr (.inl rfl)) (fun _ => rfl) (.intro rfl rfl)
      . intro a u _ hit
        rw [hit.1, hit.2]
        exact .intro (.bool false) (.intro rfl (.intro rfl rfl))
    . intro a u _ hit
      rw [hit.1, hit.2]
      refine SafeStmt.seq (mid := fun _ w => w = retired) ?_ ?_
      . exact .discard (releaseBuffer env) fun _ _ _ val => val.2
      . intro out w hw eq
        subst w
        refine .ret (q := isValue (.i32 0) retired) ?_ ?_
        . exact .value (v := .i32 0) hw (fun _ => rfl) (.intro rfl rfl)
        . intro x w _ val; rw [val.1, val.2]
          exact .intro rfl (.inr (.intro rfl rfl))

def checked (count : Int32) :
    EntrySafe (Step 1) valid (program body) [.i32 count] [] result where
  fn := mainFn body
  checked := rfl
  entry := rfl
  arguments := rfl
  scope := by simp [mainFn, body, Supported, StreamOnly, StreamArgs]
  body := safeBody _

private theorem entryRun (a : Stmt) (count : Int32) (n : Nat) (cs rest : Calls) (v : Value)
    (run : Primitive.Success
      (evalStmt {} (program a) .i32 (parameters (mainFn a) [.i32 count]) n a)
      {remainingCalls := cs} (.returned v) {remainingCalls := rest}) :
    executeWithFuel (program a) [.i32 count] {} n cs =
      (.returned v, {remainingCalls := rest}) :=
  (application (fn := mainFn a) rfl rfl ..).mpr run

-- Both service alternatives occur. Check an unrelated suffix too.
example (count : Int32) :
    Buffers.Runs 1 [] retired .i32 body (parameters (mainFn body) [.i32 count])
      [request 1 1, release 1, release 1] (.returned (.i32 0)) [release 1] :=
  ((checked count).returned (n := 9) (v := .i32 0) (rest := [release 1])
    (Buffers.agreement 1) (.cons alloc (.cons free (.nil _))) (entryRun _ _ _ _ _ _ (by
      simp only [Primitive.Success, body, evalStmt, evalExpr, evalExprList]
      rfl))).1

example (count : Int32) :
    Buffers.Runs 1 [] [] .i32 body (parameters (mainFn body) [.i32 count])
      [request 1 (-1)] (.returned (.i32 1)) [] :=
  ((checked count).returned (n := 9) (v := .i32 1) (rest := [])
    (Buffers.agreement 1) (.cons refused (.nil _)) (entryRun _ _ _ _ _ _ (by
      simp only [Primitive.Success, body, evalStmt, evalExpr, evalExprList]
      rfl))).1

-- At the cut before release, the live heap is still owned.
example : Enabled (Step 1) live .freeBuffer [.i64 1] :=
  .intro _ (.intro _ free)

example : executeWithFuel (program body) [.i32 0] {} 9 [request 1 1] =
    (.failed "missing stream evidence for bufferFree", {}) := by
  have entry : lookupFunction (program body) (program body).entry = some (mainFn body) := rfl
  unfold executeWithFuel
  rw [entry]
  simp only [mainFn, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ite_false, body, evalStmt, evalExpr, evalExprList]
  rfl

def leak := Stmt.bind "b" (.stream .newBuffer [.i64Lit 1]) (.return (.i32Lit 0))

-- Refusal is legal but cannot hide the leak on a successful allocation.
example : Not (Nonempty (EntrySafe (Step 1) valid (program leak) [.i32 0] [] result)) := by
  intro bad
  let .intro h := bad
  have ok := (h.returned (n := 9) (v := .i32 0) (rest := []) (Buffers.agreement 1)
    (.cons alloc (.nil _)) (entryRun _ _ _ _ _ _ (by
      simp only [Primitive.Success, leak, evalStmt, evalExpr, evalExprList]
      rfl))).2.2
  rcases ok with failed | done
  . cases failed.2
  . cases done.2

-- An implementation returning success immediately has no successful allocation.
example : Not (Nonempty (EntrySafe (Step 1) valid (program (.return (.i32Lit 0)))
    [.i32 0] [] result)) := by
  intro bad
  let .intro h := bad
  have ok := (h.returned (n := 4) (v := .i32 0) (rest := []) (Buffers.agreement 1)
    (.nil _) (entryRun _ _ _ _ _ _ (by
      simp only [Primitive.Success, evalStmt, evalExpr]
      rfl))).2.2
  rcases ok with failed | done
  . revert failed; decide
  . cases done.2

-- A fault is different from missing service evidence. No terminating run
-- exists for this body, but the prefix theorem still rules it out.
def badOp : Stmt := .ite .unit (.return (.i32Lit 0)) (.return (.i32Lit 1))
example : Not (SafeStmt (Step 1) valid (program badOp) .i32 {} [] badOp (exits result)) := by
  intro h
  have stop := (h 5).realize
  let .intro cs (.intro t (.intro z (.intro _ (.intro _ (.intro eq last))))) := stop
  simp only [badOp, evalStmt, evalExpr] at eq
  change ((Except.error _ : Except String EvalResult), ({remainingCalls := cs} : RuntimeState)) = _ at eq
  cases eq
  have no : forall msg, Limit msg -> Not (msg = "condition is not Boolean") := by
    intro msg cut
    cases cut <;> decide
  exact no _ last rfl

-- A surplus invalid reply is still present after the allocation. The
-- consumed prefix cannot be lost by classifying this as invalid evidence.
example : exists msg, executeWithFuel (program body) [.i32 0] {} 9 [request 1 1, release 2] =
    (.failed msg, {remainingCalls := [release 2]}) /\ Scripted.Rejected [release 2] msg := by
  have entry : lookupFunction (program body) (program body).entry = some (mainFn body) := rfl
  unfold executeWithFuel
  rw [entry]
  simp only [mainFn, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ite_false, body, evalStmt, evalExpr, evalExprList]
  refine .intro s!"unexpected bufferFree call with {repr [Value.i64 1]}" (.intro rfl ?_)
  exact .intro (by intro h; cases h) (.intro .freeBuffer (.intro [.i64 1] rfl))

-- No protocol step admits a release from an empty heap. Even a claim
-- with a trivial postcondition cannot authorize this operation.
example : Not (SafeStmt (fun (_ : Unit) _ _ => False) (fun _ => True)
    (program body) .i32 {} () (.discard (.stream .freeBuffer [.i64Lit 1])) (fun _ _ => True)) := by
  intro h
  let .intro cs (.intro t (.intro z (.intro path (.intro _ (.intro run last))))) := (h 6).realize
  cases path with
  | cons first _ => contradiction
  | nil =>
    simp only [evalStmt, evalExpr, evalExprList] at run
    change ((Except.error "missing stream evidence for bufferFree" : Except String EvalResult),
      ({} : RuntimeState)) = _ at run
    cases run
    have no : forall msg, Limit msg -> Not (msg = "missing stream evidence for bufferFree") := by
      intro msg cut; cases cut <;> decide
    exact no _ last rfl

-- Preservation through arbitrary iterations alone cannot establish
-- termination. The false postcondition here cannot be reached.
example : SafeStmt (Step 1) valid (program body) .i32 {} []
    (.whileDo (.boolLit true) (.discard .unit) (.return (.i32Lit 1))) (fun _ _ => False) := by
  refine .loop (invariant := fun _ h => h = []) (test := fun _ => isValue (.bool true) [])
    (.inl rfl) rfl ?_ ?_
  . intro g t ht eq
    exact .value (v := .bool true) ht (fun _ => rfl) (.intro rfl eq)
  . intro g v t ht hit
    rw [hit.1]
    refine SafeStmt.discard (q := isValue .unit []) ?_ ?_
    . exact .value (v := .unit) ht (fun _ => rfl) (.intro rfl hit.2)
    . exact fun _ _ _ ok => ok.2

end Gnosis.Verifier.Stream.Statement.SafetyTests
