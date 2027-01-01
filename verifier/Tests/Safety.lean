import Lean.Elab.Command
import Verifier.EntrySafety
import Verifier.RequestReplay
import Verifier.FiniteControl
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

open Gnosis.Libraries.Memory.Buffer (theory stepSlot)
open Gnosis.Libraries.Memory.Allocator (heap)
open Logic.Reasoning.Higher.Wire (Raw)

-- R keeps the two reachable sets separate. Allocation includes
-- refusal. Releasing the live handle is the only way to retire it.
def acquire := Request.transition (theory 1) stepSlot (heap []) .newBuffer [.i64 1]
def releaseOne := Request.transition (theory 1) stepSlot (heap live) .freeBuffer [.i64 1]
def reachable : Request.Invariant :=
  .disj (Request.range acquire) (Request.range releaseOne)

theorem allocationProof :
    ApiEmbedding.Proved (Request.goal (theory 1) stepSlot (heap []) .newBuffer [.i64 1]
      (Request.preserves reachable acquire)) :=
  Request.introduce (Buffers.agreement 1) (.intro _ (.intro rfl (.intro _ refused)))
    (.pair _ _ (.inl _ _ (Request.range_intro acquire)) (.hyp _ (.head _)))

theorem releaseProof :
    ApiEmbedding.Proved (Request.goal (theory 1) stepSlot (heap live) .freeBuffer [.i64 1]
      (Request.preserves reachable releaseOne)) :=
  Request.introduce (Buffers.agreement 1) (.intro _ (.intro rfl (.intro _ free)))
    (.pair _ _ (.inr _ _ (Request.range_intro releaseOne)) (.hyp _ (.head _)))

theorem reachableOfValid (h : Heap) (ok : valid h) : Request.valid heap reachable h := by
  have a := (Request.contract (Buffers.agreement 1) Buffers.replyType allocationProof).2
  have f := (Request.contract (Buffers.agreement 1) Buffers.replyType releaseProof).2
  rcases ok with eq | eq | eq <;> subst h
  . exact (a _ _ refused).2.1
  . exact (a _ _ alloc).2.1
  . exact (f _ _ free).2.1

private theorem getBuffer (env : EvalEnv) :
    SafeExpr (Step 1) valid (program body) env [] (.stream .newBuffer [.i64Lit 1]) allocated := by
  refine Request.stream (r := isValue [.i64 1] []) (Buffers.agreement 1) ?_ ?_
  . refine .cons (q := isValue (.i64 1) []) ?_ ?_
    . exact .value (v := .i64 1) (.inl rfl) (fun _ => rfl) (.intro rfl rfl)
    . intro v t ht hv
      rw [hv.1, hv.2]
      exact .nil (.inl rfl) (.intro rfl rfl)
  . intro xs t _ eq
    rw [eq.1, eq.2]
    refine .intro _ (.intro allocationProof ?_)
    intro v t h
    have hit : ApiEmbedding.Proved (Request.atReply acquire v (heap t)) :=
      .second (Request.atReply (Request.onState reachable) v (heap t)) _ h
    have value := allAlloc ((Request.transition_iff (Buffers.agreement 1) ..).mp hit)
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
  refine Request.stream (r := isValue [.i64 1] live) (Buffers.agreement 1) ?_ ?_
  . refine .cons (q := isValue (.i64 1) live) ?_ ?_
    . exact .value (v := .i64 1) (.inr (.inl rfl)) (fun _ => rfl) (.intro rfl rfl)
    . intro v t ht hv
      rw [hv.1, hv.2]
      exact .nil (.inr (.inl rfl)) (.intro rfl rfl)
  . intro xs t _ eq
    rw [eq.1, eq.2]
    refine .intro _ (.intro releaseProof ?_)
    intro v t h
    have hit : ApiEmbedding.Proved (Request.atReply releaseOne v (heap t)) :=
      .second (Request.atReply (Request.onState reachable) v (heap t)) _ h
    have value := allFree ((Request.transition_iff (Buffers.agreement 1) ..).mp hit)
    exact .intro (by rw [value.1]; rfl) (.intro (.inr (.inr value.2)) value)

-- The R premise cannot be discharged by proving a vacuous implication
-- about a disabled release. Nor can an accepted post exclude refusal.
example (pred : Request.Post) (raw : Raw) :
    Not (Request.check (theory 1) stepSlot (heap []) .freeBuffer [.i64 1] pred raw = true) := by
  intro ok
  have cert := Request.check_iff.mp (.intro raw ok)
  let .intro v (.intro _ (.intro t hit)) :=
    (Request.possible_iff (Buffers.agreement 1) ..).mp (.first _ _ cert)
  generalize eq : StreamCall.mk .freeBuffer [.i64 1] v = event at hit
  cases hit with
  | alloc | refused => cases eq
  | free bound h =>
    have same := one bound (Value.i64.inj (List.cons.inj (StreamCall.mk.inj eq).2.1).1)
    subst_vars
    have no := (transition_iff .rfl .rfl).mp h
    cases no

example (pred : Request.Post) (raw : Raw)
    (ok : Request.check (theory 1) stepSlot (heap []) .newBuffer [.i64 1] pred raw = true) :
    ApiEmbedding.Proved (Request.atReply pred (.i64 (-1)) (heap [])) /\
      ApiEmbedding.Proved (Request.atReply pred (.i64 1) (heap live)) := by
  have cert := Request.check_iff.mp (.intro raw ok)
  exact .intro (Request.specialize (.second _ _ cert) _ _
    ((Request.transition_iff (Buffers.agreement 1) ..).mpr refused))
    (Request.specialize (.second _ _ cert) _ _
    ((Request.transition_iff (Buffers.agreement 1) ..).mpr alloc))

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

-- The return formula relates the status and the exact final heap.
-- Refusing the allocation and releasing a successful one have different
-- frontiers even though neither owns any live cells.
open Logic.Reasoning.Higher.Horn (encode dataTy)
open Gnosis.Language.ProgramLogic (valueCode)
open ApiEmbedding (bits)

-- Concrete SL evidence for a refused one-byte allocation. The scalar
-- clause checks one magnitude bit, then zeroes up to the required width.
open Gnosis.Libraries.Object (natCode)
private def magnitude : Nat -> Nat -> Api.Evidence
  | 0, _ => .left .equal
  | n+1, x =>
    .right (.witness (natCode n) (.witness .leaf (.witness .leaf (.witness (Word.bits n 0)
      (.both (if x == 0 then .left .equal else .right .equal)
        (.both (.call (.left .equal)) (.call (magnitude n 0))))))))

private def refusal : Api.Evidence :=
  let signed := Api.Evidence.left (.witness (natCode 63) (.witness (natCode 1)
    (.witness (Word.bits 64 1) (.witness (Word.bits 63 1)
      (.both .equal (.both (.call (magnitude 63 1)) (.call (magnitude 64 1))))))))
  .right (.right (.witness (heap []) (.witness (Scalar.signedCode 1)
    (.witness (Word.bits 64 1) (.both .equal (.call signed))))))

-- The R proof uses the new state and reply as variables. Even though
-- the witness is a refusal, the proof must also handle success.
open Logic.Reasoning.Higher (Subst)
private def replies : Raw :=
  let body := (acquire.sub (Subst.push (.var (.tail _ (.head _)))
    (Subst.push (.var (.head _)) Subst.empty))).sub
      (Subst.lift dataTy (Subst.push (.var (.head dataTy)) (Subst.empty (V := [dataTy,dataTy]))))
  let post := Request.preserves reachable acquire
  let left := Request.onState (Request.range acquire)
  let right := Request.onState (Request.range releaseOne)
  Logic.Reasoning.Higher.Wire.tree (V := [])
    (.allI dataTy (.all dataTy (.imp acquire post))
      (.allI dataTy (.imp acquire post) (.introImp acquire post
        (.pair (.disj left right) acquire
          (.inl left right (.exI dataTy body Request.reply (.hyp acquire))) (.hyp acquire)))))

#eval show IO Unit from do
  let e := Request.Evidence.mk (.i64 (-1)) (heap []) refusal replies
  let replay := Request.replay (theory 1) stepSlot (heap []) .newBuffer
  let post := Request.preserves reachable acquire
  unless replay [.i64 1] post e do throw (IO.userError "SL/R allocation evidence rejected")
  if replay [.i64 2] post e || replay [.i64 1] .bot e ||
      replay [.i64 1] post {e with successor := heap live} ||
      replay [.i64 1] post {e with reply := .unit} ||
      replay [.i64 1] post {e with path := .yes} then
    throw (IO.userError "SL/R replay accepted changed obligation or witness")

def finished (status : Int32) (h : Heap) : Request.Post :=
  .conj (.eq Request.reply (encode (bits (valueCode (.i32 status)))))
    (.eq (.var (.head dataTy)) (encode (bits (heap h))))

def finalPost : Request.Post := .disj (finished 1 []) (finished 0 retired)

theorem finalOfResult (v : Value) (h : Heap) (ok : result v h) :
    Request.ensures heap finalPost v h := by
  unfold Request.ensures Request.atReply finalPost finished
  simp only [Logic.Reasoning.Higher.Formula.openAt, Logic.Reasoning.Higher.Formula.sub,
    Logic.Reasoning.Higher.Horn.image_encode]
  rcases ok with left | right
  . rw [left.1, left.2]
    exact .inl _ _ (.pair _ _ (.same _ _) (.same _ _))
  . rw [right.1, right.2]
    exact .inr _ _ (.pair _ _ (.same _ _) (.same _ _))

def certified (count : Int32) :
    Request.Entry (Step 1) heap reachable (program body) [.i32 count] [] finalPost where
  fn := mainFn body
  checked := rfl
  entry := rfl
  arguments := rfl
  scope := (checked count).scope
  body := by
    intro fuel
    apply ((safeBody _ fuel).mapInvariant reachableOfValid).consequence
    intro z h _ ret
    cases z with
    | continued => contradiction
    | returned => exact finalOfResult _ _ ret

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

-- Recover the exact prefix, post-allocation heap and requested handle
-- from the checked entry. A bad record stays in place. A replacement
-- is safe for every continuation script, even if this one is malformed.
example :
    let input := [request 1 1, release 2]
    let rest := [release 2]
    exists edge, ApiEmbedding.Proved (Prefix.goal (theory 1) stepSlot (heap []) (heap live)
      (mainFn body) [.i32 0] input rest edge) /\ edge = .pending .freeBuffer [.i64 1] := by
  let msg := s!"unexpected bufferFree call with {repr [Value.i64 1]}"
  have failed : executeWithFuel (program body) [.i32 0] {} 9 [request 1 1, release 2] =
      (.failed msg, {remainingCalls := [release 2]}) := by
    have entry : lookupFunction (program body) (program body).entry = some (mainFn body) := rfl
    unfold executeWithFuel
    rw [entry]
    simp only [mainFn, List.length_cons, List.length_nil, bne_self_eq_false,
      Bool.false_eq_true, ite_false, body, evalStmt, evalExpr, evalExprList]
    rfl
  have inspected := (checked 0).inspect (Buffers.agreement 1) 9 [request 1 1, release 2]
  rw [failed] at inspected
  let .intro used (.intro rest (.intro split (.intro frame all))) := inspected
  cases frame
  have same : used = [request 1 1] := List.append_cancel_right split.symm
  subst used
  let .intro edge (.intro proof seen) := (all live (.cons alloc (.nil _))).2
  refine .intro edge (.intro proof ?_)
  have runs : ((checked 0).action 9).run {remainingCalls := [request 1 1,release 1]} =
      (.ok (.i32 0), {}) :=
    (checked 0).runAction (entryRun body 0 9 [request 1 1, release 1] [] (.i32 0) (by
      simp only [Primitive.Success, body, evalStmt, evalExpr, evalExprList]
      rfl))
  cases edge with
  | returned => cases seen.1
  | cutoff reason =>
    have stop := seen.2 [release 1]
    cases (runs.symm.trans stop)
  | pending op xs =>
    let .intro k (.intro agree _) := seen.2
    have repair := agree [release 1]
    change ((checked 0).action 9).run {remainingCalls := [request 1 1,release 1]} = _ at repair
    let .intro _ (.intro _ (.intro first _)) := (Primitive.bind_iff ..).mp (repair.symm.trans runs)
    let .intro _ (.intro tail (.intro taken _)) := (Primitive.receive_iff ..).mp first
    have eq := (Primitive.take_iff ..).mp taken
    change [StreamCall.mk .freeBuffer [.i64 1] .unit] = _ at eq
    cases eq
    rfl

-- No R certificate can lose a consumed request or disguise a fault as fuel.
example (raw : Raw) :
    Not (Prefix.check (theory 1) stepSlot (heap []) (heap live) (mainFn body) [.i32 0]
      [request 1 1] [request 1 1] (.pending .freeBuffer [.i64 1]) raw = true) := by
  intro ok
  let .intro used (.intro eq path) :=
    ((Prefix.check_iff (Buffers.agreement 1) ..).mp (.intro raw ok)).1
  have len := congrArg List.length eq
  simp at len
  subst used
  cases path

example : Not (ApiEmbedding.Proved (Prefix.cutoff "condition is not Boolean")) := by
  intro bad
  have cut := (Prefix.cutoff_iff _).mp bad
  generalize he : "condition is not Boolean" = diagnostic at cut
  cases cut <;> revert he <;> decide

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

namespace Retry
open Control
open Logic.Reasoning.Higher (Formula Tree)
open Logic.Reasoning.Higher.Wire (tree)
open Gnosis.Libraries.Memory.Allocator (heap_inj)

-- From this empty heap a successful one-byte allocation returns 1.
-- Refusal retries. Only the success branch can leave the loop and it
-- returns directly after releasing the buffer. There is no fairness premise.
def attempt := Expr.unary .i64SltZero (.stream .newBuffer [.i64Lit 1])
def dropBuffer := Stmt.discard (.stream .freeBuffer [.i64Lit 1])
def finish := Stmt.return (.i32Lit 0)
def retry := Stmt.whileDo (.boolLit true)
  (.ite attempt (.discard .unit) (.seq dropBuffer finish)) (.return (.i32Lit 1))

def success := finished 0 retired
def policy : Finite.Contract Heap := .mk [] [[],live,retired] [(.i32 0, retired)]

-- The only client inputs are the program, state annotations and R proof.
-- No Lean proof of a leaf or guard is passed to the entry rule.
def notes : Finite.Outline Heap :=
  .loop (.boolLit true) (some []) (some []) none
    (.branch attempt (some []) (some []) (some live)
      (.block (.discard .unit) (some []) (some []) [])
      (.seq (.block dropBuffer (some live) (some retired) [])
        (.block finish (some retired) none policy.results)))
    (.block (.return (.i32Lit 1)) none none [])

def outline := notes.plan heap
open Finite (direct)
private def raw := tree (direct (outline.goal .bot success))

theorem accepted : Finite.check (Finite.Buffer.moves 1) heap policy (mainFn retry) notes raw = true := by
  have source : outline.code = retry := rfl
  simp only [Finite.check, Bool.and_eq_true_iff]
  refine .intro (.intro (.intro (.intro ?_ ?_) ?_) ?_) ?_
  . decide
  . rfl
  . rfl
  . rfl
  . change Plan.check retry .bot success outline raw = true
    simp only [Plan.check, source, decide_true, Bool.true_and, raw, Logic.Reasoning.Higher.Wire.replay,
      Logic.Reasoning.Higher.Wire.get_tree]
    simp only [outline, notes, policy, Finite.Outline.plan, Finite.start, Finite.outcomes,
      Finite.pair, Plan.goal, Plan.requires, Request.every, direct, stateIs, success, finished,
      Tree.check, Logic.Reasoning.Higher.raise, List.map_nil, decide_true, Bool.true_and, List.mem_singleton]

def certified (count : Int32) :
    Request.Entry (Step 1) heap (Finite.invariant heap policy.states) (program retry) [.i32 count] [] success :=
  Finite.entry (Finite.Buffer.exact 1).covers (fun _ _ h => heap_inj h) rfl rfl rfl accepted

-- Extract the observable claim from the R formula, independently of
-- the proof producer. A live allocation cannot count as a retired one.
theorem decode {v : Value} {h : Heap} (ok : Request.ensures heap success v h) :
    v = .i32 0 /\ h = retired := by
  unfold Request.ensures Request.atReply success finished at ok
  simp only [Formula.openAt, Formula.sub, Logic.Reasoning.Higher.Horn.image_encode,
    Request.reply, Request.underReply] at ok
  have both := ok.soundness Logic.Reasoning.Higher.trivialModel () Subst.empty
    (by intro _ j; cases j)
  exact .intro (Gnosis.Language.ProgramLogic.value_injective (Prefix.encoded_equal both.1))
    (heap_inj (Prefix.encoded_equal both.2))

theorem returns {count : Int32} {n : Nat} {used rest : Calls} {v : Value} {h : Heap}
    (path : Api.Path (Step 1) [] used h)
    (run : executeWithFuel (program retry) [.i32 count] {} n (used ++ rest) =
      (.returned v, {remainingCalls := rest})) : v = .i32 0 /\ h = retired :=
  decode ((certified count).returned (Buffers.agreement 1) path run).2.2

-- This path really returns after two refusals. A suffix is left untouched.
example : executeWithFuel (program retry) [.i32 0] {} 15
    [request 1 (-1), request 1 (-1), request 1 1, release 1, release 2] =
    (.returned (.i32 0), {remainingCalls := [release 2]}) := by
  apply entryRun
  simp only [Primitive.Success, retry, attempt, finish, dropBuffer, evalStmt, evalStmt.loop,
    evalExpr, evalExprList]
  rfl

-- Swap return and release in the success branch. No alternative proof,
-- invariant or outline can certify the resulting program for this contract.
def tooEarly := Stmt.whileDo (.boolLit true)
  (.ite attempt (.discard .unit) (.seq finish dropBuffer)) (.return (.i32Lit 1))

theorem reject {inv : Request.Invariant} (count : Int32) :
    Not (Nonempty (Request.Entry (Step 1) heap inv (program tooEarly) [.i32 count] [] success)) := by
  intro bad
  let .intro h := bad
  have run : executeWithFuel (program tooEarly) [.i32 count] {} 12 [request 1 1] =
      (.returned (.i32 0), {}) := by
    apply entryRun
    simp only [Primitive.Success, tooEarly, attempt, finish, dropBuffer, evalStmt, evalStmt.loop,
      evalExpr, evalExprList]
    rfl
  have impossible := (decode (h.returned (rest := []) (Buffers.agreement 1)
    (.cons alloc (.nil _)) run).2.2).2
  cases impossible

#eval show IO Unit from do
  unless Plan.check retry .bot success outline raw do
    throw (IO.userError "control proof rejected")
  if Plan.check tooEarly .bot success outline raw ||
      Plan.check retry .bot (finished 0 live) outline raw ||
      Plan.check retry .bot .bot outline (tree (direct (outline.goal .bot .bot))) then
    throw (IO.userError "control proof accepted changed body or return condition")

#print axioms accepted
#print axioms certified
#print axioms returns
#print axioms reject

open Lean in
#eval show Lean.CoreM Unit from do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``accepted, ``certified, ``returns, ``reject] do
    for dep in (<- Lean.collectAxioms name).toList do
      unless allowed.contains dep do throwError "unexpected axiom {dep} in {name}"

end Retry

end Gnosis.Verifier.Stream.Statement.SafetyTests
