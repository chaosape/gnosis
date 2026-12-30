import Verifier.CopyFileLaws

/-! Cursor movement, allocation and return. Stopping early consumes
the final iteration without starting the next file. A failed allocation
runs the diagnostic branch without a release. -/
namespace Gnosis.Verifier.Stream.Copy.Control
open Gnosis.Language hiding Node
open Gnosis.Libraries.Control (Script)
open ControlPlan (Route Routes Piece means Valid)
open WriteInduction (Params readStart readEnd)
open Protocol (Node Layer)

variable {watch : Assertion} {d : Strategy} {cap c count i n : Nat} {p : Program} {cs mid tail : Calls} {a b r : Result}

private def params (c count i left : Nat) (bad : Bool) : Params :=
  .mk (.mk c count i left bad) 0 0

private theorem fileStep {w : Params} {J : Type} {children : J -> Node} {j : J}
    {ps : List (Piece Instruction J)} {result : Point -> Prop}
    (child : children j = .input c i cs mid a) (bound : c < 2^63) (indices : i+(n+1) < 2^31)
    (next : means (machine d cap p) children result ps
      (.continued ((Frame.mk c w.frame.count i (n+1) w.frame.bad).update a).advance.env, mid)) :
    means (machine d cap p) children result (.block guardFile :: .child j .input :: ps)
      (.continued (Frame.mk c w.frame.count i (n+1) w.frame.bad).env, cs) := by
  have positive := pos32 (Nat.succ_pos n) (by omega)
  let z := Frame.mk c w.frame.count i (n+1) w.frame.bad
  have guard : Calculates fileCond z.env cs (.bool true) cs := fileTest (decide_eq_true positive)
  have seen : d.watch fileCond (.continued z.env, cs) := by
    simp only [Strategy.watch, (show Not (fileCond = writeCond) by intro h; cases h), ite_false, ite_true]
    exact .intro z (.intro _ (.intro rfl (Nat.succ_pos n)))
  refine .intro trivial (.intro _ (.intro (Flow.atom.mpr (.intro (Step.again guard.quoted) seen))
    (.intro (params c w.frame.count i (n+1) w.frame.bad) (.intro ?_ ?_))))
  . rw [child]
    exact .intro rfl (.intro rfl (.intro rfl
      (.intro bound (.intro (by omega) (.intro (Nat.succ_pos n) rfl)))))
  intro y post
  rw [child] at post
  change y = (.continued (z.update a).advance.env, mid) at post
  subst y
  exact next

theorem stopFiles (stop : r.stopped = true) :
    Valid (machine d cap p) ((plans d cap).next false) (fun _ => .input c i cs tail r)
      (.inputs c i (n+1) cs tail r) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro bound (.intro indices eq) := h
  subst x
  refine fileStep (a := r) (j := ()) (w := w) (ps := []) (mid := tail) rfl bound indices ?_
  exact Exists.intro (i+1) (by simp only [Frame.advance, Frame.update, stop, ite_true])

theorem nextFile (keep : a.stopped = false) :
    Valid (machine d cap p) (plans d cap).join
      (ControlPlan.children (.input c i cs mid a) (.inputs c (i+1) n mid tail b))
      (.inputs c i (n+1) cs tail (a.thenDo b)) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro bound (.intro indices eq) := h
  subst x
  refine fileStep (a := a) (j := false) (w := w) (ps := [.child true .inputs])
    (mid := mid) rfl bound indices ?_
  refine .intro (params c w.frame.count (i+1) n (w.frame.bad || a.failed))
    (.intro (.intro rfl (.intro bound (.intro (by omega) ?_))) ?_)
  . simp only [Frame.advance, Frame.update, keep, Bool.false_eq_true, ite_false, params, Nat.add_sub_cancel]
  intro y post
  let .intro j eq := post
  refine Exists.intro j ?_
  simpa only [Result.thenDo, <- Bool.or_assoc, params] using eq

private def locals (cap count : Nat) (buf : Int64) : EvalEnv :=
  (((((initial count).bind "capacity" (.i64 (Int64.ofNat cap))).bind "buffer" (.i64 buf)).bind
    "index" (.i32 0)).bind "left" (.i32 (Int32.ofNat count))).bind "status" (.i32 0)

private theorem headerStep {buf : Int64} :
    Flow.Run (marked p watch) (header cap) (.continued (initial count), allocate cap buf :: cs)
      (.continued (locals cap count buf), cs) := by
  apply ordinary (s := (header cap)) rfl
  let env := (initial count).bind "capacity" (.i64 (Int64.ofNat cap))
  let heap := env.bind "buffer" (.i64 buf)
  let idx := heap.bind "index" (.i32 0)
  have capacity : Calculates (.i64Lit (Int64.ofNat cap)) (initial count) (allocate cap buf :: cs)
      (.i64 (Int64.ofNat cap)) (allocate cap buf :: cs) := .i64
  have alloc : Calculates (.stream .newBuffer [.var "capacity"]) env (allocate cap buf :: cs)
      (.i64 buf) cs := .call (.cons (.var rfl) .nil) rfl
  have index : Calculates (.i32Lit 0) heap cs (.i32 0) cs := .i32
  have left : Calculates (.var "count") idx cs (.i32 (Int32.ofNat count)) cs := .var rfl
  have status : Calculates (.i32Lit 0) (idx.bind "left" (.i32 (Int32.ofNat count))) cs
      (.i32 0) cs := .i32
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.bind capacity.quoted)) ?_))
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.bind alloc.quoted)) ?_))
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.slot index.quoted rfl)) ?_))
  exact Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.slot left.quoted rfl))
    (Flow.atom.mpr (Step.slot status.quoted rfl))))

private theorem cleanupStep {code : Int32} :
    Flow.Run (marked p watch) cleanup (.returned (.i32 code), []) (.returned (.i32 code), []) := by
  apply ordinary (s := cleanup) rfl
  iterate 4 refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.leave (r := .returned _))) ?_))
  exact Flow.atom.mpr (Step.leave (r := .returned _))

private theorem headerFixed : Flow.Uniform.Straight (header cap) := by
  simp [Flow.Uniform.Straight, header]

private theorem cleanupFixed : Flow.Uniform.Straight cleanup := by
  simp [Flow.Uniform.Straight, cleanup]

theorem noMemory :
    Valid (machine d cap p) ((plans d cap).next true) (fun _ => Protocol.origin)
      (.session c count [allocate c (-1), report 0] {failed := true}) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro _ (.intro _ eq)) := h
  subst x c
  have fixed : Flow.Uniform.Straight failure := by
    simp [failure, Flow.Uniform.Straight, allocated, script]
  refine .intro headerFixed (.intro _ (.intro (headerStep (buf := -1))
    (.intro fixed (.intro (.returned (.i32 1), []) (.intro ?_
      (.intro cleanupFixed (.intro _ (.intro cleanupStep rfl))))))))
  have test : Calculates (.unary .i64SltZero (.var "buffer")) (locals cap count (-1))
      [report 0] (.bool true) [report 0] := .lt64 (y := -1) (.var rfl) rfl
  apply ordinary (s := failure) rfl
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.branch test.quoted)) ?_))
  refine Runs.seq (r := .returned (.i32 1)) (Runs.discard (v := .unit) (rest := []) ?_) ?_
  case refine_1 => exact .call (.cons .i32 .nil) rfl
  exact Runs.ret .i32

private theorem initStep (indices : i + n < 2^31)
    (start : (count = 0 /\ i = 0 /\ n = 1) \/ (0 < count /\ i = 1 /\ n = count)) :
    Flow.Run (marked p watch) initFiles (.continued (locals cap count 1), cs)
      (.continued (Frame.mk cap count i n false).env, cs) := by
  apply ordinary (s := initFiles) rfl
  have test : Calculates (.unary .i64SltZero (.var "buffer")) (locals cap count 1)
      cs (.bool false) cs := .lt64 (y := 1) (.var rfl) rfl
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.branch test.quoted)) ?_))
  change Runs p (.ite (.unary .i32EqZero (.var "count"))
    (.assign "left" (.i32Lit 1)) (.assign "index" (.i32Lit 1)))
    (locals cap count 1) cs (.continued (Frame.mk cap count i n false).env) cs
  rcases start with eq | pos
  . let .intro eq (.intro index left) := eq
    subst count i n
    apply Runs.branch (b := true) (more := cs)
    case he => exact .eq32 (y := 0) (.var rfl) rfl
    apply Runs.assign (v := .i32 1)
    case update => rfl
    exact .i32
  . let .intro positiveCount (.intro index left) := pos
    subst i n
    have ne : Not (Int32.ofNat count = 0) := by
      have h := pos32 positiveCount (by omega)
      intro eq
      rw [eq, Int32.lt_iff_toInt_lt] at h
      omega
    apply Runs.branch (b := false) (more := cs)
    case he => exact .eq32 (y := Int32.ofNat count) (.var rfl) (beq_eq_false_iff_ne.mpr ne)
    apply Runs.assign (v := .i32 1)
    case update => rfl
    exact .i32

private theorem finalStep {bad : Bool} :
    Flow.Run (marked p watch) releaseAndReturn (.continued (Frame.mk cap count i 0 bad).env, [release])
      (.returned (.i32 (status bad)), []) := by
  apply ordinary (s := releaseAndReturn) rfl
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.exit (fileTest rfl).quoted)) ?_))
  refine Runs.seq (r := .returned (.i32 (status bad))) (Runs.discard (v := .unit) (rest := []) ?_) ?_
  case refine_1 => exact .call (.cons (.var rfl) .nil) rfl
  exact Runs.ret (.var rfl)

theorem allocatedFiles
    (start : (count = 0 /\ i = 0 /\ n = 1) \/ (0 < count /\ i = 1 /\ n = count)) :
    Valid (machine d cap p) ((plans d cap).next false) (fun _ => .inputs c i n cs [release] r)
      (.session c count (allocate c 1 :: cs) r) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro bound (.intro limit eq)) := h
  subst x c
  have indices : i + n < 2^31 := by omega
  have initFixed : Flow.Uniform.Straight initFiles := by
    simp [Flow.Uniform.Straight, initFiles, allocated, script]
  refine .intro headerFixed (.intro _ (.intro (headerStep (buf := 1))
    (.intro initFixed (.intro _ (.intro (initStep indices start) (.intro (params cap count i n false)
      (.intro (.intro rfl (.intro bound (.intro indices rfl))) ?_)))))))
  intro y post
  let .intro j eq := post
  change y = (.continued (Frame.mk cap count j 0 (false || r.failed)).env, [release]) at eq
  rw [Bool.false_or] at eq
  subst y
  have fixed : Flow.Uniform.Straight releaseAndReturn := by
    simp [Flow.Uniform.Straight, releaseAndReturn, script]
  exact .intro fixed (.intro _ (.intro finalStep
    (.intro cleanupFixed (.intro _ (.intro cleanupStep rfl)))))

theorem laws (cap : Nat) (p : Program) (ok : d.Laws p) : ControlPlan.Laws (plans d cap) (machine d cap p) where
  emptyLaw edge := by
    cases edge with
    | done =>
      refine firstRoute rfl ?_
      intro w x h
      exact h.2.2
    | eof => exact eof
    | doneInputs _ _ =>
      refine firstRoute rfl ?_
      intro w x h
      exact Exists.intro _ (by simpa only [Bool.or_false] using h.2.2)
  stopLaw edge := by cases edge with | stop pos bad => exact blocked ok pos bad
  emitLaw edge := by
    cases edge with
    | step pos le => exact emitted ok pos le
    | abort pos le ne => exact abort ok pos le ne
    | stdin => exact stdin
    | file pos valid => exact fileOk pos valid
    | stop stop => exact stopFiles stop
    | initial zero => exact allocatedFiles (.inl (.intro zero (.intro rfl rfl)))
    | files pos => exact allocatedFiles (.inr (.intro pos (.intro rfl rfl)))
  faultLaw edge := by
    cases edge with
    | error => exact readFailure
    | missing _ pos => exact missingFile pos
    | closeError pos valid => exact closeError pos valid
    | noMemory => exact noMemory
  joinLaw edge := by
    cases edge with
    | more pos le => exact more ok pos le
    | next keep => exact nextFile keep

/-- One closed R induction covers the whole source body. Lean supplies
the edge-local obligations and reflects the resulting instruction path. -/
theorem bodyWith (ok : d.Laws p) (session : Protocol.Admitted cap count cs r)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Flow.Run (marked p d.watch) (script (mainWith d.block cap)) (.continued (initial count), cs)
      (.returned (.i32 (status r.failed)), []) := by
  have path := ControlPlan.run (laws cap p ok) (l := .session) (node := .session cap count cs r)
    (key := params cap count 0 count false) (now := (.continued (initial count), cs))
    (Flow.PathWitness.separates (main d cap)) session
    (.intro rfl (.intro rfl (.intro bound (.intro indices rfl))))
  let .intro y (.intro run eq) := path
  change y = (.returned (.i32 (status r.failed)), []) at eq
  subst y
  rw [<- Flow.associated, <- grouping, Flow.associated]
  exact run

theorem body (session : Protocol.Admitted cap count cs r)
    (bound : cap < 2^63) (indices : count < 2147483647) :
    Runs p (mainBody cap) (initial count) cs (.returned (.i32 (status r.failed))) [] := by
  unfold mainBody
  rw [show writeBody = Strategy.standard.block from rfl]
  exact marked.erase (bodyWith (Strategy.reference p) session bound indices)

end Gnosis.Verifier.Stream.Copy.Control
