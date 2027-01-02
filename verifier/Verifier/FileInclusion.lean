import Compiler.IRAgreement
import Compiler.Fuel
import Verifier.ProtocolWindow
import Verifier.TransferLoop

/-! Trace inclusion for buffer protocols. Start with a completed
execution of the file and a service history, with no path supplied
by the client. Recover the matching walk one response at a time. -/
namespace Gnosis.Verifier.Stream.ProtocolLoop.Inclusion
open Gnosis.Language Gnosis.Compiler.Machine
open Gnosis.Libraries
open Gnosis.Libraries.Arguments (View)
open Statement.IO (Device)
open Symbolic.Resource (memory Transfer transfer_iff)

def signed : Value -> Bool
  | .i32 _ | .i64 _ => true
  | _ => false

def arguments (c : StreamCall) := c.args.all signed

def release : StreamCall -> Bool
  | .mk .freeBuffer [.i64 _] .unit => true
  | _ => false

/-- The edge policy handles all variable replies. Only deterministic
releases may follow the loop. Require signed arguments because the
target representation erases signedness. -/
def closed (d : Spec) :=
  d.before.isEmpty && d.after.all release && d.windows.isSome &&
  d.edges.all (fun e => e.calls.all arguments)

/-- Outside the registry projection allow only direct single byte
offers, whose result is either acceptance or failure. -/
def Direct (calls : Calls) :=
  forall c, List.Mem c calls -> memory c = false ->
    (exists fd b r, c = .mk .putByte [.i32 fd,.i64 b] (.i32 r)) /\ OutputTrace.Good c

def Responds (limit : Nat) (calls : Calls) :=
  forall pre c tail, calls = pre ++ c :: tail ->
    arguments c /\ (c.op = .freeBuffer -> c.result = .unit) /\
    exists dev, Transfer limit pre dev /\ Pool.Reply dev c c.result

variable {limit : Nat} {cs : Calls} {dev : Device} {s : WindowAdapter.Linked.State}
  {attempts : List WindowAdapter.Attempts.Attempt} {d : Spec} {p : Program}

theorem projection (run : WindowAdapter.Attempts.run limit {} none attempts =
    some (cs.filter memory,s)) :
    exists t, Transfer limit cs t /\ s.history = t.history /\
      WindowAdapter.Represents (WindowAdapter.Linked.abstractState s) t := by
  let .intro t (.intro h more) := WindowAdapter.Attempts.refinement run
  rw [transfer_iff,List.filter_filter] at h
  simp only [Bool.and_self] at h
  exact .intro t (.intro ((transfer_iff ..).mpr h) more)

theorem responds (direct : Direct cs) (h : Transfer limit cs dev) : Responds limit cs := by
  intro pre c tail eq
  have run := (transfer_iff ..).mp h
  rw [eq,List.filter_append,List.filter_cons] at run
  let .intro u (.intro past rest) := Statement.IO.splitPath _ _ run
  have before := (transfer_iff limit pre u).mpr past
  split at rest
  . cases rest with
    | cons step _ =>
      have shape : arguments c /\ (c.op = .freeBuffer -> c.result = .unit) := by
        have keep := step
        cases step with
        | buffer alloc => cases alloc <;> exact .intro rfl (by intro e; first | rfl | cases e)
        | receive | send | observe => exact .intro rfl (by intro e; cases e)
      refine .intro shape.1 (.intro shape.2 (.intro u (.intro before ?_)))
      change Pool.Reply u c c.result
      cases c with
      | mk op args result =>
        unfold Pool.Reply
        simp only
        have keep := step
        cases step with
        | buffer a => exact .inl (.inl (.intro _ (.intro _ a)))
        | receive | send | observe => exact .inr (.intro (by simp) (.intro limit (.intro _ keep)))
  . rename_i no
    have member : List.Mem c cs := by rw [eq]; exact List.mem_append.mpr (.inr (.head _))
    let .intro (.intro _ (.intro _ (.intro _ shape))) ok :=
      direct c member (Bool.eq_false_iff.mpr no)
    subst c
    exact .intro rfl (.intro (by intro bad; cases bad)
      (.intro u (.intro before (.inl (.inr (.intro (.inl rfl) ok))))))

private theorem argsEqual {a b : List Value} (x : a.all signed) (y : b.all signed)
    (same : a.map Word.encode = b.map Word.encode) : a = b := by
  induction a generalizing b with
  | nil => simpa using same.symm
  | cons v a ih =>
    cases b with
    | nil => contradiction
    | cons w b =>
      simp only [List.all_cons,Bool.and_eq_true] at x y
      simp only [List.map_cons,List.cons.injEq] at same
      rw [ih x.2 y.2 same.2]
      have left := x.1
      have right := y.1
      have eq := same.1
      cases v <;> cases w <;> try contradiction
      all_goals
        simp [Word.encode] at eq
        simp
        first | exact Int32.toBitVec_inj.mp eq | exact Int64.toBitVec_inj.mp eq

theorem request {a b : StreamCall} (x : arguments a) (y : arguments b)
    (same : (event a).symbol = (event b).symbol /\ (event a).args = (event b).args) :
    {b with result := a.result} = a := by
  have op : a.op = b.op := by
    have unique (c e : StreamOp) : c.signature.symbol = e.signature.symbol -> c = e := by
      cases c <;> cases e <;> decide
    exact unique _ _ same.1
  have eq := argsEqual x y same.2
  simp only [<- eq,<- op]

def Agrees : Calls -> Word -> Calls -> Word -> Prop
  | [],v,[],w => v = w
  | a :: _,_,b :: _,_ =>
    (event a).symbol = (event b).symbol /\ (event a).args = (event b).args
  | _,_,_,_ => False

private theorem predict {tr : Trace Word} {x y : Word} {as bs : Calls}
    (pre : Calls) (left : tr.follow (events (pre ++ as)) = some (.done x))
    (right : Fits tr (events (pre ++ bs)) y) : Agrees as x bs y := by
  induction pre generalizing tr with
  | nil =>
    cases as <;> cases bs <;> cases tr <;>
      simp [events,Trace.follow] at left <;> cases right
    . exact left.symm
    . exact .intro left.1.1.symm left.1.2.symm
  | cons c pre ih =>
    cases tr <;> simp only [events,List.cons_append,List.map_cons,Trace.follow] at left <;>
      try contradiction
    split at left
    . cases right
      exact ih left (by assumption)
    . contradiction

variable {argv : View} {pre tail : Calls} {w : Word}

def Complete (p : Program) (argv : View) (calls : Calls) (w : Word) :=
  exists fuel, (Lowering.start p argv.words.length fuel).follow (events calls) = some (.done w)

theorem compareRuns (ok : Holds p d) (fits : argv.words.length + 1 < 2^31)
    (actual : Complete p argv (pre ++ tail) w)
    (path : Path d d.start cs d.stop) {rest : Calls}
    (eq : d.before ++ cs ++ d.after = pre ++ rest) :
    Agrees tail w rest (.w32 (d.status.code cs).toBitVec) := by
  let .intro fuel done := actual
  let .intro bound enough := (ok.run argv _ fits path).2
  have run := (enough (max fuel bound) (Nat.le_max_right ..)).2.1
  rw [eq] at run
  exact predict pre done ((execute_mono _ _ (Nat.le_max_left fuel bound)).fits run)

def Extends (d : Spec) (pre : Calls) :=
  exists body, Path d d.start body d.stop /\ exists more, body ++ d.after = pre ++ more

private theorem concat {x y z : String} {a b : Calls} (h : Path d x a y)
    (r : Path d y b z) : Path d x (a ++ b) z := by
  induction h with
  | done => exact r
  | more edge _ ih => rw [List.append_assoc]; exact .more edge (ih r)

theorem advance (live : Live d) (pool : PoolSafety d) (check : closed d) {a b : StreamCall}
    (args : arguments a) (free : a.op = .freeBuffer -> a.result = .unit)
    (past : Transfer limit pre dev) (reply : Pool.Reply dev a a.result)
    (matchCall : (event a).symbol = (event b).symbol /\ (event a).args = (event b).args)
    {x : String} {earlier : Calls} (start : Path d d.start earlier x)
    (rest : Path d x cs d.stop) {post : Calls}
    (split : cs ++ d.after = tail ++ b :: post)
    (prior : pre = earlier ++ tail) : Extends d (pre ++ [a]) := by
  simp only [closed,Bool.and_eq_true,List.isEmpty_iff] at check
  generalize stop : d.stop = z at rest
  induction rest generalizing earlier tail with
  | done =>
    rw [<- stop] at start
    have e := List.all_eq_true.mp check.1.1.2 b (by
      rw [List.nil_append] at split
      rw [split]
      exact List.mem_append.mpr (.inr (.head _)))
    have fixed : arguments b /\ b.op = .freeBuffer /\ b.result = .unit := by
      unfold release at e
      split at e
      . exact .intro rfl (.intro rfl rfl)
      . contradiction
    have same := request args fixed.1 matchCall
    have op : a.op = b.op := (congrArg StreamCall.op same).symm
    rw [free (op.trans fixed.2.1),<- fixed.2.2] at same
    refine .intro earlier (.intro start (.intro post ?_))
    rw [List.nil_append] at split
    change b = a at same
    simp only [prior,split,same,List.append_assoc,List.singleton_append]
  | @more x mid y calls suffix edge walk ih =>
    rw [List.append_assoc] at split
    have path : Path d x calls mid := by simpa using (Symbolic.Chain.more edge .done : Path d x (calls ++ []) mid)
    rcases List.append_eq_append_iff.mp split with inside | outside
    . let .intro rest (.intro eq next) := inside
      exact ih (concat start path) next
        (by rw [prior,eq,List.append_assoc]) stop
    . let .intro rest (.intro eq next) := outside
      cases rest with
      | nil =>
        rw [List.append_nil] at eq
        rw [List.nil_append] at next
        exact ih (tail := []) (concat start path) (by simpa using next.symm) (by simp [prior,eq]) stop
      | cons c more =>
        simp only [List.cons_append,List.cons.injEq] at next
        rw [<- next.1] at eq
        have step : Step d x (tail ++ b :: more) mid := by rw [<- eq]; exact edge
        have signedArgs : arguments b := List.all_eq_true.mp (List.all_eq_true.mp check.2 _ step) b
          (List.mem_append.mpr (.inr (.head _)))
        have same := request args signedArgs matchCall
        have answer : Pool.Reply dev b a.result := by
          unfold Pool.Reply Pool.Basic
          rw [same]
          have op : a.op = b.op := (congrArg StreamCall.op same).symm
          rw [<- op]
          exact reply
        have stored : d.storage.isSome := by simp [Spec.storage,check.1.2]
        have mem := pool.replies _ (Option.some_get stored).symm _ step earlier start
          tail b more rfl limit dev (by rw [check.1.1.1,List.nil_append,<- prior]; exact past) _ answer
        have alt := Covered.atCall (c := b) (rest := more) tail [] (live.2.2 _ step) _ mem
        let .intro e (.intro hit (.intro src (.intro extra body))) := alt
        have chosen : Step d e.src e.calls e.dst := hit
        simp only [List.nil_append,same] at body
        rw [src,<- body] at chosen
        let .intro final route := (live.2.1 _ hit).2
        refine .intro _ (.intro (concat start (.more chosen route)) (.intro (extra ++ final ++ d.after) ?_))
        simp only [prior,List.append_assoc]

/-- A completed execution cannot leave a missing call or append a new
one after return. At every request the service may change the reply. -/
theorem reconstruct (ok : Holds p d) (check : closed d)
    (fits : argv.words.length + 1 < 2^31) (actual : Complete p argv cs w)
    (legal : Responds limit cs) :
    exists body, Path d d.start body d.stop /\ cs = d.before ++ body ++ d.after /\
      w = .w32 (d.status.code body).toBitVec := by
  have empty : d.before = [] := List.isEmpty_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1).1
  have recover (pre tail : Calls) (eq : cs = pre ++ tail) (ext : Extends d pre) :
      exists body, Path d d.start body d.stop /\ cs = d.before ++ body ++ d.after /\
        w = .w32 (d.status.code body).toBitVec := by
    induction tail generalizing pre with
    | nil =>
      let .intro body (.intro path (.intro more rest)) := ext
      have agree := compareRuns ok fits (w := w) (pre := pre) (tail := []) (by rw [<- eq]; exact actual) path
        (rest := more) (by rw [empty,List.nil_append,rest])
      cases more with
      | cons => contradiction
      | nil => exact .intro body (.intro path (.intro (by rw [eq,empty,List.nil_append,rest]) agree))
    | cons a tail ih =>
      let .intro body (.intro path (.intro more rest)) := ext
      have agree := compareRuns ok fits (w := w) (pre := pre) (tail := a :: tail) (by rw [<- eq]; exact actual) path
        (rest := more) (by rw [empty,List.nil_append,rest])
      cases more with
      | nil => contradiction
      | cons b post =>
        let .intro signedArgs (.intro free (.intro prior (.intro past answer))) := legal pre a tail eq
        apply ih (pre ++ [a]) (by simp [eq])
        exact advance ok.live ok.poolSafety check signedArgs free past answer (b := b) agree .done path rest
          (List.nil_append _).symm
  let .intro body walk := ok.live.1
  exact recover [] cs rfl (.intro body (.intro walk (.intro _ rfl)))

open Statement.IO (layout updateLayout pathLayout)

/-- Changing observed bytes and dependent offers leaves the sequence
of allocations and releases fixed. -/
theorem sameLayout {a b : Calls} (same : SameSchedule a b) (start : List (Option Nat)) :
    (a.filter memory).foldl updateLayout start = (b.filter memory).foldl updateLayout start := by
  induction same generalizing start with
  | fixed => rfl
  | observe o v w => rw [Observation.memory,Observation.memory]; rfl
  | append _ _ first last =>
    rw [List.filter_append,List.filter_append,List.foldl_append,List.foldl_append,first,last]

theorem clear (pool : PoolSafety d) {cap : Nat} (windows : d.windows = some cap) (room : cap <= limit)
    (path : Path d d.start cs d.stop) (allowed : Transfer limit (d.before ++ cs ++ d.after) dev) :
    forall i, Gnosis.Libraries.Memory.lookup dev.heap i = none := by
  let .intro actual (.intro same (.intro _ valid)) :=
    pool.supplied cap windows cs path limit room .zeros
  let .intro t (.intro run _) := valid.1
  have clear := valid.2.1 t run
  have eq : layout dev.heap = layout t.heap := by
    rw [pathLayout ((transfer_iff ..).mp allowed),pathLayout ((transfer_iff ..).mp run)]
    exact sameLayout (.append (.append (.fixed _) same) (.fixed _)) _
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    have none := clear (i+1)
    rw [Memory.lookup] at none
    rw [Memory.lookup]
    have h := congrArg (fun xs => xs[i]?) eq
    simp only [layout,List.getElem?_map] at h
    cases a : dev.heap[i]? <;> cases b : t.heap[i]? <;>
      simp [a,b] at h none |- <;> try contradiction
    all_goals rw [none] at h; simpa using h

/-- Link the independent file interpreter to a completed response
history. This premise contains no path, predicate on the exit status,
source execution, resource invariant or correspondence assumption. -/
def Finished (ir entry : String) (argv : View) (limit : Nat) (calls : Calls)
    (w : Word) (attempts : List WindowAdapter.Attempts.Attempt)
    (state : WindowAdapter.Linked.State) :=
  (exists fuel, (IR.run ir entry [.w32 (Int32.ofNat argv.words.length).toBitVec] fuel).bind
    (fun t => t.follow (events calls)) = some (.done w)) /\
  Direct calls /\
  WindowAdapter.Attempts.run limit {} none attempts = some (calls.filter memory,state)

/-- The modeled registry is empty at return. Its actual byte history
agrees with the resource log, including partial writes and EOF. -/
def Recorded (d : Spec) (limit : Nat) (calls body : Calls) (w : Word)
    (state : WindowAdapter.Linked.State) :=
  state.nodes = [] /\
  (exists log, Api.Path (ByteFlow.Record limit) {} calls log /\
    log.device.history = state.history /\
    (forall i, Memory.lookup log.device.heap i = none) /\
    forall link, d.link = some link -> calls.all link.allows /\
      ((w = .w32 0 /\ ended link body /\ Statement.IO.received state.history = log.sent) \/
       (w = .w32 1 /\ List.IsPrefix log.sent (Statement.IO.received state.history))))

theorem recorded (pool : PoolSafety d) (copy : CompleteCopy d)
    {cap : Nat} (windows : d.windows = some cap) (room : cap <= limit)
    {pathCalls : Calls} (path : Path d d.start pathCalls d.stop)
    (status : w = .w32 (d.status.code pathCalls).toBitVec)
    (run : Transfer limit (d.before ++ pathCalls ++ d.after) dev)
    {state : WindowAdapter.Linked.State} (hist : state.history = dev.history)
    (rep : WindowAdapter.Represents (WindowAdapter.Linked.abstractState state) dev) :
    Recorded d limit (d.before ++ pathCalls ++ d.after) pathCalls w state := by
  have empty := clear pool windows room path run
  have noNodes : state.nodes = [] := by
    apply WindowAdapter.Linked.empty
    intro i
    cases h : (WindowAdapter.Linked.abstractState state).slots i with
    | none => rfl
    | some b =>
      let .intro _ (.intro live _) := (rep.get h).live
      rw [empty] at live
      contradiction
  let .intro log (.intro record same) := (ByteFlow.transfer ..).mp run
  refine .intro noNodes (.intro log (.intro record (.intro (by rw [same,hist])
    (.intro (by rw [same]; exact empty) ?_))))
  intro link present
  let .intro allowed flow := copy link present _ path
  refine .intro allowed ?_
  rw [hist,<- same,status]
  rcases flow limit log record with good | bad
  . exact .inl (.intro (by rw [good.1]; rfl) good.2)
  . exact .inr (.intro (by rw [bad.1]; rfl) bad.2)

/-- Every finite, completed interaction with the modeled service has
a derivation in the checked protocol, with exactly this sequence of
requests, replies, bytes and this returned word. -/
def Included (p : Program) (d : Spec) (ir : String) :=
  forall cap, d.windows = some cap -> forall limit, cap <= limit ->
    forall (argv : View), argv.words.length + 1 < 2^31 ->
    forall calls w attempts state, Finished ir p.entry argv limit calls w attempts state ->
    state.nodes = [] /\
    exists body, Path d d.start body d.stop /\ calls = d.before ++ body ++ d.after /\
      w = .w32 (d.status.code body).toBitVec /\
      EntryCase.Exact p (.mk argv calls (d.status.code body)) calls /\
      (exists log, Api.Path (ByteFlow.Record limit) {} calls log /\
        log.device.history = state.history /\
        (forall i, Memory.lookup log.device.heap i = none) /\
        forall link, d.link = some link -> calls.all link.allows /\
          ((w = .w32 0 /\ ended link body /\ Statement.IO.received state.history = log.sent) \/
           (w = .w32 1 /\ List.IsPrefix log.sent (Statement.IO.received state.history))))

theorem inclusion {ir name : String} {body : Stmt}
    (build : Gnosis.Compiler.Machine.checked p = .ok ir)
    (entry : lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 body))
    (ok : Holds p d) (check : closed d) : Included p d ir := by
  intro cap windows limit room argv fits calls w attempts state finished
  let .intro _ (.intro _ (.intro _ agree)) := IR.checked build entry
  have actual : Complete p argv calls w := (agree _ _ _).mpr finished.1
  let .intro t (.intro run (.intro hist rep)) := projection finished.2.2
  let .intro pathCalls (.intro path (.intro eq status)) :=
    reconstruct ok check fits actual (responds finished.2.1 run)
  subst calls
  let .intro empty log := recorded ok.poolSafety ok.completeCopy windows room path status run hist rep
  exact .intro empty (.intro pathCalls (.intro path (.intro rfl (.intro status
    (.intro (ok.run _ _ fits path) log)))))

/-- On a conserving path the only additional service allowed by
the descriptor policy is a direct offer of one byte. -/
theorem direct {link : ByteFlow.Link} (allowed : cs.all link.allows)
    (good : OutputTrace.Valid cs) : Direct cs := by
  intro c hit outside
  have accept := List.all_eq_true.mp allowed _ hit
  have valid := good c hit
  refine .intro ?_ valid
  cases c with
  | mk op args v =>
    cases op <;> try contradiction
    case putByte =>
      unfold OutputTrace.Good at valid
      split at valid <;> simp_all

def eligible (d : Spec) := closed d && d.link.isSome

end Gnosis.Verifier.Stream.ProtocolLoop.Inclusion
