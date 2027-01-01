import Verifier.HelperChain
import Verifier.PoolReplies
import Verifier.ByteFlow
import Verifier.ProtocolCounter
import Verifier.ProtocolResource
import Verifier.EntryWitness

/-! An application supplies both its observable transition system
and its representation invariant. Check every labelled edge in the
actual loop body and reassemble arbitrary finite paths at the entry. -/
namespace Gnosis.Verifier.Stream.ProtocolLoop
open Gnosis.Language Symbolic
open Gnosis.Libraries.Arguments (View)

structure Edge where
  src : String
  calls : Calls
  dst : String
  deriving DecidableEq

/-- A byte observation binds the result to any following byte offers.
The control target and output statuses are fixed by this branch. -/
structure Observation where
  src : String
  handle : Nat
  offset : Nat
  offers : List (Prod Int32 Int32)
  dst : String
  deriving DecidableEq

def Observation.script (o : Observation) (v : UInt8) : Calls :=
  Statement.IO.byte o.handle o.offset v :: o.offers.map (fun (fd,r) =>
    .mk .putByte [.i32 fd,.i64 (Int64.ofNat v.toNat)] (.i32 r))

def Observation.edge (o : Observation) (v : UInt8) : Edge := .mk o.src (o.script v) o.dst

def Observation.expand (o : Observation) := (List.range 256).map fun k => o.edge (UInt8.ofNat k)

theorem Observation.memory (o : Observation) (v : UInt8) :
    (o.script v).filter Resource.memory = [Statement.IO.byte o.handle o.offset v] := by
  have empty : ((o.script v).tail.filter Resource.memory) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x m
    simp only [script,List.tail_cons,List.mem_map] at m
    let .intro _ (.intro _ eq) := m
    subst x
    exact Bool.false_ne_true
  exact congrArg (List.cons _) empty

/-- Only the observed byte and its uses may vary with the supplied input.
In particular the caller retains all requested counts and write replies. -/
inductive SameSchedule : Calls -> Calls -> Prop where
  | fixed (cs) : SameSchedule cs cs
  | observe (o : Observation) (v w) : SameSchedule (o.script v) (o.script w)
  | append {a b c d} : SameSchedule a b -> SameSchedule c d -> SameSchedule (a ++ c) (b ++ d)

structure Spec where
  before : Calls
  start : String
  replies : List (Prod StreamOp (List Value))
  edges : List Edge
  stop : String
  after : Calls
  status : Result
  capacity : Option Nat
  metrics : Metrics
  balances : List Balance
  pool : Option Nat := none
  uses : List (Prod Edge Helpers.Batch) := []
  localReplies : List (Prod (Prod String StreamOp) (List Value)) := []

  windows : Option Nat := none
  observations : List Observation := []
  link : Option ByteFlow.Link := none
  progress : Option Result := none

def Spec.storage (d : Spec) := d.pool.or d.windows

def Spec.via (d : Spec) (e : Edge) := d.uses.lookup e

-- A separate marker for each call keeps a later helper from
-- discharging the earlier one's obligations with a similar trace.
def markers : List Helpers.Use -> Calls -> Trace
  | [], cs => trace cs
  | x :: xs, cs => .reuse x.key (cs.take x.script.length) ::
      markers xs (cs.drop x.script.length)

theorem markers_calls (w : World) (steps : List Helpers.Use) (cs : Calls) :
    calls w (markers steps cs) = cs := by
  induction steps generalizing cs with
  | nil => exact literal ..
  | cons x xs ih =>
    rw [markers,calls,ih,List.take_append_drop]

def Spec.events (d : Spec) (e : Edge) : Trace :=
  markers (((d.via e).map Helpers.Batch.steps).getD []) e.calls

theorem Spec.events_calls (d : Spec) (e : Edge) (w : World) : calls w (d.events e) = e.calls :=
  markers_calls ..

def Spec.counts (d : Spec) := totals d.status d.metrics

def Step (d : Spec) (x : String) (cs : Calls) (y : String) :=
  List.Mem (Edge.mk x cs y) d.edges

abbrev Path (d : Spec) := Chain (Step d)

def Spec.permitted (d : Spec) (src : String) (op : StreamOp) : List Value :=
  if op = .bufferByte && d.windows.isSome then Pool.byteReplies
  else if op.signature.result = .unit then [.unit]
  else ((d.localReplies.lookup (src,op)).or (d.replies.lookup op)).getD []

def Alternative (d : Spec) (src : String) (prior : Calls) (c : StreamCall) (v : Value) :=
  exists e, List.Mem e d.edges /\ e.src = src /\
    List.IsPrefix (prior ++ [{c with result := v}]) e.calls

/-- Alternatives preserve the request and every earlier reply in this
iteration. They may change all later calls and the destination state. -/
def Covered (d : Spec) (src : String) : Calls -> Calls -> Prop
  | _, [] => True
  | prior, c :: cs => List.Mem c.result (d.permitted src c.op) /\
    Every (d.permitted src c.op) (Alternative d src prior c) /\
    Covered d src (prior ++ [c]) cs

private def alternative (d : Spec) (src : String) (prior : Calls) (c : StreamCall) (v : Value) :
    Except String (PLift (Alternative d src prior c v)) := do
  let test := fun e : Edge => decide (e.src = src /\
    List.IsPrefix (prior ++ [{c with result := v}]) e.calls)
  if hit : (d.edges.find? test).isSome then
    let e := (d.edges.find? test).get hit
    have found : d.edges.find? test = some e := (Option.some_get hit).symm
    have yes := List.find?_some found
    return .up (.intro e (.intro (List.mem_of_find?_eq_some found)
      (of_decide_eq_true yes)))
  throw s!"uncovered reply to {c.op.signature.name} in state {src}"

def coverage (d : Spec) (src : String) :
    (prior cs : Calls) -> Except String (PLift (Covered d src prior cs))
  | _, [] => .ok (.up trivial)
  | prior, c :: cs => do
    if allowed : Membership.mem (d.permitted src c.op) c.result then
      let .up all <- checkAll (alternative d src prior c) (d.permitted src c.op)
      let .up rest <- coverage d src (prior ++ [c]) cs
      return .up (.intro allowed (.intro all rest))
    throw s!"undeclared reply to {c.op.signature.name} in state {src}"

def Live (d : Spec) :=
  (exists cs, Path d d.start cs d.stop) /\
  Every d.edges (fun e => (exists pre, Path d d.start pre e.src) /\
    (exists post, Path d e.dst post d.stop)) /\
  Every d.edges (fun e => Covered d e.src [] e.calls)

def Lifetime (d : Spec) :=
  forall cap, d.capacity = some cap -> forall cs, Path d d.start cs d.stop ->
    forall limit, cap <= limit -> Resource.Accounted limit (d.before ++ cs ++ d.after) []

def Available (d : Spec) (e : Edge) (s : Statement.IO.Device) :=
  forall use, d.via e = some use ->
    e.calls = use.script ++ use.after /\ Helpers.Owns s use.inputs /\
    Helpers.Fits s (use.script.filter Resource.memory) /\ Helpers.Linked use.inputs use.steps

def ServiceCoverage (d : Spec) :=
  forall cap, d.storage = some cap -> Every d.edges fun e =>
    forall cs, Path d d.start cs e.src -> forall pre c tail, e.calls = pre ++ c :: tail ->
      forall limit s, Resource.Transfer limit (d.before ++ cs ++ pre) s ->
      forall v, Pool.Reply s c v -> List.Mem v (d.permitted e.src c.op)

def Supplied (limit : Nat) (src : Pool.Supply) (cs : Calls) :=
  (exists t, Resource.Transfer limit cs t /\
    Gnosis.Libraries.Api.Path (Pool.Delivered src limit) {} (cs.filter Resource.memory) t) /\
  (forall t, Resource.Transfer limit cs t -> forall i, Gnosis.Libraries.Memory.lookup t.heap i = none) /\
  Pool.ReadEffects limit cs /\ Pool.AccessEffects limit cs /\ OutputTrace.Guarantee cs

def WindowSafety (d : Spec) :=
  forall cap, d.windows = some cap -> forall cs, Path d d.start cs d.stop ->
    forall limit, cap <= limit -> forall src, exists actual, SameSchedule cs actual /\
      Path d d.start actual d.stop /\ Supplied limit src (d.before ++ actual ++ d.after)

structure PoolSafety (d : Spec) : Prop where
  supplied : WindowSafety d
  cleanup : forall cap, d.pool = some cap -> forall cs, Path d d.start cs d.stop ->
    forall limit, cap <= limit -> Pool.Accounted limit (d.before ++ cs ++ d.after)
  replies : ServiceCoverage d
  output : forall cap, d.pool = some cap -> forall cs, Path d d.start cs d.stop ->
    OutputTrace.Guarantee (d.before ++ cs ++ d.after)
  ready : Every d.edges fun e => forall cs, Path d d.start cs e.src ->
    forall limit s, Resource.Transfer limit (d.before ++ cs) s -> Available d e s

def Balanced (d : Spec) :=
  Every d.balances fun b => forall cs, Path d d.start cs d.stop -> b.diff (d.counts cs) = b.gap

def Conserves (d : Spec) :=
  forall link, d.link = some link -> forall cs, Path d d.start cs d.stop ->
    let script := d.before ++ cs ++ d.after
    script.all link.allows /\
      forall limit t, Gnosis.Libraries.Api.Path (ByteFlow.Record limit) {} script t ->
        (d.status.code cs = 0 /\ Statement.IO.received t.device.history = t.sent) \/
        (d.status.code cs = 1 /\ List.IsPrefix t.sent (Statement.IO.received t.device.history))

/-- A copy may report success only after the final loop operation
observes EOF on its declared input. External cleanup follows. -/
def ended (link : ByteFlow.Link) (cs : Calls) : Bool :=
  match cs.reverse.head? with
  | some (.mk .read [.i32 fd,.i64 _,.i64 _] (.i64 r)) => fd == link.source && r == 0
  | _ => false

def CompleteCopy (d : Spec) :=
  forall link, d.link = some link -> forall cs, Path d d.start cs d.stop ->
    let script := d.before ++ cs ++ d.after
    script.all link.allows /\
      forall limit t, Gnosis.Libraries.Api.Path (ByteFlow.Record limit) {} script t ->
        (d.status.code cs = 0 /\ ended link cs /\ Statement.IO.received t.device.history = t.sent) \/
        (d.status.code cs = 1 /\ List.IsPrefix t.sent (Statement.IO.received t.device.history))

/-- A transition can spend part of the stated event budget. Any other
edge has to decrease a natural rank. Credits count mathematical events,
independently of the finite width of registers. -/
def Earlier (d : Spec) (metric : Result) (next current : Prod Nat String) :=
  exists cs, Step d current.2 cs next.2 /\ current.1 = next.1 + metric.measure cs

def Progress (d : Spec) :=
  forall m, d.progress = some m -> WellFounded (Earlier d m)

theorem progressOfRank {d : Spec} {m : Result} (r : String -> Nat)
    (dec : Every d.edges fun e => m.measure e.calls = 0 -> r e.dst < r e.src) :
    WellFounded (Earlier d m) := by
  apply WellFounded.intro
  intro start
  cases start
  rename_i budget state
  induction budget using Nat.strongRecOn generalizing state with
  | ind n outer =>
    generalize h : r state = k
    induction k using Nat.strongRecOn generalizing state with
    | ind k inner =>
      constructor
      intro smaller step
      cases smaller
      rename_i left next
      let .intro cs (.intro edge cost) := step
      change n = left + m.measure cs at cost
      by_cases used : m.measure cs = 0
      . have lt : r next < r state := dec _ edge used
        have same : left = n := by omega
        rw [same]
        exact inner (r next) (by omega) next rfl
      . exact outer left (by omega) next

structure Holds (p : Program) (d : Spec) : Prop where
  live : Live d
  lifetime : Lifetime d
  poolSafety : PoolSafety d
  balanced : Balanced d
  completeCopy : CompleteCopy d
  terminates : Progress d
  run : forall (argv : View) cs, argv.words.length + 1 < 2^31 ->
    Path d d.start cs d.stop ->
      let script := d.before ++ cs ++ d.after
      EntryCase.Exact p (.mk argv script (d.status.code cs)) script

theorem Holds.conserves {p : Program} {d : Spec} (h : Holds p d) : Conserves d := by
  intro link declared cs path
  let .intro allowed flow := h.completeCopy link declared cs path
  refine .intro allowed ?_
  intro limit t run
  rcases flow limit t run with good | bad
  . exact .inl (.intro good.1 good.2.2)
  . exact .inr bad

private theorem joinPath {d : Spec} {x y z : String} {cs tail : Calls}
    (first : Path d x cs y) (second : Path d y tail z) : Path d x (cs ++ tail) z := by
  induction first with
  | done => exact second
  | more step _ ih =>
    rw [List.append_assoc]
    exact .more step (ih second)

theorem Live.suffix {d : Spec} (live : Live d) {src dst : String} {cs : Calls}
    (path : Path d src cs dst) (exit : exists rest, Path d src rest d.stop) :
    exists rest, Path d dst rest d.stop := by
  induction path with
  | done => exact exit
  | more step _ ih => exact ih (live.2.1 _ step).2

/-- No responsive infinite execution can stay within a finite bound
on the specified environment events. The bound need not be known when
checking the program. -/
theorem Holds.noInfinite {p : Program} {d : Spec} {m : Result} (ok : Holds p d)
    (declared : d.progress = some m) (state : Nat -> String) (chunk : Nat -> Calls)
    (steps : forall i, Step d (state i) (chunk i) (state (i+1)))
    (spent : Nat -> Nat) (add : forall i, spent (i+1) = spent i + m.measure (chunk i))
    (limit : Nat) (bounded : forall i, spent i <= limit) : False := by
  let points := fun i => (limit - spent i,state i)
  have desc (i : Nat) : Earlier d m (points (i+1)) (points i) := by
    refine .intro (chunk i) (.intro (steps i) ?_)
    dsimp [points]
    have := bounded (i+1)
    have := add i
    omega
  have endChain (x : Prod Nat String) : (exists i, points i = x) -> False := by
    induction x using (ok.terminates m declared).induction with
    | h x ih =>
      rintro h
      let .intro i eq := h
      exact ih (points (i+1)) (by rw [<- eq]; exact desc i) (.intro _ rfl)
  exact endChain _ (.intro 0 rfl)

/-- At the protocol level a finite run which cannot take another
declared edge has reached its exit. A blocked system call is outside
this statement. -/
theorem Holds.maximal {p : Program} {d : Spec} {x : String} {cs : Calls} (ok : Holds p d)
    (path : Path d d.start cs x) (stop : forall calls y, Step d x calls y -> False) :
    x = d.stop := by
  let .intro _ walk := ok.live.suffix path ok.live.1
  cases walk with
  | done => rfl
  | more step _ => exact False.elim (stop _ _ step)

/-- A client can compare different histories at any common state.
No local variables, supplied offsets or choice of witness survive. -/
theorem Holds.join {p : Program} {d : Spec} (ok : Holds p d)
    {b : Balance} (declared : List.Mem b d.balances) {x : String} {a c : Calls}
    (left : Path d d.start a x) (right : Path d d.start c x) :
    b.diff (d.counts a) = b.diff (d.counts c) := by
  let .intro tail exit := ok.live.suffix left ok.live.1
  have same := (ok.balanced b declared _ (joinPath left exit)).trans
    (ok.balanced b declared _ (joinPath right exit)).symm
  simp only [Spec.counts, totals_append, Balance.add] at same
  unfold Spec.counts
  omega

/-- Every finite walk, including ones ending after a retry, can
be observed as an initial part of a complete execution. This does
not require that the particular environment ever allow completion. -/
theorem Holds.prefixes {p : Program} {d : Spec} (ok : Holds p d)
    (argv : View) (fits : argv.words.length + 1 < 2^31) {cs : Calls} {state : String}
    (prefixPath : Path d d.start cs state) :
    exists more,
      let script := d.before ++ cs ++ more ++ d.after
      EntryCase.Exact p (.mk argv script (d.status.code (cs ++ more))) script := by
  let .intro more exit := ok.live.suffix prefixPath ok.live.1
  refine .intro more ?_
  rw [List.append_assoc d.before cs more]
  exact ok.run argv _ fits (joinPath prefixPath exit)

theorem Covered.atCall {d : Spec} {src : String} {c : StreamCall} {rest : Calls}
    (pre earlier : Calls) (ok : Covered d src earlier (pre ++ c :: rest)) :
    Every (d.permitted src c.op) (Alternative d src (earlier ++ pre) c) := by
  induction pre generalizing earlier with
  | nil => simpa using ok.2.1
  | cons a xs ih => simpa using ih (earlier ++ [a]) ok.2.2

/-- At every call position inside every reachable iteration, changing
only the next answer to any permitted value admits a complete execution.
This statement preserves all prior calls, including within the edge. -/
theorem Holds.answers {p : Program} {d : Spec} (ok : Holds p d)
    (argv : View) (fits : argv.words.length + 1 < 2^31)
    {cs pre rest : Calls} {src dst : String} {c : StreamCall} {v : Value}
    (path : Path d d.start cs src) (step : Step d src (pre ++ c :: rest) dst)
    (permitted : List.Mem v (d.permitted src c.op)) :
    exists more,
      let script := d.before ++ cs ++ pre ++ [{c with result := v}] ++ more ++ d.after
      EntryCase.Exact p (.mk argv script (d.status.code (cs ++ pre ++ [{c with result := v}] ++ more))) script := by
  have all := ok.live.2.2 _ step
  have alt := Covered.atCall (c := c) (rest := rest) pre [] all v permitted
  let .intro e (.intro edge (.intro eq (.intro extra same))) := alt
  have edgeStep : Step d e.src e.calls e.dst := edge
  simp only [List.nil_append] at same
  change e.src = src at eq
  rw [eq, <- same] at edgeStep
  let .intro post exit := (ok.live.2.1 _ edge).2
  have run := ok.run argv _ fits (joinPath path (.more edgeStep exit))
  refine .intro (extra ++ post) ?_
  simpa only [List.append_assoc] using run

/-- An actual allocator or direct-output response can replace the
next reply without changing the execution prefix. No membership in
the client's list of permitted responses is assumed. -/
theorem Holds.service {p : Program} {d : Spec} (ok : Holds p d)
    (argv : View) (fits : argv.words.length + 1 < 2^31)
    {cs pre rest : Calls} {src dst : String} {c : StreamCall} {v : Value}
    {cap limit : Nat} {s : Statement.IO.Device}
    (pool : d.storage = some cap) (path : Path d d.start cs src)
    (step : Step d src (pre ++ c :: rest) dst)
    (past : Resource.Transfer limit (d.before ++ cs ++ pre) s) (reply : Pool.Reply s c v) :
    exists more,
      let script := d.before ++ cs ++ pre ++ [{c with result := v}] ++ more ++ d.after
      EntryCase.Exact p (.mk argv script (d.status.code (cs ++ pre ++ [{c with result := v}] ++ more))) script :=
  ok.answers argv fits path step
    (ok.poolSafety.replies cap pool _ step cs path pre c rest rfl limit s past v reply)

-- Only the proof of reachability uses search. Failure to find a route
-- rejects the certificate. No bound enters the universal path theorem.
private def connect (d : Spec) (goal : String) : Nat -> List String -> (x : String) ->
    Option (PLift (exists cs, Path d x cs goal))
  | fuel, seen, x =>
    if eq : x = goal then some (.up (by subst goal; exact .intro [] .done))
    else if seen.contains x then none
    else match fuel with
    | 0 => none
    | n+1 =>
      d.edges.attach.findSome? fun e => do
        if eq : e.val.src = x then
          let .up h <- connect d goal n (x :: seen) e.val.dst
          return .up (by
            subst x
            let .intro cs rest := h
            exact .intro _ (.more (s := e.val.src) (cs := e.val.calls) e.property rest))
        else none

def live (d : Spec) : Except String (PLift (Live d)) := do
  let some (.up inhabited) := connect d d.stop d.edges.length [] d.start
    | throw "loop has no complete run"
  let .up all <- checkAll (q := fun e : Edge => (exists pre, Path d d.start pre e.src) /\
      (exists post, Path d e.dst post d.stop))
    (fun e => do
      let some (.up pre) := connect d e.src d.edges.length [] d.start | throw s!"unreachable state {e.src}"
      let some (.up post) := connect d d.stop d.edges.length [] e.dst | throw s!"no exit from {e.dst}"
      return .up (.intro pre post)) d.edges
  let .up covered <- checkAll (fun e : Edge => coverage d e.src [] e.calls) d.edges
  return .up (.intro inhabited (.intro all covered))

structure Invariant where
  guard : String
  states : List (Prod String Row)
  ownership : List (Prod String Resource.Stage)
  offsets : List (Prod String (List (Prod String Int)))
  shapes : List (Prod String Pool.Shape) := []
  views : List (Prod String Pool.Windows) := []
  pending : List (Prod String ByteFlow.Debt) := []
  ranking : List String := []

def checkProgress (d : Spec) (inv : Invariant) : Except String (PLift (Progress d)) := do
  match hm : d.progress with
  | none => return .up (by intro m h; rw [hm] at h; contradiction)
  | some m =>
    let order := inv.ranking
    if order.isEmpty then throw "progress requires a rank"
    let rank := fun x => order.idxOf x
    let .up dec <- checkAll (q := fun e : Edge =>
        m.measure e.calls = 0 -> rank e.dst < rank e.src) (fun e => do
      if !order.contains e.src || !order.contains e.dst then throw "missing state in rank"
      if h : m.measure e.calls = 0 -> rank e.dst < rank e.src then return .up h
      throw s!"rank does not decrease at {e.src} to {e.dst}") d.edges
    return .up (by
      intro metric eq
      rw [hm] at eq
      cases eq
      exact progressOfRank rank dec)

def Invariant.visible (inv : Invariant) (x : String) := (inv.views.lookup x).getD []

def Invariant.heap (inv : Invariant) (x : String) := (inv.shapes.lookup x).getD []

def Invariant.offset (inv : Invariant) (state key : String) : Int :=
  (((inv.offsets.lookup state).getD []).lookup key).getD 0

def Invariant.layout (inv : Invariant) (x : String) := (inv.states.lookup x).getD []
def Invariant.atState (inv : Invariant) (x : String) := row (inv.layout x) (fun k => counter k 0)
def Invariant.stage (inv : Invariant) (x : String) := (inv.ownership.lookup x).getD .empty

variable {p : Program} {d : Spec} {inv : Invariant} {body : Stmt}

/-- The offset at a join must be independent of the path into it. -/
theorem pathBalance (b : Balance)
    (all : Every d.edges (fun e =>
      inv.offset e.src b.lhs + b.diff (d.counts e.calls) = inv.offset e.dst b.lhs))
    {src dst : String} {cs : Calls} (run : Path d src cs dst) :
    inv.offset src b.lhs + b.diff (d.counts cs) = inv.offset dst b.lhs := by
  induction run with
  | done =>
    have zeroSum (ks : List String) : Balance.sum (fun _ => 0) ks = 0 := by
      induction ks with
      | nil => rfl
      | cons _ _ ih => simp [Balance.sum,ih]
    simp [Spec.counts,totals_nil,Balance.diff,zeroSum]
  | more edge _ ih =>
    have h := all _ edge
    simp only [Spec.counts, totals_append, Balance.add, <- Int.add_assoc] at h |-
    rw [h]
    exact ih

def balance (d : Spec) (inv : Invariant) : Except String (PLift (Balanced d)) :=
  checkAll (q := fun b : Balance => forall cs, Path d d.start cs d.stop ->
      b.diff (d.counts cs) = b.gap) (fun b => do
    if init : inv.offset d.start b.lhs = 0 then
      if last : inv.offset d.stop b.lhs = b.gap then
        let .up all <- checkAll (q := fun e : Edge =>
            inv.offset e.src b.lhs + b.diff (d.counts e.calls) = inv.offset e.dst b.lhs)
          (fun e => do
            if h : inv.offset e.src b.lhs + b.diff (d.counts e.calls) = inv.offset e.dst b.lhs then
              return .up h
            throw s!"balance {b.lhs} fails on {e.src} to {e.dst}") d.edges
        return .up (by
          intro cs run
          have h := pathBalance (inv := inv) b all run
          rwa [init,Int.zero_add,last] at h)
    throw s!"balance {b.lhs} has incorrect initial or final offset") d.balances

theorem pathResource {cap : Nat}
    (all : Every d.edges (fun e => Preserves cap (inv.stage e.src) (inv.stage e.dst) e.calls))
    {src dst : String} {cs : Calls} (run : Path d src cs dst) :
    Preserves cap (inv.stage src) (inv.stage dst) cs := by
  induction run with
  | done => exact fun _ h => h
  | more edge _ ih => exact (all _ edge).thenStep ih

def lifetime (d : Spec) (inv : Invariant) : Except String (PLift (Lifetime d)) := do
  match declared : d.capacity with
  | none => return .up (by intro cap h; rw [declared] at h; contradiction)
  | some cap =>
    if size : 0 < cap /\ cap < 2^63 then
      let .up pre <- transition cap .empty (inv.stage d.start) d.before
      let .up all <- checkAll (fun e : Edge => transition cap (inv.stage e.src) (inv.stage e.dst)
        e.calls) d.edges
      let .up post <- Resource.check cap (inv.stage d.stop) (trace d.after)
      return .up (by
        intro n h cs run
        rw [declared] at h
        cases h
        have safe := (pre.thenStep (pathResource (inv := inv) all run)) _ post
        apply clean _ size.1 size.2
        simpa only [trace, List.map_append] using safe)
    throw "buffer size must be positive and below 2^63"

def FramedEdge (cap : Nat) (d : Spec) (inv : Invariant) (e : Edge) :=
  Pool.Follows cap (inv.heap e.src) e.calls (inv.heap e.dst) /\
  forall s, Statement.IO.layout s.heap = inv.heap e.src -> Available d e s

def frameEdge (cap : Nat) (d : Spec) (inv : Invariant) (rules : Helpers.Rules p) (e : Edge) :
    Except String (PLift (FramedEdge cap d inv e)) := do
  match h : d.via e with
  | none =>
    let .up ok <- Pool.check cap (inv.heap e.src) e.calls (inv.heap e.dst)
    return .up (.intro ok (by intro s _ use hit; rw [h] at hit; contradiction))
  | some batch =>
    if script : e.calls = batch.script ++ batch.after then
      let .up links <- Helpers.checkChain rules batch.inputs batch.steps
      if owns : batch.inputs.all (Pool.Fits (inv.heap e.src)) then
        if sizes : (batch.script.filter Resource.memory).all (Helpers.sized (inv.heap e.src)) then
          let mid := (batch.script.filter Resource.memory).foldl Statement.IO.updateLayout (inv.heap e.src)
          let .up last <- Pool.check cap mid batch.after (inv.heap e.dst)
          return .up (by
            refine .intro ?_ ?_
            . rw [script]
              exact (Pool.Follows.reuse (cs := batch.script) links.frame sizes owns rfl).append last
            . intro s shape u hu
              rw [h] at hu
              cases hu
              exact .intro script (.intro
                (fun i m => Pool.live shape (List.all_eq_true.mp owns i m))
                (.intro (by rw [Helpers.Fits,shape]; exact sizes) links)))
        throw "helper streamRead exceeds its allocation"
      throw s!"missing live handle for helper calls at {e.src}"
    throw s!"mismatched helper calls at {e.src}"

theorem poolPath {cap : Nat}
    (all : Every d.edges (FramedEdge cap d inv))
    {src dst : String} {cs : Calls} (run : Path d src cs dst) :
    Pool.Follows cap (inv.heap src) cs (inv.heap dst) := by
  induction run with
  | done => exact fun _ _ s h _ => .intro s (.intro (.nil _) h)
  | more edge _ ih => exact (all _ edge).1.append ih

theorem poolOutput (all : Every d.edges (fun e => OutputTrace.Valid e.calls))
    {src dst : String} {cs : Calls} (run : Path d src cs dst) :
    OutputTrace.Valid cs := by
  induction run with
  | done => exact fun _ h => nomatch h
  | more edge _ ih => exact Pool.outputAppend (all _ edge) ih

end Gnosis.Verifier.Stream.ProtocolLoop
