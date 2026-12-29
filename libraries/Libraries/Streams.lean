import Libraries.Api.Adequacy
import Libraries.Api.ServiceLaws

/-! The sequential descriptor protocol. One allocated buffer, borrowed
standard input and at most one acquired file at a time. File identities
are arbitrary data, including the value used to refer to stdin. A failed
close consumes the capability too. Byte counts belong to the memory API. -/
namespace Gnosis.Libraries.Streams

open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1 v2 v3 v4 v5 pack3 triple vector)

inductive State where
  | start | ready | owned (fd : Data) | failed | done

inductive Signal where
  | allocate | failure | acquire (fd : Data) | missing
  | read (fd : Data) | write | close (fd : Data) | report | release | invalid

def advance (stdin : Data) : State -> Signal -> Option State
  | .start, .allocate => some .ready
  | .start, .failure => some .failed
  | .failed, .report => some .done
  | .ready, .release => some .done
  | .ready, .acquire fd => some (.owned fd)
  | .ready, .missing | .ready, .report | .ready, .write => some .ready
  | .ready, .read fd => if fd = stdin then some .ready else none
  | .owned fd, .read other => if other = fd then some (.owned fd) else none
  | .owned fd, .close other => if other = fd then some .ready else none
  | .owned fd, .write | .owned fd, .report => some (.owned fd)
  | _, _ => none

def replay (stdin : Data) (s : State) : List Signal -> Option State
  | [] => some s
  | e :: es => (advance stdin s e).bind fun t => replay stdin t es

def state : State -> Data
  | .start => taggedCode 0 .leaf
  | .ready => taggedCode 1 .leaf
  | .owned fd => taggedCode 2 fd
  | .failed => taggedCode 3 .leaf
  | .done => taggedCode 4 .leaf

def signal : Signal -> Data
  | .allocate => taggedCode 0 .leaf
  | .failure => taggedCode 1 .leaf
  | .acquire fd => taggedCode 2 fd
  | .missing => taggedCode 3 .leaf
  | .read fd => taggedCode 4 fd
  | .write => taggedCode 5 .leaf
  | .close fd => taggedCode 6 fd
  | .report => taggedCode 7 .leaf
  | .release => taggedCode 8 .leaf
  | .invalid => taggedCode 9 .leaf

abbrev slots : Slots := [[U], [U]]
def stepSlot : Slot slots [U] := .here
def traceSlot : Slot slots [U] := .there .here

private def edge (a : State) (e : Signal) (b : State) : Body slots [U] :=
  .equal v0 (.lit (triple (state a) (signal e) (state b)))

/-- Each existential descriptor is shared by the operation and the states
where it is held. No clause releases a buffer with an outstanding file. -/
def stepBody (stdin : Data) : Body slots [U] :=
  let ready := Expr.lit (G := [U,U]) (state .ready)
  let owned := Services.event (G := [U,U]) 2 v0
  let same (a e b : Expr [U,U]) : Body slots [U] :=
    .someValue (.equal v1 (pack3 a e b))
  [.either (edge .start .allocate .ready) (edge .start .failure .failed),
   edge .failed .report .done, edge .ready .release .done,
   edge .ready .missing .ready, edge .ready .report .ready, edge .ready .write .ready,
   edge .ready (.read stdin) .ready,
   same ready (Services.event 2 v0) owned,
   same owned (Services.event 4 v0) owned,
   same owned (Services.event 6 v0) ready,
   same owned (.lit (signal .write)) owned,
   same owned (.lit (signal .report)) owned].foldr Body.either .no

def traceBody : Body slots [U] :=
  .either (.someValue (.equal v1 (pack3 v0 .leaf v0)))
    (.someValue (.someValue (.someValue (.someValue (.someValue
      (.both (.equal v5 (pack3 v4 (.fork v3 v2) v1))
        (.both (.call stepSlot (pack3 v4 v3 v0))
          (.call traceSlot (pack3 v0 v2 v1)))))))))

def theory (stdin : Data) : Program slots where
  body := fun {G} i => match G, i with
    | _, .here => stepBody stdin
    | _, .there .here => traceBody
    | _, .there (.there x) => nomatch x

private theorem tagEq (m n : Nat) : tagCode m = tagCode n <-> m = n := by
  induction m generalizing n with
  | zero => cases n <;> simp [tagCode]
  | succ m ih => cases n <;> simp [tagCode, ih]

private theorem equalTag (m n : Nat) (a b : Data) :
    taggedCode m a = taggedCode n b <-> m = n /\ a = b := by
  simp [taggedCode, tagEq]

private theorem no_rule (p : Program slots) (r : Inputs [U]) : Run p r .no <-> False := by
  constructor <;> intro h <;> cases h

set_option maxHeartbeats 2400000 in
theorem step_exact (stdin : Data) (s : State) (e : Signal) (t : Data) :
    Holds (theory stdin) stepSlot (triple (state s) (signal e) t) <->
      exists u, advance stdin s e = some u /\ t = state u := by
  change Run _ (single _) (stepBody stdin) <-> _
  simp only [stepBody, List.foldr, edge, Run.choice, Run.test, Run.existsValue,
    no_rule, Expr.getLit, Expr.get, v0, v1, pack3, Services.pair, Services.fork,
    Services.event, Services.tagTerm, Services.quote, single, Api.bind, triple,
    Data.fork.injEq]
  cases s <;> cases e <;>
    simp [signal, state, advance, taggedCode, tagEq, and_assoc] <;>
    split <;> simp_all [eq_comm]

private theorem trace_rule (stdin a es out : Data) :
    Holds (theory stdin) traceSlot (triple a es out) <->
      (es = .leaf /\ out = a) \/
      exists e rest mid, es = .fork e rest /\
        Holds (theory stdin) stepSlot (triple a e mid) /\
        Holds (theory stdin) traceSlot (triple mid rest out) := by
  change Run _ (single _) traceBody <-> _
  simp [traceBody, Run.test, Run.choice, Run.pair, Run.existsValue, Run.invoke, Expr.get,
    v0, v1, v2, v3, v4, v5, pack3, Services.pair, Services.fork, single, Api.bind, triple,
    and_assoc]

theorem trace_exact (stdin : Data) (a : State) (es : List Signal) (out : Data) :
    Holds (theory stdin) traceSlot (triple (state a) (vector signal es) out) <->
      exists b, replay stdin a es = some b /\ out = state b := by
  induction es generalizing a with
  | nil => rw [trace_rule]; simp [vector, replay]
  | cons e es ih =>
    rw [trace_rule]
    simp only [vector, Data.fork.injEq, and_assoc]
    simp [step_exact, replay, Option.bind_eq_some_iff]
    constructor
    . intro h
      let .intro mid (.intro (.intro u (.intro first eq)) rest) := h
      subst mid
      let .intro b (.intro run last) := (ih u).mp rest
      exact .intro b (.intro (.intro u (.intro first run)) last)
    . intro h
      let .intro b (.intro (.intro u (.intro first run)) last) := h
      exact .intro _ (.intro (.intro u (.intro first rfl))
        ((ih u).mpr (.intro b (.intro run last))))

def packet (s : State) (es : List Signal) (t : State) :=
  triple (state s) (vector signal es) (state t)

theorem trace_iff (stdin : Data) (a : State) (es : List Signal) (b : State) :
    Provable (theory stdin) traceSlot (packet a es b) <-> replay stdin a es = some b := by
  rw [adequate, packet, trace_exact]
  have injective (x y : State) : state x = state y <-> x = y := by
    cases x <;> cases y <;> simp [state, equalTag]
  simp [injective]

end Gnosis.Libraries.Streams
