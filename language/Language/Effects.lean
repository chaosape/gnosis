import Language.MemorySource
import Language.Interpreter

/-! Evaluation of the common statement tree with independent heap
and stream effects. One step executes a statement or leaves a scope.
Scalar expressions use the ordinary interpreter and its stream ABI.
Memory calls use the allocator with nominal addresses and offsets. -/
namespace Gnosis.Language.Effects
open Gnosis.Libraries.Memory Gnosis.Libraries.Memory.Allocator
open Gnosis.Language.Memory.Source (Env Datum)

inductive Event where
  | service (c : StreamCall)
  | memory (r : Record)
  deriving DecidableEq

def services (es : List Event) := es.filterMap fun e => match e with
  | .service c => some c
  | _ => none

def allocations (es : List Event) := es.filterMap fun e => match e with
  | .memory r => some r
  | _ => none

inductive Task where
  | enter (stmt : Stmt)
  | leave

/-- A suspended caller retains its locals and continuation. The heap,
service suffix and remaining allocation budget are shared across calls. -/
structure Caller where
  env : Env
  result : String
  todo : List Task

structure State where
  todo : List Task
  env : Env
  heap : Heap
  pending : List StreamCall
  budget : Nat
  stack : List Caller

def Tracks (limit : Nat) (s : State) (es : List Event) (h : Heap) (pending : List StreamCall) :=
  services es ++ pending = s.pending /\ replay limit s.heap (allocations es) = some h

structure ValueStep (limit : Nat) (s : State) where
  value : Datum
  heap : Heap
  pending : List StreamCall
  log : List Event
  budget : Nat
  valid : Tracks limit s log heap pending

/-- Removing an address from the scalar view must also hide any older
scalar of the same name. No conversion from a pointer to an integer. -/
def scalars : Env -> List (Prod String Value)
  | [] => []
  | (x,.addr _) :: rest => (scalars rest).filter fun a => a.1 != x
  | (x,.scalar v) :: rest => (x,v) :: scalars rest

def assign (x : String) (v : Datum) : Env -> Option Env
  | [] => none
  | (y,w) :: rest =>
    if x == y then some ((x,v) :: rest) else ((y,w) :: .) <$> assign x v rest

def eval (p : Program) (limit : Nat) (s : State) (e : Expr) : Except String (ValueStep limit s) := do
  if let .builtin (.memory _) _ := e then
    let some expr := Memory.Source.project e | throw "unsupported memory operands"
    let some action := Memory.Source.prepare s.env expr | throw "invalid memory operands"
    match action with
    | .pure v => return .mk v s.heap s.pending [] s.budget (.intro rfl rfl)
    | .call request decode =>
      let cost := match request with
        | .write _ bs => bs.length
        | _ => expr.cost
      if cost > s.budget then throw "memory execution budget exceeded"
      match move : perform limit s.heap request with
      | none => throw "invalid memory operation"
      | some (heap,reply) =>
        let some v := decode reply | throw "invalid memory result"
        return .mk v heap s.pending [.memory (request,reply)] (s.budget - cost)
          (.intro rfl ((replay_cons ..).mpr (.intro heap (.intro move rfl))))
  if let .var x := e then
    let some v := Memory.Source.fetch s.env x | throw s!"unbound variable {x}"
    return .mk v s.heap s.pending [] s.budget (.intro rfl rfl)
  let (value,after) := (evalExpr {} p (.mk (scalars s.env)) 1024 e).run {remainingCalls := s.pending}
  let v <- value
  let used := s.pending.take (s.pending.length - after.remainingCalls.length)
  if ok : used ++ after.remainingCalls = s.pending then
    return .mk (.scalar v) s.heap after.remainingCalls (used.map Event.service) s.budget (by
      unfold Tracks
      have logs (xs : List StreamCall) : services (xs.map Event.service) = xs /\
          allocations (xs.map Event.service) = [] := by
        induction xs <;> simp_all [services,allocations]
      rw [(logs used).1,(logs used).2]
      exact .intro ok rfl)
  throw "inconsistent stream suffix"

inductive Control where
  | next (s : State)
  | returned (v : Int64) (heap : Heap) (pending : List StreamCall)

def Control.heap : Control -> Heap
  | .next s => s.heap
  | .returned _ h _ => h

def Control.pending : Control -> List StreamCall
  | .next s => s.pending
  | .returned _ _ cs => cs

structure Change (limit : Nat) (s : State) where
  log : List Event
  next : Control
  valid : Tracks limit s log next.heap next.pending

def ValueStep.next {limit s} (r : ValueStep limit s) (env : Env) (todo : List Task) : Change limit s :=
  .mk r.log (.next (.mk todo env r.heap r.pending r.budget s.stack)) r.valid

private theorem append {limit h t u xs ys} (left : replay limit h xs = some t)
    (right : replay limit t ys = some u) : replay limit h (xs ++ ys) = some u := by
  induction xs generalizing h with
  | nil => cases left; exact right
  | cons x xs ih =>
    cases x
    let .intro mid (.intro action rest) := (replay_cons ..).mp left
    exact (replay_cons ..).mpr (.intro mid (.intro action (ih rest)))

def ValueStep.after {limit s} (r : ValueStep limit s) : State :=
  {s with heap := r.heap, pending := r.pending, budget := r.budget}

theorem arguments {limit s} (l : ValueStep limit s) (r : ValueStep limit l.after) :
    Tracks limit s (l.log ++ r.log) r.heap r.pending := by
  have eq : services (l.log ++ r.log) = services l.log ++ services r.log :=
    List.filterMap_append
  have mem : allocations (l.log ++ r.log) = allocations l.log ++ allocations r.log :=
    List.filterMap_append
  unfold Tracks
  rw [eq, mem, List.append_assoc, r.valid.1]
  exact .intro l.valid.1 (append l.valid.2 r.valid.2)

def step (p : Program) (limit : Nat) (s : State) : Except String (Change limit s) := do
  match s.todo with
  | [] => throw "no return"
  | .leave :: rest =>
    let _ :: tail := s.env | throw "missing local"
    return .mk [] (.next {s with todo := rest, env := tail}) (.intro rfl rfl)
  | .enter stmt :: rest =>
    match stmt with
    | .bind x e b | .local x _ e b =>
      let r <- eval p limit s e
      return r.next ((x,r.value) :: s.env) (.enter b :: .leave :: rest)
    | .effect e b =>
      return (<- eval p limit s e).next s.env (.enter b :: rest)
    | .assign x e =>
      let r <- eval p limit s e
      let some env := assign x r.value s.env | throw s!"unknown reference {x}"
      return r.next env rest
    | .discard e => return (<- eval p limit s e).next s.env rest
    | .seq a b => return .mk [] (.next {s with todo := .enter a :: .enter b :: rest}) (.intro rfl rfl)
    | .ite e yes no =>
      let r <- eval p limit s e
      let .scalar (.bool test) := r.value | throw "invalid conditional"
      return r.next s.env (.enter (if test then yes else no) :: rest)
    | .whileDo e b k =>
      let r <- eval p limit s e
      let .scalar (.bool test) := r.value | throw "invalid loop condition"
      return r.next s.env (if test then .enter b :: .enter stmt :: rest else .enter k :: rest)
    | .return e =>
      let r <- eval p limit s e
      match s.stack with
      | [] =>
        let .scalar (.i64 v) := r.value | throw "expected i64 result"
        return .mk r.log (.returned v r.heap r.pending) r.valid
      | caller :: stack =>
        let .scalar (.i32 _) := r.value | throw "expected i32 helper result"
        let env := (caller.result,r.value) :: caller.env
        return .mk r.log (.next {r.after with env, todo := caller.todo, stack}) r.valid
    | .invoke t a b x callee k =>
      let l <- eval p limit s a
      let r <- eval p limit l.after b
      let .scalar left := l.value | throw "invalid first argument"
      let .scalar right := r.value | throw "invalid second argument"
      let env := (t.frame left right).locals.map fun (key,v) => (key,Datum.scalar v)
      let saved := Caller.mk s.env x (.enter k :: .leave :: rest)
      return .mk (l.log ++ r.log)
        (.next {r.after with env, todo := [.enter callee], stack := saved :: s.stack})
        (arguments l r)
    | .unresolved => throw "unresolved helper"

/-- The semantic judgment has no statement step bound. A complete
execution must consume exactly the supplied replies. -/
inductive Returns (p : Program) (limit : Nat) :
    Control -> List Event -> Int64 -> Heap -> Prop where
  | done {v h} : Returns p limit (.returned v h []) [] v h
  | more {s change rest v h} : step p limit s = .ok change ->
      Returns p limit change.next rest v h -> Returns p limit (.next s) (change.log ++ rest) v h

structure Result (p : Program) (limit : Nat) (x : Control) where
  events : List Event
  value : Int64
  heap : Heap
  derivation : Returns p limit x events value heap

def run (p : Program) (limit : Nat) :
    (fuel : Nat) -> (x : Control) -> Except String (Result p limit x)
  | _, .returned v h [] => .ok (.mk [] v h .done)
  | _, .returned _ _ (_ :: _) => .error "unused stream replies"
  | 0, .next _ => .error "statement fuel exhausted"
  | n+1, .next s => do
    match move : step p limit s with
    | .error msg => throw msg
    | .ok change =>
      let result <- run p limit n change.next
      return .mk (change.log ++ result.events) result.value result.heap (.more move result.derivation)

theorem unique {p limit x es v h fs w k} (a : Returns p limit x es v h)
    (b : Returns p limit x fs w k) : es = fs /\ v = w /\ h = k := by
  induction a generalizing fs w k with
  | done => cases b; exact .intro rfl (.intro rfl rfl)
  | more step _ ih =>
    cases b with
    | more other rest =>
      cases step.symm.trans other
      let .intro eq tail := ih rest
      exact .intro (by rw [eq]) tail

/-- The same log accounts for every consumed reply and every allocator
effect, even when a loop executes an operation many times. -/
theorem Returns.trace {p limit x es v h} (r : Returns p limit x es v h) :
    services es = x.pending /\ TraceQuery limit x.heap (allocations es) h := by
  rw [trace_iff]
  induction r with
  | done => exact .intro rfl rfl
  | @more s change rest v h _ _ ih =>
    have calls : services (change.log ++ rest) = services change.log ++ services rest :=
      List.filterMap_append
    have events : allocations (change.log ++ rest) = allocations change.log ++ allocations rest :=
      List.filterMap_append
    rw [calls,events,ih.1]
    exact .intro change.valid.1 (append change.valid.2 ih.2)

theorem Returns.eventually {p limit x es v h} (r : Returns p limit x es v h) :
    exists n, forall k, n <= k -> exists result, run p limit k x = .ok result /\
      result.events = es /\ result.value = v /\ result.heap = h := by
  induction r with
  | done => exact .intro 0 (fun k _ => .intro (.mk [] _ _ .done)
      (.intro (by cases k <;> rfl) (.intro rfl (.intro rfl rfl))))
  | @more s change rest v h move _ ih =>
    let .intro n later := ih
    refine .intro (n+1) ?_
    intro k large
    cases k with
    | zero => omega
    | succ k =>
      let .intro result (.intro eq (.intro log rest)) := later k (by omega)
      refine .intro (.mk _ _ _ (.more move result.derivation)) (.intro ?_
        (.intro (congrArg (change.log ++ .) log) rest))
      rw [run]
      split
      . rename_i bad; rw [move] at bad; contradiction
      . rename_i good; cases good.symm.trans move
        simp [eq,bind,Except.bind,pure,Except.pure]

def initial (budget : Nat) (body : Stmt) (name : String) (input : Int64) (cs : List StreamCall) : Control :=
  .next (.mk [.enter body] [(name,.scalar (.i64 input))] [] cs budget [])

end Gnosis.Language.Effects
