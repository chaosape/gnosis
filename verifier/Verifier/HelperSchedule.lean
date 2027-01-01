import Verifier.ProtocolLoop

/-! A helper proof is uniform in the concrete identities supplied by
its callers. Service alternatives must agree already at the level of
symbolic request prefixes. -/
namespace Gnosis.Verifier.Stream.Helpers
open Gnosis.Language Symbolic

structure Branch where
  name : String
  script : Schedule
  status : Int32
  post : Slots

def world (a : Actuals) : World := {
  base := .mk [], ints := fun _ => 0, bits := fun _ => false, segment := [],
  longs := fun k => .ofNat ((a.lookup k).getD 0) }

def Slot.term : Slot -> Term
  | .fixed i => .lit (.i64 (.ofNat i))
  | .param k => .long k

inductive Input where
  | fixed (i : Int64)
  | handle (name : String)

def Input.term : Input -> Term
  | .fixed i => .lit (.i64 i)
  | .handle k => .long k

inductive Arguments where
  | unary (x : Int32)
  | binary (x y : Input)

def Arguments.left : Arguments -> Term
  | .unary x => .lit (.i32 x)
  | .binary x _ => x.term

def Arguments.right : Arguments -> Term
  | .unary _ => .lit .unit
  | .binary _ y => y.term

def Arguments.isBinary : Arguments -> Bool
  | .binary .. => true
  | _ => false

def Arguments.names : Arguments -> List String
  | .unary _ => []
  | .binary x y => [x,y].filterMap fun
    | .fixed _ => none
    | .handle k => some k

structure Contract where
  name : String
  args : Arguments
  pre : Slots
  replies : List (Prod StreamOp (List Value))
  branches : List Branch
  instances : List Actuals := []

def Contract.key (d : Contract) (a : Actuals) (b : Branch) :=
  let stem := Gnosis.Language.Tokens.qualify d.name b.name
  if a.isEmpty then stem else stem ++ "@" ++ toString (a.map Prod.snd)

def Contract.graph (d : Contract) (a : Actuals) : ProtocolLoop.Spec :=
  { before := [], start := "in", replies := d.replies, stop := "out", after := [],
    status := .constant 0, capacity := none, metrics := [], balances := [],
    edges := d.branches.map (fun b => .mk "in" (instantiate a b.script) "out") }

def events : Schedule -> Trace
  | [] => []
  | .read fd x n r :: xs => .call .read
      [.lit (.i32 fd),x.term,.lit (.i64 (.ofNat n))] (.lit (.i64 r)) :: events xs
  | .drop x :: xs => .call .freeBuffer [x.term] (.lit .unit) :: events xs
  | .service c :: xs => ProtocolLoop.trace [c] ++ events xs

theorem events_calls (a : Actuals) (ts : Schedule) (rest : Calls) :
    calls (Silent.localWorld (world a) (.mk []) rest) (events ts) = instantiate a ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | read _ x _ _ | drop x => cases x <;> exact congrArg (List.cons _) ih
    | service c =>
      rw [events,append,ProtocolLoop.literal,ih]
      rfl

def Action.reply (v : Value) : Action -> Action
  | .read fd x n r => .read fd x n (match v with | .i64 k => k | _ => r)
  | .service c => .service {c with result := v}
  | .drop x => .drop x

theorem permitted (d : Contract) (a : Actuals) (t : Action) :
    (d.graph a).permitted "in" (t.call a).op =
      (d.graph []).permitted "in" (t.call []).op := by
  cases t <;> rfl

private def alternative (d : Contract) (prior : Schedule) (t : Action) (v : Value) :
    Except String (PLift (forall a, List.Mem v ((d.graph a).permitted "in" (t.call a).op) ->
      ProtocolLoop.Alternative (d.graph a) "in" (instantiate a prior) (t.call a) v)) := do
  let test := fun b : Branch => decide (List.IsPrefix (prior ++ [t.reply v]) b.script)
  if hit : (d.branches.find? test).isSome /\ ((t.reply v).call []).result = v then
    let b := (d.branches.find? test).get hit.1
    have found : d.branches.find? test = some b := (Option.some_get hit.1).symm
    have yes := List.find?_some found
    have initial : List.IsPrefix (prior ++ [t.reply v]) b.script :=
      of_decide_eq_true yes
    return .up (by
      intro a allowed
      refine .intro (.mk "in" (instantiate a b.script) "out")
        (.intro (List.mem_map_of_mem (f := fun r : Branch =>
          ProtocolLoop.Edge.mk "in" (instantiate a r.script) "out")
          (List.mem_of_find?_eq_some found)) (.intro rfl ?_))
      have eq : (t.reply v).call a = {t.call a with result := v} := by
        cases t with
        | service => rfl
        | read =>
          have same := hit.2
          cases v <;> first | rfl | contradiction
        | drop =>
          change List.Mem v [.unit] at allowed
          cases allowed with
          | head => rfl
          | tail _ h => nomatch h
      simpa only [instantiate,List.map_append,List.map_cons,List.map_nil,eq]
        using initial.map (Action.call a))
  throw s!"uncovered reply to {(t.call []).op.signature.name} in helper {d.name}"

def coverage (d : Contract) : (prior ts : Schedule) ->
    Except String (PLift (forall a, ProtocolLoop.Covered (d.graph a) "in"
      (instantiate a prior) (instantiate a ts)))
  | _, [] => .ok (.up (fun _ => trivial))
  | prior, t :: ts => do
    let choices := (d.graph []).permitted "in" (t.call []).op
    if ok : Membership.mem choices (t.call []).result then
      let .up all <- checkAll (alternative d prior t) choices
      let .up tail <- coverage d (prior ++ [t]) ts
      return .up (by
        intro a
        have same : (t.call a).result = (t.call []).result := by cases t <;> rfl
        refine .intro ?_ (.intro ?_ ?_)
        . rw [permitted,same]
          exact ok
        . intro v allowed
          exact all v (by rw [permitted] at allowed; exact allowed) a allowed
        . simpa only [instantiate,List.map_append,List.map_cons,List.map_nil] using tail a)
    throw s!"undeclared reply to {(t.call []).op.signature.name} in helper {d.name}"

theorem output {ts : Schedule} (valid : OutputTrace.Valid (instantiate [] ts)) (a : Actuals) :
    OutputTrace.Guarantee (instantiate a ts) := by
  apply OutputTrace.Valid.guarantee
  intro c m
  let .intro t (.intro mem eq) := List.mem_map.mp m
  rw [<- eq]
  cases t with
  | drop | read => trivial
  | service x => exact valid x (List.mem_map_of_mem (f := Action.call []) mem)

end Gnosis.Verifier.Stream.Helpers
