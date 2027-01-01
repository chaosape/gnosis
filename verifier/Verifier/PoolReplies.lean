import Verifier.ProtocolPool
import Verifier.OutputTrace

/-! Compare the stated reply policy with the service, independently of
the edges the client chose to supply. The next handle depends on the
issued prefix, including retired positions. -/
namespace Gnosis.Verifier.Stream.Pool
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO
open Symbolic.Resource (memory)

def Basic (s : Device) (c : StreamCall) (v : Value) :=
  (exists limit t, Statement.Buffers.Step limit s.heap {c with result := v} t) \/
    ((c.op = .putByte \/ c.op = .putInt \/ c.op = .report) /\
      OutputTrace.Good {c with result := v})

def Reply (s : Device) (c : StreamCall) (v : Value) :=
  Basic s c v \/ ((c.op = .read \/ c.op = .write \/ c.op = .bufferByte) /\ exists limit t,
    Statement.IO.Step limit s {c with result := v} t)

def choices (a : Shape) : StreamOp -> List Value
  | .newBuffer => [.i64 (-1), .i64 (Int64.ofNat (a.length + 1))]
  | .freeBuffer | .report => [.unit]
  | .putByte | .putInt => [.i32 (-1), .i32 0]
  | _ => []

private theorem buffer {limit : Nat} {s : Device} {t : Heap} {e : StreamCall}
    (h : Statement.Buffers.Step limit s.heap e t) :
    List.Mem e.result (choices (layout s.heap) e.op) := by
  cases h with
  | refused | free => exact .head _
  | alloc _ _ _ move =>
    have ok := (Language.Memory.transition_iff .rfl .rfl).mp move
    simp only [Allocator.perform,Option.map_eq_some_iff] at ok
    let .intro pair (.intro success equal) := ok
    unfold malloc at success
    split at success
    case isFalse => contradiction
    cases success
    cases equal
    simp [layout,Statement.Buffers.request,choices]
    exact .tail _ (.head _)

private theorem basic {s : Device} {c : StreamCall} {v : Value} (ok : Basic s c v) :
    List.Mem v (choices (layout s.heap) c.op) := by
  rcases ok with h | h
  . let .intro _ (.intro _ run) := h
    exact buffer (s := s) run
  . let .intro kind good := h
    cases c with
    | mk op args val =>
      change op = _ \/ op = _ \/ op = _ at kind
      change OutputTrace.Good (.mk op args v) at good
      unfold OutputTrace.Good at good
      split at good
      . rename_i eq
        cases eq
        rcases good.2.2 with z | z
        . rw [z]; exact .tail _ (.head _)
        . rw [z]; exact .head _
      . rename_i eq
        cases eq
        rcases good with z | z
        . rw [z]; exact .tail _ (.head _)
        . rw [z]; exact .head _
      . rename_i eq
        cases eq
        exact .head _
      all_goals simp_all

def readSize (c : StreamCall) : Nat :=
  match c.op, c.args with
  | .read, [.i32 _,.i64 _,.i64 n] => n.toInt.toNat
  | .write, [.i32 _,.i64 _,.i64 _,.i64 n] => n.toInt.toNat
  | _, _ => 0

def byteReplies : List Value :=
  (List.range 256).map (fun k => .i64 (.ofNat k))

def counts (c : StreamCall) : List Value :=
  if c.op = .bufferByte then byteReplies
  else if c.op = .read \/ c.op = .write then
    .i64 (-1) :: (List.range (readSize c + 1)).map (fun k => .i64 (.ofNat k))
  else []

private theorem readReply {s t : Device} {limit : Nat} {e : StreamCall}
    (op : e.op = .read \/ e.op = .write \/ e.op = .bufferByte) (h : Statement.IO.Step limit s e t) :
    List.Mem e.result (counts e) := by
  cases h with
  | buffer step => cases step <;> rcases op with x | x | x <;> cases x
  | @observe i off b _ _ _ =>
    exact List.mem_map_of_mem (f := fun k => Value.i64 (.ofNat k)) (List.mem_range.mpr b.toNat_lt)
  | @send fd i off n r k bs _ _ small _ bound status _ =>
    simp [counts,output,readSize,Int64.toInt_ofNat_of_lt small]
    rcases status with eq | bad
    . rw [eq]
      exact .tail _ (List.mem_map_of_mem (f := fun k => Value.i64 (.ofNat k)) (List.mem_range.mpr (Nat.lt_succ_of_le bound)))
    . rw [bad.2]
      exact .head _
  | @receive fd i n r _ bs _ small _ _ bound status _ =>
    simp [counts,input,readSize,Int64.toInt_ofNat_of_lt small]
    rcases status with eq | bad
    . rw [eq]
      exact .tail _ (List.mem_map_of_mem (f := fun k => Value.i64 (.ofNat k)) (List.mem_range.mpr (Nat.lt_succ_of_le bound)))
    . rw [bad.2]
      exact .head _

theorem Reply.included {s : Device} {c : StreamCall} {v : Value} (ok : Reply s c v) :
    List.Mem v (choices (layout s.heap) c.op ++ counts c) := by
  apply List.mem_append.mpr
  rcases ok with first | rest
  . exact .inl (basic first)
  . let .intro op (.intro _ (.intro _ step)) := rest
    exact .inr (readReply (e := {c with result := v}) op step)

def Replies (policy : StreamOp -> List Value) (a : Shape) (cs : Calls) :=
  forall pre c tail, cs = pre ++ c :: tail -> forall s : Device,
    layout s.heap = (pre.filter memory).foldl updateLayout a ->
    forall v, Reply s c v -> List.Mem v (policy c.op)

def checkReplies (policy : StreamOp -> List Value) (a : Shape) : (cs : Calls) ->
    Except String (PLift (Replies policy a cs))
  | [] => .ok (.up (by intro pre c tail h; simp at h))
  | c :: cs => do
    -- Reject an impossible claim before constructing a range whose
    -- upper bound is an arbitrary signed word from the input.
    if (c.op == .read || c.op == .write) && readSize c + 2 > (policy c.op).length then
      throw s!"reply policy omits a {c.op.signature.name} outcome"
    if full : (choices a c.op ++ counts c).all (policy c.op).contains then
      let .up more <- checkReplies policy (if memory c then updateLayout a c else a) cs
      return .up (by
        intro pre e tail eq s shape v answer
        cases pre with
        | nil =>
          cases eq
          have m := answer.included
          rw [shape] at m
          exact List.contains_iff_mem.mp (List.all_eq_true.mp full _ m)
        | cons x xs =>
          cases eq
          apply more xs _ tail rfl s _ v answer
          simp only [List.filter_cons] at shape
          split at shape <;> simp_all only [List.foldl_cons,ite_false,ite_true,Bool.false_eq_true])
    throw s!"reply policy omits a service outcome for {c.op.signature.name}"

private instance goodDec (c : StreamCall) : Decidable (OutputTrace.Good c) := by
  unfold OutputTrace.Good
  split <;> infer_instance

def outputValid : (cs : Calls) -> Except String (PLift (OutputTrace.Valid cs))
  | [] => .ok (.up (fun _ h => nomatch h))
  | c :: cs => do
    if good : OutputTrace.Good c then
      let .up more <- outputValid cs
      return .up (by
        intro e m
        cases m with
        | head => exact good
        | tail _ h => exact more _ h)
    throw "invalid output byte or reply"

theorem outputAppend {a b : Calls} (x : OutputTrace.Valid a) (y : OutputTrace.Valid b) :
    OutputTrace.Valid (a ++ b) :=
  fun e m => (List.mem_append.mp m).elim (x e) (y e)

end Gnosis.Verifier.Stream.Pool
