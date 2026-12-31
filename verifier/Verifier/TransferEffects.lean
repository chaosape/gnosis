import Verifier.BufferEffects
import Libraries.Memory.Transfers

/-! Typed agreement for a linked stream buffer. The FD in a request is
preserved in the transfer log. Descriptor availability is a separate
protocol. This instance allows any choice of input bytes within bounds. -/
namespace Gnosis.Verifier.Stream.Statement.IO
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Gnosis.Libraries.Memory
open Channel (Event view descriptor log)
open Channel.Access (Slice)

abbrev Device := Channel.State

def input (fd : Int32) (id n : Nat) (r : Int64) : StreamCall :=
  .mk .read [.i32 fd, .i64 (Int64.ofNat id), .i64 (Int64.ofNat n)] (.i64 r)
def byte (id off : Nat) (v : UInt8) : StreamCall :=
  .mk .bufferByte [.i64 (Int64.ofNat id), .i64 (Int64.ofNat off)] (.i64 (Int64.ofNat v.toNat))
def output (fd : Int32) (id off n : Nat) (r : Int64) : StreamCall :=
  .mk .write [.i32 fd, .i64 (Int64.ofNat id), .i64 (Int64.ofNat off), .i64 (Int64.ofNat n)] (.i64 r)

/-- A zero result transfers nothing. A failed attempt returns -1 and
also transfers nothing. The two cases have distinct source records. -/
def Status (k : Nat) (r : Int64) := r = Int64.ofNat k \/ k = 0 /\ r = -1

inductive Step (limit : Nat) : Device -> StreamCall -> Device -> Prop where
  | buffer {s : Device} {e h} : Buffers.Step limit s.heap e h ->
      Step limit s e {s with heap := h}
  | receive {s : Device} {fd i n r h} {bs : List UInt8} :
      i < 2^63 -> n < 2^63 -> 0 < n ->
      (exists old, lookup s.heap i = some old /\ n <= old.length) ->
      bs.length <= n -> Status bs.length r -> Memory.write s.heap {id := i} bs = some h ->
      Step limit s (input fd i n r) {heap := h, history := .received fd i bs :: s.history}
  | observe {s : Device} {i off v} :
      i < 2^63 -> off < 2^63 -> Slice s i off 1 [v] ->
      Step limit s (byte i off v) s
  | send {s : Device} {fd i off n r k bs} :
      i < 2^63 -> off < 2^63 -> n < 2^63 -> 0 < n -> k <= n ->
      Status k r -> Slice s i off n bs ->
      Step limit s (output fd i off n r)
        {s with history := .accepted fd i (bs.take k) :: s.history}

variable {s t : Device} {e : StreamCall} {i n k off limit : Nat} {bs : List UInt8}

theorem subrange (hit : Slice s i off n bs) (le : k <= n) :
    Slice s i off k (bs.take k) := by
  refine .intro (Nat.le_trans (Nat.add_le_add_left le _) hit.1) (.intro ?_ ?_)
  . rw [hit.2.1, List.take_take, Nat.min_eq_left le]
  . let .intro old (.intro live (.intro bound val)) := read_exact.mp hit.2.2
    apply read_exact.mpr
    refine .intro old (.intro live (.intro (Nat.le_trans (Nat.add_le_add_left le _) bound) ?_))
    have eq := congrArg (List.take k) val
    rw [List.take_take, Nat.min_eq_left le] at eq
    simpa [initialized] using eq

private theorem result {op : Data} {make : Int64 -> StreamCall}
    (same : forall r, Primitive.call (make r) = .fork op (ProgramLogic.valueCode (.i64 r)))
    (small : k < 2^63) :
    Transfers.Outcome (Primitive.call e) op (natCode k) <-> exists r, e = make r /\ Status k r := by
  have pos : Primitive.call (make (Int64.ofNat k)) =
      .fork op (taggedCode 3 (.fork .leaf (natCode k))) := by
    rw [same, ProgramLogic.valueCode, Buffers.encoded small]
  have neg : Primitive.call (make (-1)) =
      .fork op (taggedCode 3 (Scalar.signedCode (-1))) := same _
  have inj (a b : StreamCall) : Primitive.call a = Primitive.call b <-> a = b :=
    .intro Primitive.call_injective (congrArg _)
  have zero : natCode k = .leaf <-> k = 0 := by cases k <;> simp [natCode]
  rw [Transfers.Outcome, <- pos, <- neg, inj, inj, zero]
  constructor
  . intro h
    rcases h with pos | neg
    . exact .intro _ (.intro pos (.inl rfl))
    . exact .intro _ (.intro neg.2 (.inr (.intro neg.1 rfl)))
  . intro h
    let .intro r (.intro eq status) := h
    rcases status with pos | neg
    . exact .inl (by rw [eq, pos])
    . exact .inr (.intro neg.1 (by rw [eq, neg.2]))

private theorem inputCode (fd : Int32) (handle : i < 2^63) (size : n < 2^63)
    (lt : k <= n) :
    Transfers.Outcome (Primitive.call e) (Transfers.receiveOp (descriptor fd) (natCode i) (natCode n))
        (natCode k) <-> exists r, e = input fd i n r /\ Status k r := by
  apply result _ (Nat.lt_of_le_of_lt lt size)
  intro r
  simp only [Primitive.call, Primitive.request, input, ApiCode.list, ProgramLogic.valueCode,
    Buffers.encoded handle, Buffers.encoded size]
  rfl

private theorem byteCode (v : UInt8) (handle : i < 2^63) (index : off < 2^63) :
    Primitive.call e = Transfers.byteCall (natCode i) (natCode off) (natCode v.toNat) <->
      e = byte i off v := by
  have small : v.toNat < 2^63 := by have := v.toNat_lt; omega
  have same : Primitive.call (byte i off v) =
      Transfers.byteCall (natCode i) (natCode off) (natCode v.toNat) := by
    simp only [Primitive.call, Primitive.request, byte, ApiCode.list, ProgramLogic.valueCode,
      Buffers.encoded handle, Buffers.encoded index, Buffers.encoded small]
    rfl
  rw [<- same]
  exact .intro Primitive.call_injective (congrArg _)

private theorem outputCode (fd : Int32) (handle : i < 2^63) (index : off < 2^63)
    (size : n < 2^63) (lt : k <= n) :
    Transfers.Outcome (Primitive.call e)
      (Transfers.sendOp (descriptor fd) (natCode i) (natCode off) (natCode n))
        (natCode k) <-> exists r, e = output fd i off n r /\ Status k r := by
  apply result _ (Nat.lt_of_le_of_lt lt size)
  intro r
  simp only [Primitive.call, Primitive.request, output, ApiCode.list, ProgramLogic.valueCode,
    Buffers.encoded handle, Buffers.encoded index, Buffers.encoded size]
  rfl

/-- The SL clauses force every successor to decode. In particular the
input bytes must update storage and the log together. A partial output
records exactly the prefix of the range checked by the full request. -/
theorem agreement (limit : Nat) :
    Agreement (Transfers.theory limit) Transfers.stepSlot Channel.code (Step limit) where
  injective := Channel.code_inj
  transition := by
    intro s e t
    rw [Effects.packet, Transfers.exact]
    constructor
    . intro h
      rcases h with life | incoming | observed | outgoing
      . let .intro u (.intro eq action) := life
        let .intro heap (.intro val allowed) := ((Buffers.agreement limit).transition s.heap e u).mp action
        rw [val] at eq
        exact .intro {s with heap := heap} (.intro eq (.buffer allowed))
      . let .intro fd (.intro i (.intro handle (.intro n (.intro size (.intro bs more))))) := incoming
        let .intro pos (.intro fits (.intro bound (.intro status (.intro heap (.intro eq stored))))) := more
        let .intro r (.intro same result) := (inputCode fd handle size bound).mp status
        subst e
        exact .intro _ (.intro eq (.receive handle size pos fits bound result stored))
      . let .intro eq (.intro i (.intro handle (.intro off (.intro index (.intro b (.intro hit same)))))) := observed
        rw [(byteCode b handle index).mp same]
        exact .intro _ (.intro eq (.observe handle index hit))
      . let .intro fd (.intro i (.intro handle (.intro off (.intro index (.intro n (.intro size (.intro k more))))))) := outgoing
        let .intro _ (.intro pos (.intro bound (.intro status (.intro full part)))) := more
        let .intro bs hit := full
        let .intro accepted (.intro prefixHit eq) := part
        let .intro r (.intro same result) := (outputCode fd handle index size bound).mp status
        have prefixEq := prefixHit.2.1.trans (subrange hit bound).2.1.symm
        subst e accepted
        exact .intro _ (.intro eq (.send handle index size pos bound result hit))
    . intro h
      let .intro u (.intro val step) := h
      subst t
      cases step with
      | buffer action =>
        exact .inl (.intro _ (.intro rfl (((Buffers.agreement limit).transition ..).mpr
          (.intro _ (.intro rfl action)))))
      | @receive fd i n r dest bs handle size pos fits bound status stored =>
        refine .inr (.inl (.intro fd (.intro i (.intro handle (.intro n (.intro size
          (.intro bs (.intro pos (.intro fits (.intro bound (.intro ?_ (.intro dest
            (.intro rfl stored)))))))))))))
        exact (inputCode fd handle size bound).mpr (.intro _ (.intro rfl status))
      | observe handle index hit =>
        refine .inr (.inr (.inl (.intro rfl (.intro _ (.intro handle (.intro _
          (.intro index (.intro _ (.intro hit ?_)))))))))
        exact (byteCode _ handle index).mpr rfl
      | @send fd i off n r k bs handle index size pos bound status hit =>
        refine .inr (.inr (.inr (.intro fd (.intro i (.intro handle (.intro off
          (.intro index (.intro n (.intro size (.intro k (.intro (Nat.lt_of_le_of_lt bound size)
            (.intro pos (.intro bound ?_)))))))))))))
        exact .intro ((outputCode fd handle index size bound).mpr (.intro r (.intro rfl status)))
          (.intro (.intro bs hit) (.intro _ (.intro (subrange hit bound) rfl)))

def Runs (limit : Nat) (s t : Device) :=
  WithEffects (Transfers.theory limit) Transfers.stepSlot (Channel.code s) (Channel.code t)

theorem path (limit : Nat) (s t : Device)
    (ty : Ty) (a : Stmt) (env : EvalEnv) (cs : Calls) (z : EvalResult) (rest : Calls) :
    Runs limit s t ty a env cs z rest <->
    Finishes ty a env cs z rest /\
      exists used, cs = used ++ rest /\ Api.Path (Step limit) s used t :=
  (agreement limit).exact ..

end Gnosis.Verifier.Stream.Statement.IO
