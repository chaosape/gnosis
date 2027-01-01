import Verifier.ProtocolPool

/-! Facts about live buffers at control boundaries. The allocation limit
and the count of the latest input have different lifetimes. A fact records
the latter and requires agreement of the entire prefix with memory. -/
namespace Gnosis.Verifier.Stream.Pool
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO
open Channel (view)
open Channel.Access (Slice)
open Symbolic.Resource (memory Transfer transfer_iff)

abbrev Windows := List (Prod Nat Nat)

def Visible (s : Device) (i k : Nat) :=
  (view i s.history).length = k /\
  Memory.read s.heap {id := i} k = some (view i s.history)

def Tracks (s : Device) (ws : Windows) :=
  forall i k, Membership.mem ws (i,k) -> Visible s i k

variable {s t : Device} {i j k n off limit : Nat} {xs ys : Windows} {cs : Calls}

theorem Visible.slice (ok : Visible s i k) (room : off + n <= k) :
    Slice s i off n (((view i s.history).drop off).take n) := by
  let .intro old (.intro live (.intro size bytes)) := read_exact.mp ok.2
  refine .intro (by rw [ok.1]; exact room) (.intro rfl (read_exact.mpr
    (.intro old (.intro live (.intro (by change off + n <= old.length; omega) ?_)))))
  change (old.drop off).take n = _
  simp only [List.drop_zero] at bytes
  have part := congrArg (fun a : Memory.Bytes => (a.drop off).take n) bytes
  simp only [List.drop_take,List.take_take,Nat.min_eq_left (show n <= k - off by omega)] at part
  simpa [initialized] using part

theorem Visible.load {src : Supply} (ok : Visible s i k) (room : off < k)
    (id : i < 2^63) (index : off < 2^63) :
    exists v, (view i s.history)[off]? = some v /\ Delivered src limit s (byte i off v) s := by
  have hit : off < (view i s.history).length := by rw [ok.1]; exact room
  refine .intro _ (.intro (List.getElem?_eq_getElem hit) (.intro (.observe id index ?_) ?_))
  . have part := ok.slice (off := off) (n := 1) room
    rw [List.drop_eq_getElem_cons hit] at part
    exact part
  . intro h; cases h

theorem Visible.keep (ok : Visible s i k) (hist : view i t.history = view i s.history)
    (same : lookup t.heap i = lookup s.heap i) : Visible t i k := by
  rw [Visible,hist,Memory.read,same]
  exact ok

theorem ReadEffect.visible {fd : Int32} {r : Int64}
    (read : ReadEffect s fd i n r t) : Visible t i r.toInt.toNat := by
  let .intro bs (.intro _ (.intro log (.intro _ (.intro len (.intro _ (.intro _
    (.intro _ (.intro _ (.intro _ (.intro load _)))))))))) := read
  simp only [Visible,log,view,ite_true,<- len]
  exact .intro trivial load

def forget (ws : Windows) (i : Nat) := ws.filter (fun p => p.1 != i)

def update (ws : Windows) : StreamCall -> Windows
  | .mk .read [.i32 _,.i64 h,.i64 _] (.i64 r) =>
    (h.toInt.toNat,r.toInt.toNat) :: forget ws h.toInt.toNat
  | .mk .freeBuffer [.i64 h] .unit => forget ws h.toInt.toNat
  | _ => ws

theorem Tracks.step {c : StreamCall} (ok : Tracks s xs) (move : Statement.IO.Step limit s c t) :
    Tracks t (update xs c) := by
  cases move with
  | observe | send => exact ok
  | buffer act =>
    cases act with
    | refused => exact ok
    | alloc _ _ _ move =>
      have success := (Language.Memory.transition_iff .rfl .rfl).mp move
      simp only [Allocator.perform,Option.map_eq_some_iff] at success
      let .intro _ (.intro hit eq) := success
      unfold malloc at hit
      split at hit
      case isFalse => contradiction
      cases hit
      cases eq
      intro i k m
      have h := ok i k m
      let .intro _ (.intro live _) := read_exact.mp h.2
      exact h.keep rfl (prior _ (issued live).2)
    | free id move =>
      have success := (Language.Memory.transition_iff .rfl .rfl).mp move
      simp only [Allocator.perform, Option.map_eq_some_iff, Prod.mk.injEq, and_true,
        exists_eq_right] at success
      intro i k m
      simp only [Statement.Buffers.release,update,Int64.toInt_ofNat_of_lt id,
        Int.toNat_natCast,forget,List.mem_filter,bne_iff_ne] at m
      exact (ok i k m.1).keep rfl ((Memory.retired success).2.2 i (Ne.symm m.2))
  | @receive fd j n r h bs id small pos fits bound status store =>
    have read := effect (.receive (limit := limit) (s := s) (fd := fd) id small pos fits bound status store) id small
    intro i k m
    simp only [input,update,Int64.toInt_ofNat_of_lt id,Int.toNat_natCast,
      List.mem_cons,Prod.mk.injEq,forget,List.mem_filter,bne_iff_ne] at m
    rcases m with eq | old
    . rw [eq.1,eq.2]; exact read.visible
    . let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
        (.intro _ (.intro _ (.intro _ other)))))))))) := read
      exact (ok i k old.1).keep (by simp [view,old.2]) (other i (Ne.symm old.2))

theorem Tracks.path (ok : Tracks s xs) (run : Api.Path (Statement.IO.Step limit) s cs t) :
    Tracks t (cs.foldl update xs) := by
  induction run generalizing xs with
  | nil => exact ok
  | cons step _ ih => exact ih (ok.step step)

theorem Tracks.weaken (ok : Tracks s xs) (subset : ys.all xs.contains) : Tracks s ys :=
  fun i k m => ok i k (List.contains_iff_mem.mp (List.all_eq_true.mp subset _ m))

def InBounds (ws : Windows) (i off n : Nat) :=
  ws.any (fun p => p.1 == i && off + n <= p.2)

theorem Tracks.range (ok : Tracks s xs) (room : InBounds xs i off n) :
    exists k, Visible s i k /\ off + n <= k := by
  let .intro (j,k) (.intro m hit) := List.any_eq_true.mp room
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  rw [hit.1] at m
  exact .intro k (.intro (ok i k m) hit.2)

end Gnosis.Verifier.Stream.Pool

namespace Gnosis.Verifier.Stream.Pool
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO
open Channel.Access (Slice)
open Symbolic.Resource (memory Transfer transfer_iff)

def Sends (ws : Windows) (c : StreamCall) :=
  forall s, Tracks s ws -> forall src limit, exists t, Delivered src limit s c t

def send (ws : Windows) (c : StreamCall) : Except String (PLift (Sends ws c)) := do
  match he : c with
  | .mk .write [.i32 fd,.i64 h,.i64 start,.i64 size] (.i64 r) =>
    let i := h.toInt.toNat
    let off := start.toInt.toNat
    let n := size.toInt.toNat
    let k := r.toInt.toNat
    if valid : i < 2^63 /\ Int64.ofNat i = h /\ off < 2^63 /\ Int64.ofNat off = start /\
        n < 2^63 /\ Int64.ofNat n = size /\ 0 < n /\ InBounds ws i off n then
      if response : k <= n /\ (r = Int64.ofNat k \/ k = 0 /\ r = -1) then
        return .up (by
          intro s ok src limit
          let .intro hi (.intro ei (.intro ho (.intro eo (.intro hn (.intro en (.intro pos room)))))) := valid
          let .intro _ (.intro visible fits) := ok.range room
          rw [he,<- ei,<- eo,<- en]
          exact .intro _ (.intro (.send hi ho hn pos response.1 response.2 (visible.slice fits))
            (by intro h; cases h)))
      throw "invalid streamWrite count"
    throw "streamWrite exceeds latest readable prefix or has invalid address or size"
  | _ => throw "expected a buffered write"

/-- Every byte access and every output slice in every SL run uses the
actual history at that request. A write offers the whole slice and
commits exactly the reported prefix. -/
def AccessEffects (limit : Nat) (cs : Calls) :=
  forall t, Transfer limit cs t -> forall pre c post, cs = pre ++ c :: post ->
    memory c -> exists s u, Transfer limit pre s /\
      Api.Path (Statement.IO.Step limit) u (post.filter memory) t /\
      (forall i off v, c = byte i off v -> i < 2^63 -> off < 2^63 ->
        u = s /\ (Channel.view i s.history)[off]? = some v /\ Slice s i off 1 [v]) /\
      (forall fd i off n r, c = output fd i off n r -> i < 2^63 -> off < 2^63 -> n < 2^63 ->
        exists bs, Slice s i off n bs /\ 0 < n /\ Status r.toInt.toNat r /\
          r.toInt.toNat <= n /\ u = {s with history := .accepted fd i (bs.take r.toInt.toNat) :: s.history})

theorem accesses (limit : Nat) (cs : Calls) : AccessEffects limit cs := by
  intro t run pre c post eq mem
  have path := (transfer_iff ..).mp run
  rw [eq,List.filter_append,List.filter_cons_of_pos mem] at path
  let .intro s (.intro left right) := splitPath _ _ path
  cases right with
  | cons step rest =>
    refine .intro s (.intro _ (.intro ((transfer_iff ..).mpr left) (.intro rest (.intro ?_ ?_))))
    . intro i off v same id idx
      subst c
      have hit := step.byte id idx
      exact .intro hit.1 (.intro (step.byteValue id idx) hit.2)
    . intro fd i off n r same id idx count
      subst c
      exact step.write id idx count

theorem noLive {t : Device} (clear : (layout t.heap).all Option.isNone) :
    forall i, lookup t.heap i = none := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    rw [lookup]
    cases eq : t.heap[i]? with
    | none => rfl
    | some x =>
      have empty := List.all_eq_true.mp clear _ (List.mem_map_of_mem (List.mem_of_getElem? eq))
      cases x with
      | none => rfl
      | some => contradiction

end Gnosis.Verifier.Stream.Pool
