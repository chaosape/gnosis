import Verifier.HelperFrame

/-! Pool inputs. SL chooses any bytes that fit the reported count.
A supply can choose a different payload at each read, depending on
the whole preceding transfer log, descriptor and allocation. -/
namespace Gnosis.Verifier.Stream.Pool
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO
open Symbolic.Resource (memory Transfer transfer_iff)

structure Supply where
  bytes : List Channel.Event -> Int32 -> Nat -> Nat -> List UInt8
  size : forall log fd i n, (bytes log fd i n).length = n

def Supply.zeros : Supply :=
  .mk (fun _ _ _ n => List.replicate n 0) (by intros; simp)

def Delivered (src : Supply) (limit : Nat) (s : Device) (c : StreamCall) (t : Device) :=
  Statement.IO.Step limit s c t /\ (c.op = .read ->
    exists fd i n r, c = input fd i n r /\ i < 2^63 /\ n < 2^63 /\
      t.history = .received fd i (src.bytes s.history fd i r.toInt.toNat) :: s.history)

variable {src : Supply} {limit : Nat} {s t : Device} {cs : Calls} {c : StreamCall}

theorem plain (run : Api.Path (Delivered src limit) s cs t) :
    Api.Path (Statement.IO.Step limit) s cs t := by
  induction run with
  | nil => exact .nil _
  | cons head _ ih => exact .cons head.1 ih

theorem withoutReads (run : Api.Path (Statement.IO.Step limit) s cs t)
    (quiet : cs.all (fun c => c.op != .read)) : Api.Path (Delivered src limit) s cs t := by
  induction run with
  | nil => exact .nil _
  | cons head _ ih =>
    have h := Bool.and_eq_true_iff.mp quiet
    exact .cons (.intro head (fun eq => False.elim (bne_iff_ne.mp h.1 eq))) (ih h.2)

def Capacity (a : List (Option Nat)) (i n : Nat) :=
  0 < i /\ n <= (a[i-1]?.join).getD 0

theorem ready {a : List (Option Nat)} {i n : Nat}
    (shape : layout s.heap = a) (fits : Capacity a i n) (positive : 0 < n) : Ready s i n := by
  subst a
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ fits.1)
  | succ i =>
    have room := fits.2
    simp only [layout,Nat.add_sub_cancel,List.getElem?_map] at room
    rw [Ready]
    cases h : s.heap[i]? with
    | none => simp [h] at room; omega
    | some entry =>
      cases entry with
      | none => simp [h] at room; omega
      | some bytes =>
        refine .intro bytes (.intro ?_ ?_)
        . simp [lookup,h]
        . simpa [h] using room

theorem deliver (src : Supply) {i n : Nat} {r : Int64} (fd : Int32)
    (id : i < 2^63) (small : n < 2^63) (positive : 0 < n)
    (fits : Ready s i n) (count : r.toInt.toNat <= n) (status : Status r.toInt.toNat r) :
    exists t, Delivered src limit s (input fd i n r) t := by
  let bs := src.bytes s.history fd i r.toInt.toNat
  have len : bs.length = r.toInt.toNat := src.size ..
  let .intro t (.intro step (.intro _ (.intro _ log))) := fits.fill (limit := limit) (r := r)
    id small positive fd bs (by rw [len]; exact count) (by rw [len]; exact status)
  exact .intro t (.intro step (fun _ => .intro fd (.intro i (.intro n (.intro r
    (.intro rfl (.intro id (.intro small log))))))))

/-- At every actual read, bytes outside the reported prefix and all
other allocations remain unchanged. Zero and error transfer no bytes. -/
def ReadEffect (s : Device) (fd : Int32) (i n : Nat) (r : Int64) (t : Device) :=
  exists bs old, t.history = .received fd i bs :: s.history /\ Status bs.length r /\
    bs.length = r.toInt.toNat /\ bs.length <= n /\ 0 < n /\ n <= old.length /\
    lookup s.heap i = some old /\
    lookup t.heap i = some (splice old 0 (initialized bs)) /\
    Memory.read t.heap {id := i} bs.length = some bs /\
    forall j, Not (i = j) -> lookup t.heap j = lookup s.heap j

theorem effect {fd : Int32} {i n : Nat} {r : Int64}
    (step : Statement.IO.Step limit s (input fd i n r) t) (id : i < 2^63) (small : n < 2^63) :
    ReadEffect s fd i n r t := by
  let .intro bs (.intro log (.intro store (.intro status (.intro bound
    (.intro pos (.intro old (.intro found room))))))) := step.read id small
  let .intro data (.intro dst (.intro hit (.intro patch eq))) := write_exact.mp store
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
    (.intro back other)))))) := write_safe store
  have same : data = old := Option.some.inj (hit.symm.trans found)
  subst data
  refine .intro bs (.intro old (.intro log (.intro status
    (.intro (status.count (Nat.lt_of_le_of_lt bound small)).symm
      (.intro bound (.intro pos (.intro room (.intro found (.intro ?_ (.intro back other))))))))))
  rw [eq, Memory.update found, ((patch_iff ..).mp patch).2]

def ReadEffects (limit : Nat) (cs : Calls) :=
  forall t, Transfer limit cs t ->
  forall pre post fd i n r, cs = pre ++ input fd i n r :: post ->
    i < 2^63 -> n < 2^63 ->
    exists first last, Transfer limit pre first /\ ReadEffect first fd i n r last /\
      Api.Path (Statement.IO.Step limit) last (post.filter memory) t

theorem effects (limit : Nat) (cs : Calls) : ReadEffects limit cs := by
  intro t run pre post fd i n r eq id small
  have path := (transfer_iff ..).mp run
  rw [eq,List.filter_append,List.filter_cons_of_pos (show memory (input fd i n r) by rfl)] at path
  let .intro first (.intro left right) := splitPath _ _ path
  cases right with
  | cons step rest =>
    exact .intro first (.intro _ (.intro ((transfer_iff ..).mpr left) (.intro (effect step id small) rest)))

end Gnosis.Verifier.Stream.Pool
