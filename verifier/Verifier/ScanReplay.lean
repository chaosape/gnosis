import Verifier.TransferReplay
import Verifier.ScanReads

/-! Replay every admissible scan on a live buffer, including short reads
and failure. The source script and the SL transfer path use the same
calls. The scan protocol also permits other negative error codes. -/
namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory.Channel (view)
open Statement.IO

variable {s t : Device} {id limit : Nat} {i : Input} {cs : Calls}
  {xs : List UInt8} {err : Bool}

def Canonical (i : Input) (cs : Calls) :=
  forall r, Membership.mem cs (i.reply r) -> r < 0 -> r = -1

/-- A one-byte chunking witnesses both possible terminal outcomes for
any finite input, including an empty one. -/
theorem Reads.coverCanonical (i : Input) (xs : List UInt8) (err : Bool) :
    exists cs, Reads i cs xs err /\ Canonical i cs := by
  induction xs with
  | nil =>
    cases err
    . exact .intro _ (.intro .eof (by simp [Canonical, Input.reply]))
    . exact .intro _ (.intro (.error (v := -1) (by decide)) (by simp [Canonical, Input.reply]))
  | cons b bs ih =>
    let .intro cs (.intro trace codes) := ih
    refine .intro _ (.intro (.more (bs := [b]) (by simp) i.positive trace) ?_)
    intro r hit neg
    simp only [loads, List.cons_append, List.nil_append, List.mem_cons] at hit
    rcases hit with same | same | later
    . have eq : r = 1 := by simpa [Input.reply] using same
      subst r
      contradiction
    . cases same
    . exact codes r later neg

private theorem loadPath {fd : Int32} {n : Nat} {r : Int64}
    (step : Statement.IO.Step limit s (input fd id n r) t)
    (handle : id < 2^63) (small : n < 2^63)
    (bytes : List UInt8) (off : Nat) (eq : (view id t.history).drop off = bytes) :
    Api.Path (Statement.IO.Step limit) t (loads (Int64.ofNat id) off bytes) t := by
  induction bytes generalizing off with
  | nil => exact .nil _
  | cons b bs ih =>
    have val : (view id t.history)[off]? = some b := by
      rw [<- Nat.add_zero off, <- List.getElem?_drop, eq]
      rfl
    let .intro index _ := List.getElem?_eq_some_iff.mp val
    let .intro bs' (.intro hist (.intro _ (.intro _ (.intro fit _)))) := step.read handle small
    have size : (view id t.history).length <= n := by simpa [hist, view] using fit
    exact .cons ((afterRead (v := b) (off := off) step handle small (by omega)).mpr
      (.intro rfl val)) (ih (off+1) (by rw [<- List.drop_drop, eq]; rfl))

theorem Reads.replay (trace : Reads i cs xs err) (codes : err = true -> Canonical i cs)
    (same : i.handle = Int64.ofNat id) (handle : id < 2^63) (ready : Ready s id i.capacity) :
    exists t, Api.Path (Statement.IO.Step limit) s cs t /\ Ready t id i.capacity /\
      view id t.history = [] /\ received t.history = received s.history ++ xs /\
      accepted t.history = accepted s.history := by
  induction trace generalizing s with
  | eof =>
    let .intro t (.intro step (.intro live (.intro _ log))) := ready.fill (limit := limit) handle i.small i.positive
      i.fd [] (Nat.zero_le _) (r := 0) (.inl rfl)
    simp only [Input.reply, same]
    exact .intro t (.intro (.cons step (.nil _)) (.intro live (by simp [log, view, received, accepted])))
  | @error v neg =>
    have eq := codes rfl v (.head _) neg
    subst v
    let .intro t (.intro step (.intro live (.intro _ log))) := ready.fill (limit := limit) handle i.small i.positive
      i.fd [] (Nat.zero_le _) (r := -1) (.inr (.intro rfl rfl))
    simp only [Input.reply, same]
    exact .intro t (.intro (.cons step (.nil _)) (.intro live (by simp [log, view, received, accepted])))
  | @more bs cs xs err _ fits _ ih =>
    let .intro t (.intro step (.intro live (.intro _ log))) := ready.fill (limit := limit) handle i.small i.positive
      i.fd bs fits (.inl rfl)
    have loads' := loadPath step handle i.small bs 0 (by simp [log, view])
    have tail : err = true -> Canonical i cs := fun h r hit =>
      codes h r (.tail _ (List.mem_append_right _ hit))
    let .intro u (.intro next (.intro ready' (.intro empty (.intro bytes out)))) := ih tail live
    simp only [Input.reply, same]
    refine .intro u (.intro (.cons step (joinPath loads' next)) (.intro ready' (.intro empty ?_)))
    simp [bytes, out, log, received, accepted]

private theorem allLoads (handle : id < 2^63) (bytes : List UInt8) (off : Nat)
    (size : off + bytes.length < 2^63)
    (count : ((view id s.history).drop off).length = bytes.length)
    (run : Api.Path (Statement.IO.Step limit) s
      (loads (Int64.ofNat id) off bytes ++ cs) t) :
    (view id s.history).drop off = bytes /\ Api.Path (Statement.IO.Step limit) s cs t := by
  induction bytes generalizing off with
  | nil => exact .intro (List.length_eq_zero_iff.mp count) run
  | cons b bs ih =>
    rw [List.length_cons] at count size
    cases run with
    | cons head rest =>
      have io : Statement.IO.Step limit s (byte id off b) _ := head
      have same := (io.byte handle (by omega)).1
      rw [same] at rest
      let .intro lt eq := List.getElem?_eq_some_iff.mp (io.byteValue handle (by omega))
      rw [List.length_drop] at count
      let .intro tail next := ih (off+1) (by omega) (by rw [List.length_drop]; omega) rest
      exact .intro (by rw [List.drop_eq_getElem_cons lt, tail, eq]) next

private theorem finish {v : Int64} (zero : v.toInt.toNat = 0) (same : i.handle = Int64.ofNat id)
    (handle : id < 2^63) (run : Api.Path (Statement.IO.Step limit) s [i.reply v] t) :
    view id t.history = [] /\ received t.history = received s.history ++ [] /\
      accepted t.history = accepted s.history := by
  cases run with
  | cons first last =>
    cases last
    simp only [Input.reply, same] at first
    have io : Statement.IO.Step limit s (input i.fd id i.capacity v) t := first
    have empty := List.length_eq_zero_iff.mp ((io.validLength handle i.small).trans zero)
    let .intro bs (.intro hist _) := io.read handle i.small
    have val : bs = [] := by simpa [hist, view] using empty
    exact .intro empty (by simp [hist, val, received, accepted])

theorem Reads.observed (trace : Reads i cs xs err)
    (same : i.handle = Int64.ofNat id) (handle : id < 2^63)
    (run : Api.Path (Statement.IO.Step limit) s cs t) :
    view id t.history = [] /\ received t.history = received s.history ++ xs /\
      accepted t.history = accepted s.history := by
  induction trace generalizing s with
  | eof => exact finish rfl same handle run
  | @error v neg =>
    rw [Int64.lt_iff_toInt_lt] at neg
    exact finish (Int.toNat_of_nonpos (Int.le_of_lt neg)) same handle run
  | @more bs cs xs err _ fit _ ih =>
    cases run with
    | cons first rest =>
      simp only [Input.reply, same] at first rest
      have io : Statement.IO.Step limit s (input i.fd id i.capacity (Int64.ofNat bs.length)) _ :=
        first
      have size := Nat.lt_of_le_of_lt fit i.small
      have len := io.validLength handle i.small
      rw [Int64.toInt_ofNat_of_lt size, Int.toNat_natCast] at len
      let .intro data path := allLoads handle bs 0 (by simpa using size) (by simpa using len) rest
      let .intro empty (.intro read write) := ih path
      let .intro actual (.intro log _) := io.read handle i.small
      have eq : actual = bs := by simpa [log, view] using data
      exact .intro empty (by simp [read, write, log, eq, received, accepted])

end Gnosis.Verifier.Stream.Scan
