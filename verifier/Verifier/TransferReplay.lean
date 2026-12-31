import Verifier.TransferSafety

/-! Construct transfer histories for clients of a live buffer. -/
namespace Gnosis.Verifier.Stream.Statement.IO
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory

/-- Flatten the newest-first log in execution order. The original log
retains the interleaving, descriptor and handle at each operation. -/
def received : List Channel.Event -> List UInt8
  | [] => []
  | .received _ _ xs :: es => received es ++ xs
  | .accepted _ _ _ :: es => received es

def accepted : List Channel.Event -> List UInt8
  | [] => []
  | .received _ _ _ :: es => accepted es
  | .accepted _ _ xs :: es => accepted es ++ xs

theorem Status.nonpositive {k : Nat} {r : Int64} (status : Status k r)
    (small : k < 2^63) (bad : r <= 0) : Status 0 r := by
  have count := status.count small
  rw [Int64.le_iff_toInt_le] at bad
  rw [Int.toNat_of_nonpos bad] at count
  rw [count]
  exact status

def Ready (s : Device) (id cap : Nat) :=
  exists old, lookup s.heap id = some old /\ cap <= old.length

variable {s t u : Device} {id cap limit : Nat} {cs ds : Calls}

theorem joinPath {act : Device -> StreamCall -> Device -> Prop}
    (first : Api.Path act s cs t) (last : Api.Path act t ds u) : Api.Path act s (cs ++ ds) u := by
  induction first with
  | nil => exact last
  | cons a _ ih => exact .cons a (ih last)

theorem Ready.fill (ready : Ready s id cap) (handle : id < 2^63)
    (small : cap < 2^63) (pos : 0 < cap) (fd : Int32) (bs : List UInt8)
    (fits : bs.length <= cap) {r : Int64} (status : Status bs.length r) :
    exists t, Step limit s (input fd id cap r) t /\ Ready t id cap /\
      t.heap.length = s.heap.length /\ t.history = .received fd id bs :: s.history := by
  let .intro old (.intro live room) := ready
  let h := s.heap.set (id - 1) (some (splice old 0 (initialized bs)))
  have stored : Memory.write s.heap {id := id} bs = some h := by
    apply write_exact.mpr
    refine .intro old (.intro (splice old 0 (initialized bs)) (.intro live (.intro ?_ rfl)))
    exact (patch_iff ..).mpr (.intro (by simp; omega) rfl)
  let .intro src (.intro dst (.intro hit (.intro found (.intro _ (.intro size _))))) := write_safe stored
  have eq : src = old := Option.some.inj (hit.symm.trans live)
  refine .intro _ (.intro (.receive handle small pos ready fits status stored)
    (.intro (.intro dst (.intro found ?_)) (.intro (List.length_set ..) rfl)))
  rw [size, eq]
  exact room

end Gnosis.Verifier.Stream.Statement.IO
