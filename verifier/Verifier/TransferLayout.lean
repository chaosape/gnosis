import Verifier.TransferReplay

/-! Buffer layout is determined by the calls, even when the service
can choose different contents for the same read. -/
namespace Gnosis.Verifier.Stream.Statement.IO
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory

def layout (h : Heap) := h.map (Option.map List.length)

def updateLayout (xs : List (Option Nat)) : StreamCall -> List (Option Nat)
  | .mk .newBuffer [.i64 size] (.i64 v) =>
    if v = -1 then xs else xs ++ [some size.toInt.toNat]
  | .mk .freeBuffer [.i64 id] .unit => xs.set (id.toInt.toNat - 1) none
  | _ => xs

private theorem store {h t : Heap} {p : Address} {bs : List UInt8}
    (ok : Memory.write h p bs = some t) : layout t = layout h := by
  let .intro src (.intro dst (.intro live (.intro patch eq))) := write_exact.mp ok
  have size := (write_bounds (write_iff.mpr patch)).2
  subst t
  rw [layout, layout, List.map_set, Option.map_some, size]
  have cell : (layout h)[p.id - 1]? = some (some src.length) := by
    rw [layout, List.getElem?_map]
    cases d : p.id with
    | zero => rw [d] at live; cases live
    | succ j =>
      rw [d, lookup] at live
      simp only [Nat.add_sub_cancel]
      cases entry : h[j]? with
      | none => rw [entry] at live; cases live
      | some x =>
        rw [entry] at live
        change x = some src at live
        rw [live]
        rfl
  let .intro bound value := List.getElem?_eq_some_iff.mp cell
  rw [<- value]
  exact List.set_getElem_self bound

variable {cap : Nat} {s t : Device} {cs : Calls} {e : StreamCall}

theorem stepLayout (io : Step cap s e t) :
    layout t.heap = updateLayout (layout s.heap) e := by
  cases io with
  | receive _ _ _ _ _ _ ok => exact store ok
  | observe | send => rfl
  | buffer op =>
    cases op with
    | refused => simp [updateLayout, Statement.Buffers.request]
    | @alloc _ _ size id small handle _ move =>
      have ok := (Language.Memory.transition_iff .rfl .rfl).mp move
      have pos : Not (Int64.ofNat id = -1) := by
        intro eq
        have val := congrArg Int64.toInt eq
        rw [Int64.toInt_ofNat_of_lt handle] at val
        change (_ : Int) = -1 at val
        omega
      simp only [Allocator.perform, Option.map_eq_some_iff] at ok
      let .intro pair (.intro eq same) := ok
      unfold malloc at eq
      split at eq
      case isFalse => cases eq
      cases eq
      cases same
      simp only [Statement.Buffers.request, updateLayout, pos, ite_false]
      simp [layout, issue, Int64.toInt_ofNat_of_lt small]
    | free handle move =>
      have ok := (Language.Memory.transition_iff .rfl .rfl).mp move
      simp only [Allocator.perform, Option.map_eq_some_iff, Prod.mk.injEq, and_true,
        exists_eq_right] at ok
      simp [layout, (free_exact.mp ok).2.2, Statement.Buffers.release, updateLayout,
        Int64.toInt_ofNat_of_lt handle]

theorem pathLayout (run : Api.Path (Step cap) s cs t) :
    layout t.heap = cs.foldl updateLayout (layout s.heap) := by
  induction run with
  | nil => rfl
  | cons action _ ih => rw [ih, stepLayout action]; rfl

theorem clean {u : Device} (run : Api.Path (Step cap) s cs t)
    (other : Api.Path (Step cap) s cs u) (done : t.heap = [] \/ t.heap = [none]) :
    u.heap = [] \/ u.heap = [none] := by
  have same := (pathLayout other).trans (pathLayout run).symm
  have len : u.heap.length = t.heap.length := by simpa [layout] using congrArg List.length same
  rcases done with empty | retired
  . exact .inl (List.length_eq_zero_iff.mp (by rw [len, empty]; rfl))
  . let .intro x value := List.length_eq_one_iff.mp (show u.heap.length = 1 by rw [len, retired]; rfl)
    rw [retired, value] at same
    cases x with
    | none => exact .inr value
    | some => cases same

end Gnosis.Verifier.Stream.Statement.IO
