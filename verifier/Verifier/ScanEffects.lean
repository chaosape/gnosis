import Verifier.ScanReplay
import Verifier.SymbolicEffects

namespace Gnosis.Verifier.Stream.Scan
open Statement.IO Symbolic.Resource

private theorem loads_preserve (id : Int64) (off : Nat) (xs : List UInt8)
    (g : List (Option Nat)) :
    (loads id off xs).filter memory = loads id off xs /\
    (loads id off xs).foldl updateLayout g = g := by
  induction xs generalizing off with
  | nil => exact .intro rfl rfl
  | cons b bs ih =>
    simp only [loads, List.filter_cons, List.foldl_cons, updateLayout, ih (off+1)]
    exact .intro rfl trivial

variable {cs : Calls} {xs : List UInt8} {err : Bool} {i : Input}

theorem Reads.preserve (run : Reads i cs xs err) (g : List (Option Nat)) :
    cs.filter memory = cs /\ cs.foldl updateLayout g = g := by
  induction run with
  | eof | error => exact .intro rfl rfl
  | @more bs cs _ _ _ _ _ ih =>
    have stable := loads_preserve i.handle 0 bs g
    simp only [List.filter_cons, List.filter_append, List.foldl_cons, List.foldl_append,
      Input.reply, updateLayout, stable, ih]
    exact .intro rfl trivial

theorem Reads.segment (run : Reads i cs xs err) (same : i.handle = 1)
    (codes : err = true -> Canonical i cs) (limit : Nat) :
    Segment limit i.capacity cs xs := by
  refine .intro (run.preserve []).1 (.intro ?_ ?_)
  . exact fun _ _ path => (run.observed (id := 1) same (by decide) path).2.1
  intro s ready
  let .intro t (.intro steps (.intro live (.intro _ (.intro log _)))) :=
    run.replay (limit := limit) (id := 1) codes same (by decide) ready
  have eq := pathLayout steps
  rw [(run.preserve _).2] at eq
  exact .intro t (.intro steps (.intro live
    (.intro (by simpa [layout] using congrArg List.length eq) log)))

end Gnosis.Verifier.Stream.Scan
