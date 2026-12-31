import Verifier.CopyConservation

/-! A byte choice can change the contents of a buffer but cannot
change its lifetime or capacity. No other buffer is left live on a
compatible copy run, including an interrupted one. -/
namespace Gnosis.Verifier.Stream.Copy.Buffer
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory
open Statement.IO

def layout (h : Heap) := h.map (Option.map List.length)

def updateLayout (xs : List (Option Nat)) : StreamCall -> List (Option Nat)
  | .mk .newBuffer [.i64 size] (.i64 v) =>
    if v = -1 then xs else xs ++ [some size.toInt.toNat]
  | .mk .freeBuffer [.i64 id] .unit => xs.set (id.toInt.toNat - 1) none
  | _ => xs

private theorem store {h t : Heap} {p : Address} {bs : Data}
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

variable {cap n : Nat} {s t u : Device} {cs : Calls} {e : StreamCall} {r : Result}

private theorem stepLayout (step : Action cap s e t) :
    layout t.heap = updateLayout (layout s.heap) e := by
  rcases step with io | same
  . cases io with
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
  . rw [same.1]
    rcases same.2 with opening | closing | report
    . let .intro _ (.intro _ eq) := opening
      rw [eq]; rfl
    . let .intro _ (.intro _ eq) := closing
      rw [eq]; rfl
    . let .intro _ eq := report
      rw [eq]; rfl

theorem pathLayout (run : Api.Path (Action cap) s cs t) :
    layout t.heap = cs.foldl updateLayout (layout s.heap) := by
  induction run with
  | nil => rfl
  | cons action _ ih => rw [ih, stepLayout action]; rfl

theorem released (trace : Session cap n cs r) (pos : 0 < cap) (small : cap < 2^63)
    {ty : Ty} {a : Stmt} {env : EvalEnv} {z : EvalResult} {rest : Calls}
    (run : Runs cap {} t ty a env (cs ++ rest) z rest) :
    t.heap = [] \/ t.heap = [none] := by
  let .intro used (.intro eq steps) := (((agreement cap).exact ..).mp run).2
  rw [<- List.append_cancel_right eq] at steps
  let .intro u (.intro witness (.intro final _)) := replay trace pos small (fun _ => Canonical.ofPath steps)
  have same := (pathLayout steps).trans (pathLayout witness).symm
  have len : t.heap.length = u.heap.length := by simpa [layout] using congrArg List.length same
  rcases final with empty | retired
  . exact .inl (List.length_eq_zero_iff.mp (by rw [len, empty]; rfl))
  . let .intro x value := List.length_eq_one_iff.mp (show t.heap.length = 1 by rw [len, retired]; rfl)
    rw [retired, value] at same
    cases x with
    | none => exact .inr value
    | some => cases same

/-- A session witness with exactly its specified bytes, plus cleanup
and conservation for every compatible input. The universal part also
covers statements with a nonempty unused suffix. -/
structure Guarantee (p : Program) (cap n : Nat) (cs : Calls) (r : Result) : Prop where
  realizes : exists t, Checked p cap n cs r t
  allRuns : forall t ty a env z rest, Runs cap {} t ty a env (cs ++ rest) z rest ->
    (t.heap = [] \/ t.heap = [none]) /\
    (exists xs : Data, xs.length = r.pending.length /\
      accepted t.history ++ xs = received t.history) /\
    (r.failed = false -> accepted t.history = received t.history)

theorem guarantee {p : Program} {contract : Specification}
    (v : VerifiedContract p contract) (bound : n < contract.limit)
    (trace : Session contract.capacity n cs r) (codes : r.stopped = true -> Canonical cs) :
    Guarantee p contract.capacity n cs r := by
  refine .mk (v.transfers bound trace codes) ?_
  intro t ty a env z rest run
  have all := preserves trace v.safeSizes.2.1 run
  refine .intro (released trace v.safeSizes.1 v.safeSizes.2.1 run) (.intro all.1 ?_)
  exact success (v.copy bound trace) v.safeSizes.2.1 run

end Gnosis.Verifier.Stream.Copy.Buffer
