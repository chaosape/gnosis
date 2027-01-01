import Verifier.SymbolicLoop
import Verifier.SymbolicEffects

/-! Compose ownership obligations across arbitrary edges, including
edge-local helper calls. The supplied layout describes the live
private buffer at each boundary. -/
namespace Gnosis.Verifier.Stream.ProtocolLoop
open Gnosis.Language Symbolic
open Symbolic.Resource

def trace (cs : Calls) : Trace :=
  cs.map fun e => .call e.op (e.args.map Term.lit) (.lit e.result)

theorem literal (w : World) (cs : Calls) : calls w (trace cs) = cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp [trace] at ih
    simp [trace,calls,ih,List.map_map,Function.comp_def,Term.val]

def Preserves (cap : Nat) (s u : Stage) (cs : Calls) :=
  forall rest, Safe cap u rest -> Safe cap s (trace cs ++ rest)

def transition (cap : Nat) (s u : Stage) : (cs : Calls) ->
    Except String (PLift (Preserves cap s u cs))
  | [] => do
    if same : s = u then return .up (by subst u; exact fun _ h => h)
    throw "buffer ownership differs at the boundary"
  | c :: cs => do
    let e := Event.call c.op (c.args.map Term.lit) (.lit c.result)
    if ok : other s e then
      let .up h <- transition cap s u cs
      return .up (fun rest final => .admitCall ok (h rest final))
    if ok : e = allocate cap (-1) then
      let .up h <- transition cap s u cs
      return .up (by
        intro rest final
        change Safe cap s (e :: _)
        rw [ok]
        exact .refuse (h rest final))
    if ok : e = allocate cap 1 /\ s = .empty then
      let .up h <- transition cap .live u cs
      return .up (by
        intro rest final
        change Safe cap s (e :: _)
        rw [ok.1,ok.2]
        exact .new (h rest final))
    if ok : e = free /\ (s = .live \/ s = .consumed) then
      let .up h <- transition cap .retired u cs
      return .up (by
        intro rest final
        change Safe cap s (e :: _)
        rw [ok.1]
        exact .drop ok.2 (h rest final))
    throw s!"invalid buffer operation {repr c}"

theorem Preserves.thenStep {cap : Nat} {s t u : Stage} {cs ds : Calls}
    (a : Preserves cap s t cs) (b : Preserves cap t u ds) :
    Preserves cap s u (cs ++ ds) := by
  intro rest h
  simp only [trace,List.map_append,List.append_assoc]
  exact a _ (b rest h)

/-- The SL projection has a run, and every such run leaves no live
allocation. The reply model is independent of the program. -/
theorem clean {cap : Nat} {cs : Calls} (h : Safe cap .empty (trace cs))
    (pos : 0 < cap) (small : cap < 2^63) (limit : Nat) (room : cap <= limit) :
    Accounted limit cs [] := by
  let w : World := {base := .mk [], ints := fun _ => 0, longs := fun _ => 0, bits := fun _ => false, segment := []}
  have seg : Segment limit cap w.segment [] := by
    refine .intro rfl (.intro ?_ ?_)
    . intro s t path
      cases path
      simp
    . intro s ready
      exact .intro s (.intro (.nil s) (.intro ready (.intro rfl (by simp))))
  have ok := h.accounted pos small room seg
  rw [literal] at ok
  simpa [data] using ok

end Gnosis.Verifier.Stream.ProtocolLoop
