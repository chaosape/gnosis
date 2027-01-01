import Verifier.ProtocolBase

namespace Gnosis.Verifier.Stream.ProtocolLoop
open Gnosis.Language Symbolic ByteFlow

def Invariant.debt (inv : Invariant) (d : Spec) (x : String) :=
  if x = d.stop then Debt.finished else (inv.pending.lookup x).getD .clear

def FlowEdge (inv : Invariant) (d : Spec) (link : Link) (e : Edge) :=
  e.calls.all link.allows /\ Rule (inv.debt d e.src) e.calls (d.status.measure e.calls) (inv.debt d e.dst)

variable {inv : Invariant} {d : Spec} {link : Link}

theorem flowPath (all : Every d.edges (FlowEdge inv d link)) {cs : Calls} {x y : String}
    (path : Path d x cs y) : cs.all link.allows /\
    Rule (inv.debt d x) cs (d.status.measure cs) (inv.debt d y) := by
  induction path with
  | done => exact .intro rfl (silent _ (cs := []) rfl)
  | more step _ ih =>
    let .intro yes rule := all _ step
    rw [List.all_append,Result.append]
    exact .intro (Bool.and_eq_true_iff.mpr (.intro yes ih.1)) (rule.append ih.2)

def flow (d : Spec) (inv : Invariant) : Except String (PLift (Conserves d)) := do
  match declared : d.link with
  | none =>
    if !inv.pending.isEmpty then throw "pending requires a byte conservation claim"
    return .up (by intro _ h; rw [declared] at h; contradiction)
  | some link =>
    if d.windows.isNone then throw "byte conservation requires windows"
    if (inv.pending.lookup d.stop).isSome then throw "pending input at exit"
    have counted : Except String (PLift (forall cs, d.status.code cs = Int32.ofNat (d.status.measure cs))) := do
      match choice : d.status with
      | .constant _ => throw "byte conservation requires a counted return status"
      | .count .. | .countAny .. => return .up (by intro cs; rw [choice]; rfl)
    let .up code <- counted
    if boundary : inv.debt d d.start = .clear /\ d.before.all quiet /\ d.after.all quiet /\
        d.before.all link.allows /\ d.after.all link.allows then
      let .up all <- checkAll (q := FlowEdge inv d link) (fun e => do
        if yes : e.calls.all link.allows then
          let .up ok <- (ByteFlow.check (inv.debt d e.src) e.calls (d.status.measure e.calls)
            (inv.debt d e.dst)).mapError (fun msg => s!"{e.src} to {e.dst}: {msg}")
          return .up (.intro yes ok)
        throw s!"unexpected service or descriptor at {e.src}") d.edges
      return .up (by
        intro l eq cs path
        rw [declared] at eq
        cases eq
        let .intro start (.intro pre (.intro post (.intro left right))) := boundary
        let .intro allowed rule := flowPath all path
        have last : inv.debt d d.stop = .finished := by simp [Invariant.debt]
        rw [start,last] at rule
        refine .intro (by simp [List.all_append,left,allowed,right]) ?_
        intro limit t run
        have whole := ((silent _ pre).append rule).append (silent _ post)
        have ok : Outcome t (d.status.measure cs) := by
          have out := whole limit {} t 0 (.intro rfl rfl) run
          simp only [Nat.zero_add,Nat.add_zero] at out
          exact out
        rw [code]
        rcases ok with success | failed
        . exact .inl (.intro (by rw [success.1]; rfl) success.2)
        . exact .inr (.intro (by rw [failed.1]; rfl) failed.2))
    throw "byte conservation must start empty and keep external calls to allocation or release"

end Gnosis.Verifier.Stream.ProtocolLoop
