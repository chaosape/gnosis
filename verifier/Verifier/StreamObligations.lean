import Verifier.LoopAnnotations
import Verifier.EntryAgreement

/-! The stream instance. A single annotation must cover all requests
in the contract. Exact ranks establish relative completeness, without
deciding any of the supplied invariants. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language
open Flow.Obligations (Invariants goal valid)

abbrev Contract := Nat -> Calls -> Int32 -> Prop

/-- The same contract for a different algorithm. Each admitted session
requires the exact original count, calls and status. -/
def requests (cap limit : Nat) : Contract := fun n cs code =>
  n < limit /\ exists io, Protocol.Admitted cap n cs io /\ code = status io.failed

def conditions (p : Program) (body : Stmt) (claims : Contract) (I : Invariants Instruction Point) :=
  valid (Step p) I (script body) /\
    forall n cs code, claims n cs code -> goal (Step p) I (script body)
      (.continued (initial n), cs) (.returned (.i32 code), [])

variable {p : Program} {body : Stmt} {claims : Contract} {I : Invariants Instruction Point}

theorem conditions.path (h : conditions p body claims I)
    (entry : lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body))
    {n cs code} (ok : claims n cs code) : EntryPath p n cs code :=
  .intro body (.intro entry (Flow.Obligations.sound h.1 (h.2 _ _ _ ok)))

theorem conditions.exact (claims : Contract)
    (entry : lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body))
    (scope : Fragment true body) :
    (exists I, conditions p body claims I) <->
      forall n cs code, claims n cs code -> Executes p n cs code := by
  constructor
  . intro h n cs code ok
    let .intro _ proof := h
    exact (proof.path entry ok).sound
  . intro h
    let .intro I (.intro valid eq) := Flow.Obligations.complete (Step p) (script body)
    refine .intro I (.intro valid ?_)
    intro n cs code ok
    let .intro b (.intro hit run) := (EntryPath.exact entry scope).mpr (h n cs code ok)
    rw [entry] at hit
    have same := (Function.mk.inj (Option.some.inj hit)).2.2.2
    subst b
    exact (eq ..).mpr run

theorem conditions.allReturns (h : conditions p body claims I)
    (entry : lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body))
    (scope : Fragment true body) {n cs code} (ok : claims n cs code) (fuel : Nat)
    (v : Value) (t : RuntimeState)
    (run : executeWithFuel p [.i32 (Int32.ofNat n)] {} fuel cs = (.returned v,t)) :
    v = .i32 code /\ t = {} :=
  (h.path entry ok).allReturns (.intro body (.intro entry scope)) fuel v t run

open Flow.Obligations (Table interpret check)
abbrev Annotation := Gnosis.Libraries.Control.Script Instruction -> Nat -> Point -> Point -> Prop

/-- Only the domain check is executable here. Each predicate still
needs the generated proof obligations for this exact body. -/
def annotated {B : Type} (decode : B -> Annotation) (t : Table B)
    (p : Program) (body : Stmt) (claims : Contract) :=
  check (script body) t = true /\ conditions p body claims (interpret decode t)

theorem conditions.finite :
    (exists t : Table Annotation, annotated id t p body claims) <->
    (exists I, conditions p body claims I) := by
  constructor
  . intro h
    let .intro t (.intro _ ok) := h
    exact .intro _ ok
  . intro h
    let .intro I ok := h
    let .intro t (.intro shape (.intro laws goals)) :=
      Flow.Obligations.restrict (script body) (Step p) I
    refine .intro t (.intro shape ?_)
    unfold conditions
    rw [laws, goals]
    exact ok

end Gnosis.Verifier.Stream.Copy
