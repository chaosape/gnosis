import Verifier.StreamObligations
import Verifier.LoopAssertions

/-! Bind assertions to the actual loop headers, after any source
transformations. Each positive rank exposes a successful test in the
entry state and a strictly smaller obligation for the remaining passes.
A false test stays in the exit instruction that follows the loop. -/
namespace Gnosis.Verifier.Stream.Copy.Guards
open Gnosis.Language
open Gnosis.Libraries.Control (Script)
open Flow.Obligations

def header : Script Instruction -> Option Expr
  | .seq (.atom (.repeatWhile c)) _ => some c
  | _ => none

def table (s : Script Instruction) : Table (Option Expr) :=
  attach s (fun a => (bodyAt s a).bind header)

def decode (p : Program) (watch : Assertion) (tag : Option Expr) : Annotation :=
  fun body n x y =>
    (forall c, tag = some c -> 0 < n -> watch c x) /\
    passes (expand (marked p watch) body) n x y

variable {p : Program} {watch : Assertion} {s : Script Instruction}
  {I : Invariants Instruction Point} {x y : Point}

private theorem entry {c : Expr} (hit : header s = some c)
    (run : expand (marked p watch) s x y) : watch c x := by
  unfold header at hit
  split at hit
  . cases hit
    let .intro _ (.intro h _) := run
    exact h.2
  . contradiction

def Aligned (p : Program) (watch : Assertion) (s : Script Instruction)
    (I : Invariants Instruction Point) :=
  forall addr body, bodyAt s addr = some body ->
    I addr body = passes (expand (marked p watch) body)

theorem alignment (p : Program) (watch : Assertion) (s : Script Instruction) :
    Aligned p watch s (interpret (decode p watch) (table s)) := by
  intro addr b hit
  have found : (table s).lookup addr = some (header b) := by
    unfold table
    rw [attach_lookup _ ((sites_iff ..).mpr (.intro b hit)), hit]
    rfl
  funext n x y
  apply propext
  constructor
  . intro h
    let .intro _ (.intro _ proof) := h
    exact proof.2
  . intro h
    refine .intro _ (.intro found (.intro ?_ h))
    intro c guard pos
    cases n with
    | zero => contradiction
    | succ n =>
      let .intro _ (.intro first _) := h
      exact entry guard first

theorem discharge (ok : Aligned p watch s I) :
    valid (Step p) I s /\
      forall u v, expand (marked p watch) s u v -> goal (Step p) I s u v := by
  induction s generalizing I with
  | atom => exact .intro trivial (fun _ _ h => marked.forget h)
  | seq _ _ l r | alt _ _ l r =>
    have left := l (I := inside .left I) (fun a b h => ok (.left :: a) b h)
    have right := r (I := inside .right I) (fun a b h => ok (.right :: a) b h)
    refine .intro (.intro left.1 right.1) ?_
    intro u v path
    first
    | let .intro m (.intro h t) := path
      exact .intro m (.intro (left.2 _ _ h) (right.2 _ _ t))
    | exact Or.imp (left.2 _ _) (right.2 _ _) path
  | loop b ih =>
    have sub := ih (I := inside .body I) (fun a t h => ok (.body :: a) t h)
    have root := ok [] b rfl
    refine .intro (.intro sub.1 ?_) ?_
    . intro n u v h
      rw [root] at h
      cases n with
      | zero => exact .inl h
      | succ n =>
        let .intro m (.intro first rest) := h
        exact .inr (.intro n (.intro m (.intro (Nat.lt_succ_self n)
          (.intro (sub.2 _ _ first) (by rw [root]; exact rest)))))
    . intro u v h
      rw [goal, root]
      exact h

theorem certify {body : Stmt} {claims : Contract}
    (run : forall n cs code, claims n cs code ->
      Flow.Run (marked p watch) (script body) (.continued (initial n), cs) (.returned (.i32 code), [])) :
    annotated (decode p watch) (table (script body)) p body claims := by
  have proof := discharge (alignment p watch (script body))
  exact .intro (attach_checked ..) (.intro proof.1
    (fun n cs code h => proof.2 _ _ (agreement.mpr (run n cs code h))))

end Gnosis.Verifier.Stream.Copy.Guards
