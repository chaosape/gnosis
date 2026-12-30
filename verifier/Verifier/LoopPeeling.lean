import Verifier.LoopAssertions
import Verifier.StatementShape

/-! A reusable proof rule for an implementation which executes the
first loop iteration separately. Reconstruct the reference loop only
when both tests and both copies of the body match. Execution and
compilation keep the submitted code. -/
namespace Gnosis.Verifier.Stream.Peeling
open Gnosis.Language
open Gnosis.Libraries.Control (Script)
open Flow.Obligations (expand passes)

def branch (c : Expr) (yes no : Stmt) : Stmt :=
  match yes, no with
  | .seq a (.whileDo d b (.discard .unit)), .discard .unit =>
    if c = d /\ a = b then .whileDo c a (.discard .unit) else .ite c yes no
  | _, _ => .ite c yes no

def fold : Stmt -> Stmt
  | .bind x e t => .bind x e (fold t)
  | .local x ty e t => .local x ty e (fold t)
  | .effect e t => .effect e (fold t)
  | .seq s t => .seq (fold s) (fold t)
  | .ite c s t => branch c (fold s) (fold t)
  | .whileDo c s t => .whileDo c (fold s) t
  | s => s

private def Transfers (s t : Script Instruction) :=
  forall (p : Program) (watch : Assertion) x y,
    expand (marked p watch) s x y -> expand (marked p watch) t x y

private structure Refines (s t : Stmt) : Prop where
  steps : Transfers (script s) (script t)
  scope : forall tail, Fragment tail s -> Fragment tail t

variable {s t u : Stmt} {a b c d : Script Instruction}

private theorem same (a : Script Instruction) : Transfers a a := fun _ _ _ _ h => h

private theorem chain (l : Transfers a b) (r : Transfers c d) :
    Transfers (.seq a c) (.seq b d) := by
  intro p watch x y h
  let .intro z (.intro first rest) := h
  exact .intro z (.intro (l _ _ _ _ first) (r _ _ _ _ rest))

private theorem either (l : Transfers a b) (r : Transfers c d) :
    Transfers (.alt a c) (.alt b d) := by
  intro p watch x y h
  rcases h with first | second
  . exact .inl (l _ _ _ _ first)
  . exact .inr (r _ _ _ _ second)

private theorem many (l : Transfers a b) : Transfers (.loop a) (.loop b) := by
  intro p watch x y h
  let .intro n ok := h
  clear h
  refine Exists.intro n ?_
  induction n generalizing x with
  | zero => exact ok
  | succ n ih =>
    let .intro z (.intro head tail) := ok
    exact .intro z (.intro (l _ _ _ _ head) (ih z tail))

private theorem refl (s : Stmt) : Refines s s := .mk (same _) (fun _ h => h)

private theorem trans (l : Refines s t) (r : Refines t u) : Refines s u :=
  .mk (fun p f x y h => r.steps p f x y (l.steps p f x y h)) (fun i h => r.scope i (l.scope i h))

/-- The empty case still consumes the effects of the false test. A
nonempty run consumes its first guard once and leaves the remaining
iterations and final guard to the residual loop. -/
private theorem peel (c : Expr) (body : Stmt) :
    Refines (.whileDo c body (.discard .unit))
      (.ite c (.seq body (.whileDo c body (.discard .unit))) (.discard .unit)) := by
  constructor
  . intro p watch x y h
    let .intro z (.intro (.intro n passes) exit) := h
    cases n with
    | zero =>
      change x = z at passes
      subst x
      change Step p (.exit c (.discard .unit)) z y at exit
      cases exit with
      | exit test => exact .inr (.intro _ (.intro (Step.branch test) (Step.discard Calculates.unit.quoted)))
    | succ n =>
      let .intro m (.intro (.intro v (.intro guard first)) rest) := passes
      change marked p watch (.repeatWhile c) x v at guard
      cases guard.1 with
      | again test =>
        exact .inl (.intro _ (.intro (Step.branch test)
          (.intro m (.intro first (.intro z (.intro (.intro n rest) exit))))))
  . intro tail h
    exact .intro h.1 (.intro (.intro h.2.1 h) (by trivial))

private theorem branchProof (cond : Expr) (yes no : Stmt) :
    Refines (branch cond yes no) (.ite cond yes no) := by
  unfold branch
  split
  . split
    . rename_i eq
      rw [<- eq.1, <- eq.2]
      exact peel _ _
    . exact refl _
  . exact refl _

private theorem checked (stmt : Stmt) : Refines (fold stmt) stmt := by
  induction stmt with
  | effect _ _ ih =>
    exact .mk (chain (same _) ih.steps) (fun _ h => .intro h.1 (ih.scope _ h.2))
  | seq _ _ l r =>
    exact .mk (chain l.steps r.steps) (fun _ h => .intro (l.scope _ h.1) (r.scope _ h.2))
  | ite cond yes no l r =>
    refine trans (branchProof cond (fold yes) (fold no)) ?_
    exact .mk (either (chain (same _) l.steps) (chain (same _) r.steps))
      (fun _ h => .intro h.1 (.intro (l.scope _ h.2.1) (r.scope _ h.2.2)))
  | whileDo _ _ _ ih _ =>
    exact .mk (chain (many (chain (same _) ih.steps)) (same _))
      (fun _ h => .intro h.1 (.intro (ih.scope _ h.2.1) h.2.2))
  | _ =>
    first
    | exact refl _
    | rename_i ih
      exact .mk (chain (same _) (chain ih.steps (same _))) (fun _ h => .intro h.1 (ih.scope _ h.2))

theorem scope {tail : Bool} (h : Fragment tail (fold t)) : Fragment tail t :=
  (checked t).scope tail h

theorem transfer {p : Program} {watch : Assertion} {x y : Point}
    (h : Flow.Run (marked p watch) (script (fold t)) x y) :
    Flow.Run (marked p watch) (script t) x y :=
  Flow.Obligations.sound (Flow.Obligations.exactValid ..)
    (Flow.Obligations.generated.mpr ((checked t).steps p watch x y (Flow.Obligations.agreement.mpr h)))

/-- A proof author explicitly requests this transformation. Ordinary
bufferedCopy keeps its original strict comparison. -/
def target (peel : Bool) (body : Stmt) := if peel then fold body else body

theorem supported {tail : Bool} {peel : Bool} (h : Fragment tail (target peel t)) :
    Fragment tail t := by
  cases peel
  . exact h
  . exact scope h

theorem transferMarked {p : Program} {watch : Assertion} {x y : Point} {peel : Bool}
    (h : Flow.Run (marked p watch) (script s) x y) (eq : SameControl s (target peel t)) :
    Flow.Run (marked p watch) (script t) x y := by
  rw [<- Flow.associated, show Flow.associate (script s) = _ from eq, Flow.associated] at h
  cases peel
  . exact h
  . exact transfer (t := t) h

theorem transport {p : Program} {env cs r rest} {peel : Bool}
    (h : Runs p s env cs r rest) (eq : SameControl s (target peel t)) :
    Runs p t env cs r rest := by
  have plain : marked p (fun _ _ => True) = Step p := by
    funext i x y
    cases i <;> simp [marked]
  unfold Runs at *
  rw [<- plain] at h
  exact marked.erase (transferMarked h eq)

end Gnosis.Verifier.Stream.Peeling
