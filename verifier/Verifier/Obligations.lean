import Verifier.Control

/-! Generate branch and loop obligations from a control script. An
annotation for a loop relates its entry to the chosen exit at a natural
rank. Unrolling must decrease the rank. The body can itself have loops.
These are Lean proof obligations over the supplied atomic step relation. -/
namespace Gnosis.Verifier.Flow.Obligations
open Gnosis.Libraries.Control (Script)

/-- Root-to-node address in the original control tree. Sequence and
choice distinguish their children, and a loop has one body. -/
inductive Direction where
  | left | right | body
  deriving DecidableEq

abbrev Address := List Direction
abbrev Invariants (A X : Type) := Address -> Script A -> Nat -> X -> X -> Prop

def inside {A X : Type} (dir : Direction) (I : Invariants A X) : Invariants A X :=
  fun addr => I (dir :: addr)
variable {A X : Type}

def goal (step : A -> X -> X -> Prop) (I : Invariants A X) : Script A -> X -> X -> Prop
  | .atom op, x, y => step op x y
  | .seq l r, x, y =>
    exists m, goal step (inside .left I) l x m /\ goal step (inside .right I) r m y
  | .alt l r, x, y => goal step (inside .left I) l x y \/ goal step (inside .right I) r x y
  | .loop body, x, y => exists n, I [] body n x y

def valid (step : A -> X -> X -> Prop) (I : Invariants A X) : Script A -> Prop
  | .atom _ => True
  | .seq l r | .alt l r => valid step (inside .left I) l /\ valid step (inside .right I) r
  | .loop body => valid step (inside .body I) body /\ forall n x y, I [] body n x y ->
      x = y \/ exists m z, m < n /\ goal step (inside .body I) body x z /\ I [] body m z y

variable {step : A -> X -> X -> Prop} {I : Invariants A X} {s : Script A} {x y : X}

theorem sound (ok : valid step I s) (h : goal step I s x y) : Run step s x y := by
  induction s generalizing I x y with
  | atom => exact atom.mpr h
  | seq _ _ l r =>
    let .intro z (.intro a b) := h
    exact seq.mpr (.intro z (.intro (l ok.1 a) (r ok.2 b)))
  | alt _ _ l r =>
    rcases h with a | b
    . exact alt.mpr (.inl (l ok.1 a))
    . exact alt.mpr (.inr (r ok.2 b))
  | loop body ih =>
    let .intro n hn := h
    clear h
    induction n using Nat.strongRecOn generalizing x with
    | ind n rec =>
      rcases ok.2 n x y hn with eq | next
      . subst x; exact done
      let .intro m (.intro z (.intro lt (.intro one rest))) := next
      exact more (ih ok.1 one) (rec m lt rest)

/-- Finite iteration with the exact number of passes. Provides one
complete annotation shared across all inputs, without a fuel bound. -/
def passes (r : X -> X -> Prop) : Nat -> X -> X -> Prop
  | 0, x, y => x = y
  | n+1, x, y => exists z, r x z /\ passes r n z y

def expand (step : A -> X -> X -> Prop) : Script A -> X -> X -> Prop
  | .atom op, x, y => step op x y
  | .seq l r, x, y => exists z, expand step l x z /\ expand step r z y
  | .alt l r, x, y => expand step l x y \/ expand step r x y
  | .loop b, x, y => exists n, passes (expand step b) n x y

def exactRanks (step : A -> X -> X -> Prop) : Invariants A X :=
  fun _ body => passes (expand step body)

theorem generated : goal step (exactRanks step) s x y <-> expand step s x y := by
  induction s generalizing x y with
  | seq _ _ l r | alt _ _ l r =>
    have eq (dir : Direction) : inside dir (exactRanks step) = exactRanks step := rfl
    simp only [goal, expand, eq, l, r]
  | atom | loop => rfl

theorem exactValid (step : A -> X -> X -> Prop) (s : Script A) :
    valid step (exactRanks step) s := by
  induction s with
  | atom => trivial
  | seq _ _ l r | alt _ _ l r => exact .intro l r
  | loop body ih =>
    refine .intro ih ?_
    intro n x y h
    cases n with
    | zero => exact .inl h
    | succ n =>
      let .intro z (.intro first rest) := h
      exact .inr (.intro n (.intro z (.intro (Nat.lt_succ_self n)
        (.intro (generated.mpr first) rest))))

theorem agreement : expand step s x y <-> Run step s x y := by
  refine .intro (fun h => sound (exactValid ..) (generated.mpr h)) ?_
  intro h
  induction s generalizing x y with
  | atom => exact (atom (step := step)).mp h
  | seq _ _ l r =>
    let .intro z (.intro a b) := seq.mp h
    exact .intro z (.intro (l a) (r b))
  | alt _ _ l r =>
    rcases alt.mp h with a | b
    . exact .inl (l a)
    . exact .inr (r b)
  | loop body ih =>
    refine loopInduction (fun u v => exists n, passes (expand step body) n u v)
      (fun _ => .intro 0 rfl) ?_ h
    intro u v w first tail
    let .intro n rest := tail
    exact .intro (n+1) (.intro v (.intro (ih first) rest))

theorem complete (step : A -> X -> X -> Prop) (s : Script A) :
    exists I, valid step I s /\ forall x y, goal step I s x y <-> Run step s x y :=
  .intro (exactRanks step) (.intro (exactValid ..) (fun _ _ => generated.trans agreement))

end Gnosis.Verifier.Flow.Obligations
