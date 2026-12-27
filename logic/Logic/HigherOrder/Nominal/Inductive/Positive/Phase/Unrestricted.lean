import Logic.HigherOrder.Nominal.Inductive.Positive.Phase.FixedPoint

namespace Logic.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Structural candidates need no representing formula. In particular these
    laws do not include identity, reflection, or an induction principle. -/
def Stable (x : Valuation S N P) : Prop :=
  forall {K} (i : Slot P K), Natural (x i) /\ Closed (x i) /\ Respectful (x i)

theorem representsStable {i : Assignment S N P} {x : Valuation S N P}
    (h : Represents i x) : Stable x :=
  fun k => .intro (h k).natural (.intro (h k).closed (h k).respectful)

theorem eligibleStable {x : Valuation S N P} (h : Eligible x) : Stable x := by
  let .intro i hi := h
  intro K k
  exact .intro (hi k).natural (.intro (hi k).closed (hi k).respectful)

/-- Unlike `least`, the domain includes every structural candidate family.
    This definition does not assert agreement with primitive induction. -/
def unrestrictedLeast (f : Valuation S N P -> Valuation S N P) : Valuation S N P :=
  fun {_K} i {_G} w args g => forall x, Stable x -> PreFixed f x -> x i w args g

theorem unrestrictedInduction (f : Valuation S N P -> Valuation S N P)
    {x : Valuation S N P} (hx : Stable x) (pre : PreFixed f x) :
    Below (unrestrictedLeast f) x := fun {_K} _ {_G} _ _ _ h => h x hx pre

theorem unrestrictedStable (f : Valuation S N P -> Valuation S N P) :
    Stable (unrestrictedLeast f) := by
  intro K i
  refine .intro ?_ (.intro ?_ ?_)
  . intro G H w v a sigma legal g h x hx pre
    exact (hx i).left a sigma legal g (h x hx pre)
  . intro G w a g h x hx pre
    exact (hx i).right.left w a g
      (closeMono (unrestrictedInduction f hx pre i) w a g h)
  . intro G w a b related g h x hx pre
    exact (hx i).right.right w a b related g (h x hx pre)

theorem unrestrictedFold (f : Valuation S N P -> Valuation S N P)
    (mono : Monotone f) : PreFixed f (unrestrictedLeast f) :=
  fun {_K} i {_G} w a g h _x hx pre =>
    pre i w a g (mono (unrestrictedInduction f hx pre) i w a g h)

/-- The reverse inclusion is an order-theoretic result about arbitrary
    candidates, not reflection or identity for the old object calculus. -/
theorem unrestrictedUnfold (f : Valuation S N P -> Valuation S N P)
    (mono : Monotone f) (preserves : forall {x}, Stable x -> Stable (f x)) :
    Below (unrestrictedLeast f) (f (unrestrictedLeast f)) :=
  unrestrictedInduction f (preserves (unrestrictedStable f)) (mono (unrestrictedFold f mono))

/-- Enlarging the invariant domain decreases its intersection. Only this
    direction follows from the existing represented-candidate construction. -/
theorem unrestrictedBelowRepresented (f : Valuation S N P -> Valuation S N P) :
    Below (unrestrictedLeast f) (least f) := by
  intro K i G w a g h x hx pre
  exact h x (eligibleStable hx) pre

/-- An unrestricted least-point member yields an old cut-free proof. This is
    the conclusion half of reflection; it does not supply old assumptions. -/
theorem unrestrictedReflects (b : Family S N P)
    (f : Valuation S N P -> Valuation S N P) (mono : Monotone f)
    (preserves : forall {i x}, Represents i x -> Represents (fun j => (b j).fill i) (f x))
    {K} (i : Slot P K) : Included (unrestrictedLeast f i) (proof (definition b i)) := by
  intro G w args g member
  exact (muCandidate b f mono preserves i).reflects w args g
    (unrestrictedBelowRepresented f i w args g member)

/-- The structural candidate domain is inhabited by every old represented
    family; it is not an empty quantification introduced to obtain reflection. -/
theorem proofFamilyStable (i : Assignment S N P) :
    Stable (fun k => equalProof (i k)) :=
  representsStable (fun k => EqualityCandidate.proof (i k))

/-- A constant stable operator has an unrestricted least point equal
    to its value, in both orders, without a conservativity assumption. -/
theorem unrestrictedConstant {x : Valuation S N P} (hx : Stable x) :
    Below (unrestrictedLeast (fun _ => x)) x /\
      Below x (unrestrictedLeast (fun _ => x)) := by
  constructor
  . exact unrestrictedInduction _ hx (fun {_K} _ {_G} _ _ _ h => h)
  . intro K i G w args g member y hy pre
    exact pre i w args g member

end Logic.HigherOrder.Nominal.Inductive.Positive.Phase
