import Libraries.Api.Adequacy

/-! Resource ownership for API calls. A transition carries a local piece
of state and an unchanged frame. It is a labeled relation, never a rule
converting an SL proof of the old state into one of the new state. -/

namespace Gnosis.Libraries.Api

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries.Object

def token (n : Nat) : Formula signature [] [] [] :=
  .fixed (.atom { name := n, arity := 0, domain := fun j => nomatch j }
    (fun j => nomatch j))

namespace World

variable (W : World)

/-- A ground call paired with two exact claims. A single resource split
must support both claims. The call contributes no extra resources. -/
theorem withClaims {R : Slots} (p : Program R) (i : Slot R [U]) (d : Data)
    (a b : Nat) (r : W.pcm.Resource) :
    W.denotes (.tensor (Source.call p.equations i (unarySubstitution (Object.quote d)))
      (.tensor (token a) (token b))) r <->
      Holds p i d /\ W.pcm.Join (W.claim a) (W.claim b) r := by
  change W.pcm.star (W.denotes (Source.call p.equations i
    (unarySubstitution (Object.quote d))))
    (W.pcm.star (fun x => x = W.claim a) (fun y => y = W.claim b)) r <-> _
  constructor
  . intro h
    let .intro x (.intro y (.intro j (.intro call
      (.intro u (.intro v (.intro k (.intro eq1 eq2))))))) := h
    have facts := (W.meaning p i d x).mp call
    rw [facts.1] at j
    rw [(W.pcm.leftId _ _).mp j, <- eq1, <- eq2]
    exact .intro facts.2 k
  . intro h
    exact W.pcm.starIntro ((W.pcm.leftId _ _).mpr rfl)
      ((W.meaning p i d _).mpr (.intro rfl h.1)) (W.pcm.starIntro h.2 rfl rfl)

theorem tokenConsequence {mode : Logic.Mode} {n : Nat} {a : Formula signature [] [] []}
    (h : Derives mode .empty [token n] a) : W.denotes a (W.claim n) :=
  PredicateWorld.Binding.Quantified.soundness h W.model W.emptyValuation
    ObjectModel.objectEnvironment trivial _ (W.pcm.starIntro
      (W.pcm.comm ((W.pcm.leftId _ _).mpr rfl)) rfl rfl)

end World

/-- Exclusive ownership of keys. Handles can alias, but two exclusive
claims on a key conflict even when both assert the same value. -/
abbrev Store (K V : Type) := K -> Option V

namespace Store

variable {K V : Type}

def Join (x y z : Store K V) : Prop :=
  forall k, (x k = none \/ y k = none) /\ z k = (x k).or (y k)

def pcm (K V : Type) : Logic.PartialModel where
  Resource := Store K V
  unit := fun _ => none
  Join := Join
  unique := by
    intro x y r s h g
    funext k
    exact (h k).2.trans (g k).2.symm
  leftId := by
    intro x r
    simp [Join, funext_iff]
  comm := by
    intro x y r h k
    refine .intro (h k).1.symm ?_
    rw [(h k).2]
    cases (h k).1 with
    | inl eq => rw [eq]; cases y k <;> rfl
    | inr eq => rw [eq]; cases x k <;> rfl
  reassoc := by
    intro x y z xy r j g
    refine .intro (fun k => (y k).or (z k)) (.intro ?_ ?_)
    . intro k
      have other := (g k).1
      rw [(j k).2] at other
      cases hx : x k <;> cases hy : y k <;> simp_all [Option.or]
    . intro k
      have other := (g k).1
      rw [(j k).2] at other
      have first := (j k).1
      rw [(g k).2, (j k).2]
      cases hx : x k <;> cases hy : y k <;> simp_all [Option.or]
  val := fun _ _ => False

theorem exclusive {x y z : Store K V} {k : K} {v w : V}
    (hx : x k = some v) (hy : y k = some w) : Not (Join x y z) := by
  intro h
  have clash := (h k).1
  simp [hx, hy] at clash

def world (x : Store K V) : World where
  pcm := pcm K V
  claim := fun _ => x

theorem noCopy {x : Store K V} {k : K} {v : V} (present : x k = some v)
    (mode : Logic.Mode) (n : Nat) :
    Not (Derives mode .empty [token n] (.tensor (token n) (token n))) := by
  intro h
  have pair := (world x).tokenConsequence h
  change (pcm K V).star (fun y => y = x) (fun y => y = x) x at pair
  let .intro a (.intro b (.intro j (.intro ha hb))) := pair
  subst a b
  exact exclusive present present j

theorem noDiscard {x : Store K V} {k : K} {v : V} (present : x k = some v)
    (mode : Logic.Mode) (n : Nat) :
    Not (Derives mode .empty [token n] (.fixed .one)) := by
  intro h
  have gone := (world x).tokenConsequence h
  change x = fun _ => none at gone
  rw [gone] at present
  cases present

end Store

end Gnosis.Libraries.Api
