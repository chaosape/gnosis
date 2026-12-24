import Lucifer.Semantics.Partial

/-! Predicate semantics with explicit discardability. The underlying partial
    monoid still determines splitting, independently of what can be discarded. -/
namespace Lucifer
open Formula

/-- Discardable resources contain the unit and are closed under defined joins.
    Atomic predicates must tolerate the addition of discardable resources. -/
structure ResourceModel where
  pcm : PartialModel
  discard : pcm.Pred
  empty : discard pcm.unit
  combine : forall {x y r}, pcm.Join x y r -> discard x -> discard y -> discard r
  extend : forall {i x y r}, pcm.Join x y r -> discard x -> pcm.val i y -> pcm.val i r

namespace ResourceModel
variable (M : ResourceModel)

def Stable (P : M.pcm.Pred) : Prop :=
  forall {x y r}, M.pcm.Join x y r -> M.discard x -> P y -> P r

/-- Each split must leave the same property on both parts, so that either
    part can itself be split again. -/
structure Persistent (P : M.pcm.Pred) : Prop where
  stable : M.Stable P
  drop : forall {r}, P r -> M.discard r
  copy : forall {r}, P r -> M.pcm.star P P r

/-- Union of all persistent predicates contained in P. -/
def bang (P : M.pcm.Pred) : M.pcm.Pred :=
  fun r => Exists fun Q : M.pcm.Pred =>
    M.Persistent Q /\ (forall s, Q s -> P s) /\ Q r

theorem derelict {P : M.pcm.Pred} {r} (h : M.bang P r) : P r := by
  let .intro Q (.intro _ (.intro sub hr)) := h
  exact sub r hr

theorem bangPersistent (P : M.pcm.Pred) : M.Persistent (M.bang P) where
  stable := by
    intro x y r j dx h
    let .intro Q (.intro q (.intro sub hy)) := h
    exact .intro Q (.intro q (.intro sub (q.stable j dx hy)))
  drop := by
    intro r h
    let .intro Q (.intro q (.intro _ hr)) := h
    exact q.drop hr
  copy := by
    intro r h
    let .intro Q (.intro q (.intro sub hr)) := h
    apply M.pcm.starCases (q.copy hr)
    intro x y j hx hy
    exact M.pcm.starIntro j (.intro Q (.intro q (.intro sub hx)))
      (.intro Q (.intro q (.intro sub hy)))

theorem bangGreatest {P Q : M.pcm.Pred} (q : M.Persistent Q) (sub : forall s, Q s -> P s) :
    forall r, Q r -> M.bang P r :=
  fun _ h => .intro Q (.intro q (.intro sub h))

theorem stableStar {P Q : M.pcm.Pred} (p : M.Stable P) : M.Stable (M.pcm.star P Q) := by
  intro d xy r k hd h
  apply M.pcm.starCases h
  intro x y j hx hy
  let .intro dx (.intro a b) := M.pcm.reassocLeft j k
  exact M.pcm.starIntro b (p a hd hx) hy

theorem stableWand {P Q : M.pcm.Pred} (q : M.Stable Q) : M.Stable (M.pcm.wand P Q) := by
  intro d y r j hd hy x s k hx
  let .intro xy (.intro a b) := M.pcm.reassoc j (M.pcm.comm k)
  exact q b hd (hy x xy (M.pcm.comm a) hx)

theorem discardPersistent : M.Persistent M.discard where
  stable := fun j => M.combine j
  drop := fun h => h
  copy := fun {r} h => M.pcm.starIntro ((M.pcm.leftId r r).mpr rfl) M.empty h

theorem persistentStar {P Q : M.pcm.Pred} (p : M.Persistent P) (q : M.Persistent Q) :
    M.Persistent (M.pcm.star P Q) where
  stable := M.stableStar p.stable
  drop := by
    intro r h
    exact M.pcm.starCases h (fun _ _ j hx hy => M.combine j (p.drop hx) (q.drop hy))
  copy := by
    intro r h
    -- Split each factor and then exchange the middle pair.
    rw [M.pcm.star_assoc P Q, <- M.pcm.star_assoc Q P, M.pcm.star_comm Q P,
        M.pcm.star_assoc P Q, <- M.pcm.star_assoc P P]
    apply M.pcm.starCases h
    exact fun _ _ j hx hy => M.pcm.starIntro j (p.copy hx) (q.copy hy)

def interp : Formula -> M.pcm.Pred
  | atom n => M.pcm.val n
  | one => M.discard
  | A ** B => M.pcm.star (interp A) (interp B)
  | A -o B => M.pcm.wand (interp A) (interp B)
  | A & B => fun r => interp A r /\ interp B r
  | plus A B => fun r => interp A r \/ interp B r
  | top => fun _ => True
  | zero => fun _ => False
  | Formula.bang A => M.bang (interp A)

def context : Context -> M.pcm.Pred
  | [] => M.discard
  | A :: G => M.pcm.star (M.interp A) (context G)

def Valid (G : Context) (C : Formula) : Prop :=
  forall r, M.context G r -> M.interp C r

theorem stableInterp (A : Formula) : M.Stable (M.interp A) := by
  induction A with
  | atom => exact fun j => M.extend j
  | one => exact M.discardPersistent.stable
  | tensor _ _ p _ => exact M.stableStar p
  | lolli _ _ _ q => exact M.stableWand q
  | conj _ _ p q => exact fun j hd h => And.intro (p j hd (And.left h)) (q j hd (And.right h))
  | plus _ _ p q =>
    intro x y r j hd h
    cases h with
    | inl a => exact Or.inl (p j hd a)
    | inr b => exact Or.inr (q j hd b)
  | top => exact fun _ _ _ => True.intro
  | zero => exact fun _ _ h => False.elim h
  | bang => exact (M.bangPersistent _).stable

theorem stableContext (G : Context) : M.Stable (M.context G) := by
  cases G with
  | nil => exact M.discardPersistent.stable
  | cons A _ => exact M.stableStar (M.stableInterp A)

theorem persistentContext {G : Context} (g : Reusable G) : M.Persistent (M.context G) := by
  induction G with
  | nil => exact M.discardPersistent
  | cons B G ih =>
    let .intro A eq := g (.head _)
    subst B
    exact M.persistentStar (M.bangPersistent _) (ih g.tail)

/-- Discard is the tensor unit for stable predicates. -/
theorem discardStar {P : M.pcm.Pred} (p : M.Stable P) : M.pcm.star M.discard P = P := by
  funext r
  apply propext
  constructor
  . exact fun h => M.pcm.starCases h (fun _ _ j hd hy => p j hd hy)
  . exact fun h => M.pcm.starIntro ((M.pcm.leftId r r).mpr rfl) M.empty h

theorem singleton (A : Formula) : M.context [A] = M.interp A := by
  rw [context, context, M.pcm.star_comm, M.discardStar (M.stableInterp A)]

theorem append (G D : Context) :
    M.context (G ++ D) = M.pcm.star (M.context G) (M.context D) := by
  induction G with
  | nil =>
    rw [List.nil_append]
    exact (M.discardStar (M.stableContext D)).symm
  | cons A G ih => simp only [List.cons_append, context, ih, M.pcm.star_assoc]

theorem perm {G D : Context} (p : G.Perm D) : M.context G = M.context D := by
  induction p with
  | nil => rfl
  | cons A _ ih => rw [context, context, ih]
  | swap A B G =>
    simp only [context]
    rw [<- M.pcm.star_assoc, M.pcm.star_comm (M.interp B), M.pcm.star_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end ResourceModel

/-- Validity in all pointwise resource models. AlgebraValid ranges over
    a wider class that also permits nondistributive additives. -/
def Valid (G : Context) (C : Formula) : Prop := forall M : ResourceModel, M.Valid G C

namespace PartialModel
variable (M : PartialModel)

/-- Exact models permit discarding only the monoid unit. -/
def asResource : ResourceModel where
  pcm := M
  discard := M.emp
  empty := rfl
  combine := by
    intro x y r j hx hy
    rw [show x = M.unit from hx] at j
    exact ((M.leftId y r).mp j).trans hy
  extend := by
    intro i x y r j hx hy
    rw [show x = M.unit from hx] at j
    rw [(M.leftId y r).mp j]
    exact hy

theorem exactBang (P : M.Pred) :
    M.asResource.bang P = fun r => r = M.unit /\ P r := by
  funext r
  apply propext
  constructor
  . exact fun h => And.intro ((M.asResource.bangPersistent P).drop h) (M.asResource.derelict h)
  . let Q : M.Pred := fun s => s = M.unit /\ P s
    have q : M.asResource.Persistent Q := by
      constructor
      . intro x y s j hx hy
        change M.Join x y s at j
        rw [show x = M.unit from hx] at j
        rw [(M.leftId y s).mp j]
        exact hy
      . exact fun h => h.left
      . intro x h
        have j : M.Join x x x := by
          rw [h.left]
          exact (M.leftId _ _).mpr rfl
        exact M.starIntro j h h
    exact M.asResource.bangGreatest q (fun _ h => h.right) r

theorem asResource_interp (A : Formula) : M.asResource.interp A = M.interp A := by
  induction A with
  | atom | one | top | zero => rfl
  | tensor _ _ ih1 ih2 | lolli _ _ ih1 ih2 | conj _ _ ih1 ih2 | plus _ _ ih1 ih2 =>
    simp only [ResourceModel.interp, interp, ih1, ih2] <;> rfl
  | bang _ ih =>
    rw [ResourceModel.interp, ih, M.exactBang, interp]

theorem asResource_context (G : Context) : M.asResource.context G = M.context G := by
  induction G with
  | nil => rfl
  | cons A G ih =>
    rw [ResourceModel.context, context, M.asResource_interp, ih]
    rfl

theorem asResource_valid (G : Context) (A : Formula) :
    M.asResource.Valid G A <-> M.Valid G A := by
  unfold ResourceModel.Valid Valid
  rw [M.asResource_context, M.asResource_interp]
  rfl

end PartialModel
end Lucifer
