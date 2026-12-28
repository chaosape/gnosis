import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InversionRank
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InversionPremises

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
open Witness (Ready)
variable {S : Signature} {N : List (Ty S.arity)} {P G}
  {h : History S N P G} {g : Context S N P G} {a b c : Formula S N P G}

abbrev Output (n : Nat) {P G} (h : History S N P G) (g : Context S N P G)
    (c : Formula S N P G) :=
  { p : Tree .free h g c // p.check = true /\ p.inversionOK (some n) = true }

abbrev Smaller (S : Signature) (N : List (Ty S.arity)) (n limit : Nat) :=
  forall {P G} {h : History S N P G} {g c},
    Free h g c -> mass g + weight c < limit -> Output n h g c

variable {n : Nat}

/-- Split an assumption brought to the front. The two plus branches use
    the same remaining context. Tensor keeps both occurrences in one branch. -/
def onLeft (ready : Ready S N) (p : Free h (a :: g) c) (active : left a = true)
    (go : Smaller S N n (mass (a :: g) + weight c)) : Output n h (a :: g) c := by
  cases a with
  | fixed f =>
    cases f with
    | one =>
      let x := go (compose ready (.mk .oneR rfl) p) (by simp only [mass_cons, weight, List.nil_append]; omega)
      exact .mk (.oneL x.val) x.property
    | zero => exact .mk .zeroL (.intro rfl rfl)
    | _ => cases active
  | tensor a b =>
    let x := go (compose ready (.mk (.tensorR .id .id) rfl) p)
      (by simp only [List.cons_append, List.nil_append, mass_cons, weight]; omega)
    exact .mk (.tensorL x.val) x.property
  | plus a b =>
    let x := go (compose ready (.mk (.plusR1 .id) rfl) p)
      (by simp only [List.cons_append, List.nil_append, mass_cons, weight]; omega)
    let y := go (compose ready (.mk (.plusR2 .id) rfl) p)
      (by simp only [List.cons_append, List.nil_append, mass_cons, weight]; omega)
    exact .mk (.plusL x.val y.val) (.intro
      (Bool.and_eq_true_iff.mpr (.intro x.property.1 y.property.1))
      (Bool.and_eq_true_iff.mpr (.intro x.property.2 y.property.2)))
  | ex s body =>
    let x := go (invertEx ready p)
      (by simp only [mass_cons, weight, mass_term, weight_substitute]; omega)
    exact .mk (.exL x.val) x.property
  | exPred K body =>
    let x := go (invertExPred ready p)
      (by simp only [mass_cons, weight, mass_pred, weight_rename]; omega)
    exact .mk (.exPredL x.val) x.property
  | _ => cases active

def onRight (ready : Ready S N) (p : Free h g c) (active : right g c = true)
    (go : Smaller S N n (mass g + weight c)) : Output n h g c := by
  cases c with
  | fixed f =>
    cases f with
    | top => exact .mk .topR (.intro rfl rfl)
    | one =>
      have empty : g = [] := List.isEmpty_iff.mp active
      subst g
      exact .mk .oneR (.intro rfl rfl)
    | _ => cases active
  | lolli a b =>
    let x := go (invertLolli ready p) (by simp only [mass_cons, weight]; omega)
    exact .mk (.lolliR x.val) x.property
  | conj a b =>
    let x := go (project ready p (.mk (.withL1 .id) rfl)) (by simp only [weight]; omega)
    let y := go (project ready p (.mk (.withL2 .id) rfl)) (by simp only [weight]; omega)
    exact .mk (.withR x.val y.val) (.intro
      (Bool.and_eq_true_iff.mpr (.intro x.property.1 y.property.1))
      (Bool.and_eq_true_iff.mpr (.intro x.property.2 y.property.2)))
  | bang a =>
    let x := go (project ready p (.mk (.derelict .id) rfl)) (by simp only [weight]; omega)
    exact .mk (.promote x.val) (.intro
      (Bool.and_eq_true_iff.mpr (.intro active x.property.1)) x.property.2)
  | all s body =>
    let x := go (invertAll ready p) (by simp only [mass_term, weight]; omega)
    exact .mk (.allR x.val) x.property
  | allPred K body =>
    let x := go (invertAllPred ready p) (by simp only [mass_pred, weight]; omega)
    exact .mk (.allPredR x.val) x.property
  | _ => cases active

abbrev Continue (S : Signature) (N : List (Ty S.arity)) (n : Nat) :=
  forall {P G} {h : History S N P G} {g c},
    Free h g c -> stable g c = true -> Output n h g c

/-- Invert until a choice is required. The continuation receives only
    stable sequents. Every recursive call decreases the sequent's weight
    even when projection enlarged the certificate. -/
def phase (ready : Ready S N) (resume : Continue S N n)
    {P G} {h : History S N P G} {g c} (p : Free h g c) : Output n h g c := by
  have go : Smaller S N n (mass g + weight c) :=
    fun q lt => phase ready resume q
  match scan g with
  | .clear ok =>
    if active : right g c then
      exact onRight ready p active go
    else
      exact resume p (by simp [stable, ok, active])
  | .found f active =>
    let q := onLeft ready (move f.front p) active (by
      rw [mass_cons, <- mass_focus f]
      exact go)
    exact .mk (.exchange f.front.reverse q.val) q.property
termination_by mass g + weight c
decreasing_by assumption

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
