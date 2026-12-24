import Lucifer.Inductive.Finitary.Proof
import Lucifer.Inductive.ListResource
import Lucifer.Metatheory.AlgebraSoundness
import Lucifer.Semantics.ResourceAlgebra

namespace Lucifer.Finitary
open FirstOrder (FOModel Environment Ty interp extendEnvironment)

def algebra (R : ResourceModel) (v : Nat -> R.StablePred) : AlgebraModel :=
  { R.asAlgebra with val := v }

def foValue {G : List Ty} (M : FOModel) (env : Environment M.base G)
    (A : FirstOrder.Formula G) : M.resources.StablePred :=
  .mk (interp M A env) (FirstOrder.interpStable M A env)

theorem interpFO {G : List Ty} (M : FOModel) (env : Environment M.base G)
    (f : Nat -> FirstOrder.Formula G) (A : Formula) :
    (algebra M.resources (fun i => foValue M env (f i))).interp A =
      foValue M env (interpretFO f A) := by
  induction A with
  | atom | one | zero | top => rfl
  | bang _ ih => simp only [AlgebraModel.interp, ih]; rfl
  | tensor _ _ ih jh | lolli _ _ ih jh | conj _ _ ih jh | plus _ _ ih jh =>
    simp only [AlgebraModel.interp, ih, jh]; rfl

theorem interpReplace (R : ResourceModel) (v w : Nat -> R.StablePred)
    (f : Nat -> Formula) (h : forall i, (algebra R v).interp (f i) = w i) (A : Formula) :
    (algebra R v).interp (replace f A) = (algebra R w).interp A := by
  induction A with
  | atom i => exact h i
  | one | zero | top => rfl
  | bang _ ih => simp only [replace, AlgebraModel.interp, ih]; rfl
  | tensor _ _ ih jh | lolli _ _ ih jh | conj _ _ ih jh | plus _ _ ih jh =>
    simp only [replace, AlgebraModel.interp, ih, jh]; rfl

private theorem stableList (R : ResourceModel) {E : Type} (P : E -> R.StablePred)
    (xs : List E) : R.Stable (FirstOrder.Lists.listResource R (fun x => (P x).val) xs) := by
  cases xs with
  | nil => exact R.discardPersistent.stable
  | cons x xs => exact R.stableStar (P x).property

/-- Fixed entries retain their first-order denotation. A ListOf entry
    uses the independently defined resource fold on actual element values. -/
def value {G s} (S : Signature G s) (M : FOModel) (env : Environment M.base G)
    (xs : List (M.base.Carrier s)) (i : Nat) : M.resources.StablePred :=
  match entry S i with
  | .fixed A => foValue M env A
  | .listOf P =>
    let v := fun x => foValue M (extendEnvironment s x env) P
    .mk (FirstOrder.Lists.listResource M.resources (fun x => (v x).val) xs)
      (stableList M.resources v xs)

def listModel {G s} (S : Signature G s) (M : FOModel) (env : Environment M.base G)
    (xs : List (M.base.Carrier s)) : AlgebraModel :=
  algebra M.resources (value S M env xs)

theorem listModelPerm {G s} (S : Signature G s) (M : FOModel) (env : Environment M.base G)
    {xs ys : List (M.base.Carrier s)} (perm : xs.Perm ys) :
    listModel S M env xs = listModel S M env ys := by
  apply congrArg (algebra M.resources)
  funext i
  unfold value
  cases entry S i with
  | fixed A => rfl
  | listOf P =>
    apply Subtype.ext
    exact FirstOrder.Lists.listResourcePerm M.resources _ perm

private def both {T : Type} (t h : Nat -> T) (n : Nat) : T :=
  if n % 2 = 0 then t (n / 2) else h (n / 2)

private theorem even {T : Type} (t h : Nat -> T) (i : Nat) : both t h (2*i) = t i := by
  simp [both]
private theorem odd {T : Type} (t h : Nat -> T) (i : Nat) : both t h (2*i+1) = h i := by
  simp [both, Nat.add_mod, show (2*i+1)/2 = i by omega]

theorem soundness {G s} {S : Signature G s} {m D C} (proof : Derivation S m D C)
    (M : FOModel) (env : Environment M.base G) (xs : List (M.base.Carrier s)) :
    (listModel S M env xs).Valid D C := by
  induction proof with
  | cut _ _ _ ih jh =>
    let L := listModel S M env xs
    change L.le (L.context (_ ++ _)) _
    rw [L.append]
    exact L.trans (L.monoLeft ih _) jh
  | @inductionList I F D C base fact step use =>
    have invariant : forall ys, (listModel S M env ys).le
        (listModel S M env ys).unit ((listModel S M env ys).interp I) := by
      intro ys
      induction ys with
      | nil =>
        have eqv : value S M env [] = fun i => foValue M env (nilAtom S i) := by
          funext i
          unfold value nilAtom
          cases entry S i <;> rfl
        unfold listModel
        rw [eqv, interpFO]
        exact FirstOrder.soundness base M env
      | cons x ys ih =>
        let t := value S M env ys
        let h := fun i => foValue M (extendEnvironment s x env) (headAtom S i)
        let L := algebra M.resources (both t h)
        have ht (i : Nat) : L.interp (tail i) = t i := even t h i
        have hh (i : Nat) : L.interp (head i) = h i := odd t h i
        have hc (i : Nat) : L.interp (consAtom S i) = value S M env (x :: ys) i := by
          unfold consAtom value
          cases e : entry S i with
          | fixed A => simpa only [t, value, e] using ht i
          | listOf P =>
            simp only [AlgebraModel.interp, hh, ht]
            simp only [h, t, headAtom, value, e]
            rfl
        have stepValid := algebraSoundness step L
        change L.le (L.mul (L.interp (replace tail I)) (L.mul (L.interp (replace head F)) L.unit))
          (L.interp (replace (consAtom S) I)) at stepValid
        rw [interpReplace _ _ _ _ ht, interpReplace _ _ _ _ hh,
          interpReplace _ _ _ _ hc] at stepValid
        have headValid : L.le L.unit ((algebra M.resources h).interp F) := by
          rw [interpFO]
          exact FirstOrder.soundness fact M (extendEnvironment s x env)
        apply L.trans _ stepValid
        change L.le L.unit ((algebra M.resources t).interp I) at ih
        have supply := L.mono ih (L.mono headValid (L.refl L.unit))
        simp only [L.leftId] at supply
        exact supply
    let L := listModel S M env xs
    have consume := algebraSoundness use L
    have supply := L.mono (invariant xs) (L.refl (L.context D))
    rw [L.leftId] at supply
    exact L.trans supply consume

end Lucifer.Finitary
