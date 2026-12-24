import Lucifer.Labelled.FiniteEncoding
import Lucifer.Metatheory.AlgebraSoundness

namespace Lucifer.Labelled

def interp {L} (M : AlgebraModel) (val : L -> M.Carrier) : Formula L -> M.Carrier
  | .atom a => val a
  | .one => M.unit
  | .tensor A B => M.mul (interp M val A) (interp M val B)
  | .lolli A B => M.hom (interp M val A) (interp M val B)
  | .conj A B => M.meet (interp M val A) (interp M val B)
  | .plus A B => M.join (interp M val A) (interp M val B)
  | .top => M.greatest
  | .zero => M.least
  | .bang A => M.box (interp M val A)

def context {L} (M : AlgebraModel) (val : L -> M.Carrier) : Context L -> M.Carrier
  | [] => M.unit
  | A :: G => M.mul (interp M val A) (context M val G)

def Valid {L} (M : AlgebraModel) (val : L -> M.Carrier) (G : Context L) (C : Formula L) : Prop :=
  M.le (context M val G) (interp M val C)

def AlgebraValid {L} (G : Context L) (C : Formula L) : Prop :=
  forall (M : AlgebraModel) (val : L -> M.Carrier), Valid M val G C

theorem contextSingleton {L} (M : AlgebraModel) (val : L -> M.Carrier) (A : Formula L) :
    context M val [A] = interp M val A := by
  rw [context, context, M.comm, M.leftId]

def modelFor {L} (M : AlgebraModel) (val : L -> M.Carrier) (f : Nat -> Formula L) : AlgebraModel :=
  {M with val := fun n => interp M val (f n)}

theorem interpOfNat {L} (M : AlgebraModel) (val : L -> M.Carrier) (f : Nat -> Formula L)
    (A : Lucifer.Formula) : interp M val (Formula.ofNat f A) = (modelFor M val f).interp A := by
  induction A <;> simp_all only [Formula.ofNat, interp, AlgebraModel.interp, modelFor]

theorem contextOfNat {L} (M : AlgebraModel) (val : L -> M.Carrier) (f : Nat -> Formula L)
    (G : Lucifer.Context) : context M val (G.map (Formula.ofNat f)) = (modelFor M val f).context G := by
  induction G with
  | nil => rfl
  | cons A G ih => simp only [List.map_cons, context, AlgebraModel.context, interpOfNat, ih]; rfl

theorem interpToNat {L} (M : AlgebraModel) (f : L -> Nat) (A : Formula L) :
    interp M (fun a => M.val (f a)) A = M.interp (A.toNat f) := by
  induction A <;> simp_all only [Formula.toNat, interp, AlgebraModel.interp]

theorem contextToNat {L} (M : AlgebraModel) (f : L -> Nat) (G : Context L) :
    context M (fun a => M.val (f a)) G = M.context (G.map (Formula.toNat f)) := by
  induction G with
  | nil => rfl
  | cons A G ih => simp only [List.map_cons, context, AlgebraModel.context, interpToNat, ih]

theorem interpSubst {L K} (M : AlgebraModel) (val : K -> M.Carrier) (f : L -> Formula K)
    (A : Formula L) : interp M val (A.subst f) = interp M (fun a => interp M val (f a)) A := by
  induction A <;> simp_all only [Formula.subst, interp]

theorem algebraSoundness {L m} {G : Context L} {C} (p : Derives m G C) : AlgebraValid G C := by
  classical
  intro M val
  let labels := G.flatMap Formula.atoms ++ C.atoms
  have h := Lucifer.algebraSoundness (p.toNat (labelIndex labels)) (modelFor M val (decodeLabel labels))
  change M.le ((modelFor M val (decodeLabel labels)).context _)
    ((modelFor M val (decodeLabel labels)).interp _) at h
  rw [<- contextOfNat, <- interpOfNat] at h
  have ctx := contextRoundTrip labels G (fun A hA a ha =>
    List.mem_append.mpr (.inl (List.mem_flatMap.mpr (.intro A (.intro hA ha)))))
  have goal := C.roundTrip labels (fun a ha => List.mem_append.mpr (.inr ha))
  rw [ctx, goal] at h
  exact h

end Lucifer.Labelled
