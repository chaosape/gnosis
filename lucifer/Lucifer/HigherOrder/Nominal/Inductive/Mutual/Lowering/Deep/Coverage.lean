import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Family
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Coverage

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

mutual
theorem directSupported {G} (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) : supported a = true := by
  match a with
  | .hole _ _ | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (directSupported a (Bool.and_eq_true_iff.mp h).1)
      (directSupported b (Bool.and_eq_true_iff.mp h).2))
  | .lolli _ b => exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp h).1 (directSupported b (Bool.and_eq_true_iff.mp h).2))
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact directSupported a h
  | .mu b _ => exact localSupported b (Automatic.closedBodyAccepted b h)
termination_by structural a

theorem localSupported {K G} (b : Kernel.Predicate.Definition S N P K G)
    (h : NestedRoot.acceptedBody b = true) : bodySupported b = true := by
  match b with
  | .recur _ => rfl
  | .fixed a => exact directSupported a h
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (localSupported a (Bool.and_eq_true_iff.mp h).1)
      (localSupported b (Bool.and_eq_true_iff.mp h).2))
  | .lolli _ b => exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp h).1 (localSupported b (Bool.and_eq_true_iff.mp h).2))
  | .bang b | .all _ b | .ex _ b | .nabla _ _ b => exact localSupported b h
termination_by structural b
end

theorem automaticSupported {G} (a : Kernel.Predicate.Template S N P G) (h : Automatic.supported a = true) : supported a = true := by
  match a with
  | .hole _ _ | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (automaticSupported a (Bool.and_eq_true_iff.mp h).1)
      (automaticSupported b (Bool.and_eq_true_iff.mp h).2))
  | .lolli _ b => exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp h).1 (automaticSupported b (Bool.and_eq_true_iff.mp h).2))
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact automaticSupported a h
  | .mu b _ => exact localSupported b h
termination_by structural a

theorem automaticFamilySupported (f : Kernel.Predicate.Family.System S N P) (h : Automatic.check f = true) : check f = true :=
  (allSlotsTrue _).mpr (fun i => automaticSupported (f.body i) ((allSlotsTrue _).mp h i))

theorem directFamilySupported (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) : check f = true :=
  (allSlotsTrue _).mpr (fun i => directSupported (f.body i) ((checkFamilyTrue f).mp h i))

mutual
theorem supportedPositive {G} (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    a.checkVariance (fun _ => true) true = true := by
  match a with
  | .hole _ _ | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (supportedPositive a (Bool.and_eq_true_iff.mp h).1)
      (supportedPositive b (Bool.and_eq_true_iff.mp h).2))
  | .lolli a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (closedVariance a (Bool.and_eq_true_iff.mp h).1 _ false)
      (supportedPositive b (Bool.and_eq_true_iff.mp h).2))
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact supportedPositive a h
  | .mu b _ => exact bodySupportedPositive b h
termination_by structural a

theorem bodySupportedPositive {K G} (b : Kernel.Predicate.Definition S N P K G) (h : bodySupported b = true) :
    b.checkVariance (fun _ => true) true = true := by
  match b with
  | .recur _ => rfl
  | .fixed a => exact supportedPositive a h
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (bodySupportedPositive a (Bool.and_eq_true_iff.mp h).1)
      (bodySupportedPositive b (Bool.and_eq_true_iff.mp h).2))
  | .lolli a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (closedVariance a (Bool.and_eq_true_iff.mp h).1 _ false)
      (bodySupportedPositive b (Bool.and_eq_true_iff.mp h).2))
  | .bang b | .all _ b | .ex _ b | .nabla _ _ b => exact bodySupportedPositive b h
termination_by structural b
end

theorem supportedSubstitution {G H} (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    supported (a.substitute sigma) = supported a := by
  match a with
  | .hole _ _ | .fixed _ | .mu _ _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    simp only [Kernel.Predicate.Template.substitute, supported, supportedSubstitution a sigma, supportedSubstitution b sigma]
  | .lolli a b => simp only [Kernel.Predicate.Template.substitute, supported, closedSubstitution, supportedSubstitution b sigma]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
    simp only [Kernel.Predicate.Template.substitute, supported, supportedSubstitution a]
termination_by structural a

/- Count every extracted binder, including dependencies inside local bodies.
   Closed negative domains and embedded old formulas are preserved directly. -/
mutual
def localCount {G} (a : Kernel.Predicate.Template S N P G) : Nat :=
  match a with
  | .hole _ _ | .fixed _ => 0
  | .tensor a b | .conj a b | .plus a b => localCount a + localCount b
  | .lolli _ b => localCount b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => localCount a
  | .mu b _ => bodyCount b + 1

def bodyCount {K G} (b : Kernel.Predicate.Definition S N P K G) : Nat :=
  match b with
  | .recur _ => 0
  | .fixed a => localCount a
  | .tensor a b | .conj a b | .plus a b => bodyCount a + bodyCount b
  | .lolli _ b => bodyCount b
  | .bang b | .all _ b | .ex _ b | .nabla _ _ b => bodyCount b
end

mutual
theorem preparedCount {G} (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    (prepare a h).signature.length = localCount a := by
  match a with
  | .hole _ _ | .fixed _ => rfl
  | .mu b _ => exact congrArg (fun n => n + 1) (preparedBodyCount b h)
  | .tensor a b | .conj a b | .plus a b =>
    simp only [prepare, Plan.tensor, Plan.conj, Plan.plus, List.length_append, localCount,
      preparedCount a (Bool.and_eq_true_iff.mp h).1, preparedCount b (Bool.and_eq_true_iff.mp h).2]
  | .lolli _ b => exact preparedCount b (Bool.and_eq_true_iff.mp h).2
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact preparedCount a h
termination_by structural a

theorem preparedBodyCount {K G} (b : Kernel.Predicate.Definition S N P K G) (h : bodySupported b = true) :
    (prepareBody b h).signature.length = bodyCount b := by
  match b with
  | .recur _ => rfl
  | .fixed a => exact preparedCount a h
  | .tensor a b | .conj a b | .plus a b =>
    simp only [prepareBody, BodyPlan.tensor, BodyPlan.conj, BodyPlan.plus, List.length_append, bodyCount,
      preparedBodyCount a (Bool.and_eq_true_iff.mp h).1, preparedBodyCount b (Bool.and_eq_true_iff.mp h).2]
  | .lolli _ b => exact preparedBodyCount b (Bool.and_eq_true_iff.mp h).2
  | .bang b | .all _ b | .ex _ b | .nabla _ _ b => exact preparedBodyCount b h
termination_by structural b
end

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
