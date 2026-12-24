import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Family

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

theorem closedAccepted {G} (a : Kernel.Predicate.Template S N P G) (h : closed a = true) : accepted a = true := by
  match a with
  | .hole _ _ => cases h
  | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (closedAccepted a (Bool.and_eq_true_iff.mp h).1)
      (closedAccepted b (Bool.and_eq_true_iff.mp h).2))
  | .lolli _ b => exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp h).1 (closedAccepted b (Bool.and_eq_true_iff.mp h).2))
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact closedAccepted a h
  | .mu _ _ => exact h
termination_by structural a

theorem closedBodyAccepted {K G} (b : Kernel.Predicate.Definition S N P K G) (h : bodyClosed b = true) :
    NestedRoot.acceptedBody b = true := by
  match b with
  | .recur _ => rfl
  | .fixed a => exact closedAccepted a h
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (closedBodyAccepted a (Bool.and_eq_true_iff.mp h).1)
      (closedBodyAccepted b (Bool.and_eq_true_iff.mp h).2))
  | .lolli _ b => exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp h).1 (closedBodyAccepted b (Bool.and_eq_true_iff.mp h).2))
  | .bang b | .all _ b | .ex _ b | .nabla _ _ b => exact closedBodyAccepted b h
termination_by structural b

/-- The automatic pass includes the whole direct compiler's accepted domain. -/
theorem directSupported {G} (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) : supported a = true := by
  match a with
  | .hole _ _ | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (directSupported a (Bool.and_eq_true_iff.mp h).1)
      (directSupported b (Bool.and_eq_true_iff.mp h).2))
  | .lolli _ b => exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp h).1 (directSupported b (Bool.and_eq_true_iff.mp h).2))
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact directSupported a h
  | .mu b _ => exact closedBodyAccepted b h
termination_by structural a

theorem directFamilySupported (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) : check f = true :=
  (allSlotsTrue _).mpr (fun i => directSupported (f.body i) ((checkFamilyTrue f).mp h i))

/-- Every encountered binder outside a preserved closed domain receives its
    own coordinate. The compiler does not merge syntactically equal binders. -/
def localCount {G} (a : Kernel.Predicate.Template S N P G) : Nat :=
  match a with
  | .hole _ _ | .fixed _ => 0
  | .tensor a b | .conj a b | .plus a b => localCount a + localCount b
  | .lolli _ b => localCount b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => localCount a
  | .mu _ _ => 1

theorem preparedCount {G} (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    (prepare a h).signature.length = localCount a := by
  match a with
  | .hole _ _ | .fixed _ | .mu _ _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    simp only [prepare, Lifted.tensor, Lifted.conj, Lifted.plus, List.length_append, localCount,
      preparedCount a (Bool.and_eq_true_iff.mp h).1, preparedCount b (Bool.and_eq_true_iff.mp h).2]
  | .lolli _ b => exact preparedCount b (Bool.and_eq_true_iff.mp h).2
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact preparedCount a h
termination_by structural a

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
