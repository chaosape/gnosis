import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Constructors

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- This pass discovers binders in arbitrary supported equation contexts.
    A binder's body must pass the existing local-body checker; deeper
    unsupported captures are rejected, not silently treated as closed. -/
def supported {G} (a : Kernel.Predicate.Template S N P G) : Bool :=
  match a with
  | .hole _ _ | .fixed _ => true
  | .tensor a b | .conj a b | .plus a b => supported a && supported b
  | .lolli a b => closed a && supported b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => supported a
  | .mu b _ => NestedRoot.acceptedBody b

def prepare {G} (a : Kernel.Predicate.Template S N P G) (h : supported a = true) : Lifted a :=
  match a with
  | .hole i args => .direct (.hole i args) rfl
  | .fixed a => .direct (.fixed a) rfl
  | .tensor a b => (prepare a (Bool.and_eq_true_iff.mp h).1).tensor (prepare b (Bool.and_eq_true_iff.mp h).2)
  | .conj a b => (prepare a (Bool.and_eq_true_iff.mp h).1).conj (prepare b (Bool.and_eq_true_iff.mp h).2)
  | .plus a b => (prepare a (Bool.and_eq_true_iff.mp h).1).plus (prepare b (Bool.and_eq_true_iff.mp h).2)
  | .lolli a b => .lolli a (Bool.and_eq_true_iff.mp h).1 (prepare b (Bool.and_eq_true_iff.mp h).2)
  | .bang a => (prepare a h).bang
  | .all s a => .all s (prepare a h)
  | .ex s a => .ex s (prepare a h)
  | .nabla s allowed a => .nabla s allowed (prepare a h)
  | .mu b args => .mu b h args

def extract {G} (a : Kernel.Predicate.Template S N P G) : Option (Lifted a) :=
  if h : supported a = true then some (prepare a h) else none

theorem extractSome {G} (a : Kernel.Predicate.Template S N P G) (x : Lifted a) :
    extract a = some x <-> exists h : supported a = true, prepare a h = x := by
  unfold extract
  split <;> simp_all

theorem extractNone {G} (a : Kernel.Predicate.Template S N P G) : extract a = none <-> supported a = false := by
  unfold extract
  split <;> simp_all

theorem extractSuccess {G} (a : Kernel.Predicate.Template S N P G) : (extract a).isSome = supported a := by
  unfold extract
  split <;> simp_all

theorem reconstruct {G} (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    expand (prepare a h).catalogue (prepare a h).context = a := (prepare a h).reconstruct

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
  | .mu b _ => exact NestedRoot.acceptedBodyPositive b h
termination_by structural a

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

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
