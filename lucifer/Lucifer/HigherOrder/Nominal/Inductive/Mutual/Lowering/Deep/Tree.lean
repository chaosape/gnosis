import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Constructors

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/- Recursively discover local binders, including captures inside their bodies.
    There is no fixed depth bound; negative recursive domains are rejected. -/
mutual
def supported {G} (a : Kernel.Predicate.Template S N P G) : Bool :=
  match a with
  | .hole _ _ | .fixed _ => true
  | .tensor a b | .conj a b | .plus a b => supported a && supported b
  | .lolli a b => closed a && supported b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => supported a
  | .mu b _ => bodySupported b

def bodySupported {K G} (b : Kernel.Predicate.Definition S N P K G) : Bool :=
  match b with
  | .recur _ => true
  | .fixed a => supported a
  | .tensor a b | .conj a b | .plus a b => bodySupported a && bodySupported b
  | .lolli a b => closed a && bodySupported b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => bodySupported a
end

mutual

def prepare {G} (a : Kernel.Predicate.Template S N P G) (h : supported a = true) : Plan a :=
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
  | .mu b args => .mu (prepareBody b h) args

def prepareBody {K G} (b : Kernel.Predicate.Definition S N P K G) (h : bodySupported b = true) : BodyPlan b :=
  match b with
  | .recur args => .recur args
  | .fixed a => .fixed (prepare a h)
  | .tensor a b => (prepareBody a (Bool.and_eq_true_iff.mp h).1).tensor (prepareBody b (Bool.and_eq_true_iff.mp h).2)
  | .conj a b => (prepareBody a (Bool.and_eq_true_iff.mp h).1).conj (prepareBody b (Bool.and_eq_true_iff.mp h).2)
  | .plus a b => (prepareBody a (Bool.and_eq_true_iff.mp h).1).plus (prepareBody b (Bool.and_eq_true_iff.mp h).2)
  | .lolli a b => .lolli a (Bool.and_eq_true_iff.mp h).1 (prepareBody b (Bool.and_eq_true_iff.mp h).2)
  | .bang a => (prepareBody a h).bang
  | .all s a => .all s (prepareBody a h)
  | .ex s a => .ex s (prepareBody a h)
  | .nabla s allowed a => .nabla s allowed (prepareBody a h)
end

def extract {G} (a : Kernel.Predicate.Template S N P G) : Option (Plan a) :=
  if h : supported a = true then some (prepare a h) else none

theorem extractSome {G} (a : Kernel.Predicate.Template S N P G) (x : Plan a) :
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
    expand (prepare a h).chain (prepare a h).context = a := (prepare a h).reconstruct

def extractBody {K G} (b : Kernel.Predicate.Definition S N P K G) : Option (BodyPlan b) :=
  if h : bodySupported b = true then some (prepareBody b h) else none

theorem extractBodySome {K G} (b : Kernel.Predicate.Definition S N P K G) (x : BodyPlan b) :
    extractBody b = some x <-> exists h : bodySupported b = true, prepareBody b h = x := by
  unfold extractBody
  split <;> simp_all

theorem extractBodyNone {K G} (b : Kernel.Predicate.Definition S N P K G) :
    extractBody b = none <-> bodySupported b = false := by
  unfold extractBody
  split <;> simp_all

theorem extractBodySuccess {K G} (b : Kernel.Predicate.Definition S N P K G) :
    (extractBody b).isSome = bodySupported b := by
  unfold extractBody
  split <;> simp_all

theorem reconstructBody {K G} (b : Kernel.Predicate.Definition S N P K G) (h : bodySupported b = true) :
    expandBody (prepareBody b h).chain (prepareBody b h).context = b := (prepareBody b h).reconstruct

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
