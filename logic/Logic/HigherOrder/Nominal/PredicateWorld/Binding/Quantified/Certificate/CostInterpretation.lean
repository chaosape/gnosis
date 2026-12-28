import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Value
variable {S : Signature} {N : List (Ty S.arity)}

abbrev Assignment {A : Type} (P : List A) := {K : A} -> Slot P K -> Candidate

def extend {A : Type} {P : List A} (K : A) (d : Candidate) (w : Assignment P) :
    Assignment (K :: P) := fun i => match i with
  | .here => d
  | .there j => w j

/-- The cost of a term substitution is invisible in the projection. Predicate
    instantiation changes a slot's candidate and can expose new calls. -/
def interp {P G} : Formula S N P G -> Assignment P -> Candidate
  | .fixed _, _ => .base
  | .pred i _, w => w i
  | .tensor a b, w | .conj a b, w | .plus a b, w =>
    .product (interp a w) (interp b w)
  | .lolli a b, w => .arrow (interp a w) (interp b w)
  | .bang a, w | .all _ a, w | .ex _ a, w | .nabla _ _ a, w => interp a w
  | .allPred k a, w => .universal (fun d => interp a (extend k d w))
  | .exPred k a, w => .existential (fun d => interp a (extend k d w))

theorem subst {P G H} (a : Formula S N P G) (s : Substitution S G H) (w : Assignment P) :
    interp (a.substitute s) w = interp a w := by
  induction a generalizing H <;> simp only [Formula.substitute, interp, *]

theorem rename {P Q G} (a : Formula S N P G) (r : Renaming P Q)
    (w : Assignment P) (u : Assignment Q) (h : forall {k} (i : Slot P k), u (r i) = w i) :
    interp (a.rename r) u = interp a w := by
  induction a generalizing Q with
  | fixed => rfl
  | pred i _ => exact h i
  | tensor a b ih jh | lolli a b ih jh | plus a b ih jh | conj a b ih jh =>
    simp only [Formula.rename, interp, ih r w u h, jh r w u h]
  | bang _ ih | all _ _ ih | ex _ _ ih | nabla _ _ _ ih => exact ih r w u h
  | allPred k a ih | exPred k a ih =>
    simp only [Formula.rename, interp]
    congr 1
    funext d
    apply ih
    intro j i
    cases i with
    | here => rfl
    | there i => exact h i

theorem replace {P Q G} (a : Formula S N P G) (r : Replacement S N P Q G)
    (w : Assignment P) (u : Assignment Q)
    (h : forall {k} (i : Slot P k), interp (r i) u = w i) :
    interp (a.replace r) u = interp a w := by
  induction a generalizing Q with
  | fixed => rfl
  | pred i args => rw [Formula.replace, Formula.openArguments, subst]; exact h i
  | tensor a b ih jh | lolli a b ih jh | plus a b ih jh | conj a b ih jh =>
    simp only [Formula.replace, interp, ih r w u h, jh r w u h]
  | bang _ ih => exact ih r w u h
  | all _ _ ih | ex _ _ ih | nabla _ _ _ ih =>
    simp only [Formula.replace, interp]
    apply ih
    intro j i
    rw [Replacement.mapTerms, subst]; exact h i
  | allPred k a ih | exPred k a ih =>
    simp only [Formula.replace, interp]
    congr 1
    funext d
    apply ih
    intro j i
    cases i with
    | here => rfl
    | there i =>
      exact (rename (r i) (fun i => .there i) u (extend k d u) (fun _ => rfl)).trans (h i)

theorem instantiate {P G k} (a : Formula S N (k :: P) G) (v : Formula S N P (k ++ G))
    (w : Assignment P) :
    interp (a.instantiatePredicate v) w = interp a (extend k (interp v w) w) := by
  apply replace
  intro j i
  cases i <;> rfl

theorem rewrite {P G} {h : History S N P G} {fs a b}
    (eq : InstanceTree h fs a b) (w : Assignment P) : interp a w = interp b w := by
  cases eq with
  | substitute body sigma tau labels _ =>
    rw [replace _ labels (fun i => interp (labels i) w) w (fun _ => rfl),
        replace _ labels (fun i => interp (labels i) w) w (fun _ => rfl), subst, subst]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
