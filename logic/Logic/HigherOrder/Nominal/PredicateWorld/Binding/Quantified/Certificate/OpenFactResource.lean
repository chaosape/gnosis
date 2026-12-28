import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open Skeleton SharedUse
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Every cut in the surrounding spine targets an assumption. None can
    demand the conclusion being changed from a unit to a fact. -/
private inductive WrapsFact : Skeleton -> Skeleton -> Prop where
  | base (x) : WrapsFact (.factR x) x
  | perm {x y} (r) : WrapsFact x y -> WrapsFact (.exchange r x) (.exchange r y)
  | plug {x y} (z) : WrapsFact x y -> WrapsFact (.cut z x) (.cut z y)

private theorem WrapsFact.live {x y} (w : WrapsFact x y) : x.active = y.active := by
  induction w <;> first | rfl | assumption

private theorem WrapsFact.fill {x y} (w : WrapsFact x y) (free : y.active = false)
    (v : Skeleton) (i : Nat) : WrapsFact (consume v x i) (consume v y i) := by
  induction w generalizing i with
  | base => exact .base _
  | perm r _ ih =>
    simp only [consume.eq_def (p := v) (t := .exchange r _) (i := i)]
    exact .perm _ (ih free _)
  | plug => cases free

private theorem WrapsFact.step {x y} (w : WrapsFact x y) : WrapsFact x.sweep y.sweep := by
  induction w with
  | base => exact .base _
  | perm r _ ih => exact .perm r ih
  | @plug x y z inner ih =>
    cases first : z.active with
    | true => simp only [sweep, first, ite_true]; exact .plug _ inner
    | false =>
      cases second : y.active with
      | true =>
        simp only [sweep, first, inner.live, second, Bool.false_eq_true, ite_false, ite_true]
        exact .plug _ ih
      | false =>
        rw [cut_sweep_free first (inner.live.trans second), cut_sweep_free first second]
        unfold interact
        split
        . exact inner
        . exact inner.fill second _ _

private theorem WrapsFact.atFuel {x y} (w : WrapsFact x y) (fuel : Nat) :
    (x.run fuel).active = (y.run fuel).active := by
  induction fuel generalizing x y with
  | zero => exact w.live
  | succ n ih => rw [run_succ, run_succ]; exact ih w.step

/-- Each fuel observation agrees exactly under an arbitrary accepted
    sequence of substitutions, even with noncanonical reusable arguments. -/
theorem factRFuel {g k f} (e : FactTree h.terms [] f) (ae : e.check = true)
    (p : Tree .full h g (.fixed .one)) (ap : p.check = true)
    (s : Substitutions h g k) (ok : s.Accepted) (fuel : Nat) :
    ((s.apply (.factR e p)).reduce fuel).val.hasCut = ((s.apply p).reduce fuel).val.hasCut := by
  have spine : WrapsFact (s.apply (.factR e p)).shape (s.apply p).shape := by
    clear ok
    induction s with
    | empty => exact .base _
    | exchange _ r ih => exact .perm _ ih
    | supply _ v ih => exact .plug _ ih
  rw [<- Tree.shape_active, <- Tree.shape_active,
    Tree.shape_reduce _ _ (s.accepts ok (.factR e p) (Bool.and_eq_true_iff.mpr (.intro ae ap))),
    Tree.shape_reduce _ _ (s.accepts ok p ap)]
  exact spine.atFuel fuel

private theorem factRMember {g k f} (I : Assignment h) (e : FactTree h.terms [] f) (ae : e.check = true)
    (p : Tree .full h g (.fixed .one)) (ap : p.check = true) (s : Substitutions h g k)
    (ok : Reducible I s) (member : (I _).predicate (s.apply p)) :
    (I (.fact f)).predicate (s.apply (.factR e p)) := by
  let .intro fuel free := ((I _).membersTerminate _ member).2
  have accepted := ok.accepted s
  exact (FactTermination.member_iff f _ _).mpr
    (.intro (s.accepts accepted _ (Bool.and_eq_true_iff.mpr (.intro ae ap)))
      (.intro fuel ((factRFuel e ae p ap s accepted fuel).trans free)))

theorem Valid.factR {g f} {I : Assignment h} {p : Tree .full h g (.fixed .one)}
    (v : Valid I p) (e : FactTree h.terms [] f) (ok : e.check = true) : Valid I (.factR e p) := by
  intro _ s good
  exact factRMember I e ok p ((I _).membersTerminate _ (v .empty trivial)).1 s good (v s good)

theorem GeneratorValid.factR {g f} {I : Assignment h} {p : Tree .full h g (.fixed .one)}
    (v : GeneratorValid I p) (e : FactTree h.terms [] f) (ok : e.check = true) :
    GeneratorValid I (.factR e p) := by
  intro _ s good gen
  exact factRMember I e ok p ((I _).membersTerminate _ (v .empty trivial trivial)).1 s good (v s good gen)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
