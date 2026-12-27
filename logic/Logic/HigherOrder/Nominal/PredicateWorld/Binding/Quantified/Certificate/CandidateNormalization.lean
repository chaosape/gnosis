import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Execute the actual sweep strategy without fuel on its proved terminating
    domain. Accessibility is erased; no choice of a proof or fuel is computed. -/
def Tree.normalizeAccessible {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (accepted : p.check = true) (accessible : Acc Next p) :
    {q : Tree .free h g c // q.check = true /\ q.hasCut = false} :=
  Acc.recOn' (motive := fun p _ => p.check = true ->
    {q : Tree .free h g c // q.check = true /\ q.hasCut = false}) accessible
    (fun p _ recur accepted =>
      if no : p.hasCut = false then
        .mk (p.reclassify .free) (.intro
          ((p.reclassifyCheckOfNoCut .free no).trans accepted)
          ((p.reclassifyHasCut .free).trans no))
      else recur p.sweep.val (.intro (Bool.eq_true_of_ne_false no) rfl) (p.sweepAccepted accepted)) accepted

theorem Tree.normalizeAccessible_eq {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (accepted : p.check = true) (accessible : Acc Next p) :
    p.normalizeAccessible accepted accessible =
      if no : p.hasCut = false then
        .mk (p.reclassify .free) (.intro
          ((p.reclassifyCheckOfNoCut .free no).trans accepted)
          ((p.reclassifyHasCut .free).trans no))
      else p.sweep.val.normalizeAccessible (p.sweepAccepted accepted)
        (accessible.inv (.intro (Bool.eq_true_of_ne_false no) rfl)) := by
  rw [normalizeAccessible, Acc.recOn', Acc.rec'_eq]
  rfl

/-- The accessibility evaluator returns exactly an output of the bounded
    runner on this input, with a finite witness. -/
theorem Tree.normalizeAccessibleAgreement {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (accepted : p.check = true) (accessible : Acc Next p) :
    Exists fun fuel => p.normalizeWithin fuel = some (p.normalizeAccessible accepted accessible) := by
  induction accessible with
  | intro p children ih =>
    by_cases no : p.hasCut = false
    . refine .intro 0 ?_
      rw [normalizeAccessible_eq, dite_eq_left no]
      simp only [normalizeWithin, dite_eq_left accepted]
      change (if hn : p.hasCut = false then _ else _) = _
      rw [dite_eq_left no]
      rfl
    . have step : Next p.sweep.val p := .intro (Bool.eq_true_of_ne_false no) rfl
      let .intro fuel success := ih p.sweep.val step (p.sweepAccepted accepted)
      refine .intro (fuel + 1) ?_
      rw [normalizeAccessible_eq, dite_eq_right no]
      simpa only [normalizeWithin, dite_eq_left accepted, dite_eq_left (p.sweepAccepted accepted),
        reduce, ite_eq_right no] using success

/-- Every successful bounded evaluation agrees literally with the
    accessibility evaluator, independently of its fuel. -/
theorem Tree.normalizeAccessibleUnique {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (accepted : p.check = true) (accessible : Acc Next p)
    (fuel : Nat) (q : {q : Tree .free h g c // q.check = true /\ q.hasCut = false})
    (success : p.normalizeWithin fuel = some q) : q = p.normalizeAccessible accepted accessible := by
  let .intro other agreement := p.normalizeAccessibleAgreement accepted accessible
  have left := normalizeWithinStable p fuel other (.intro q success)
  have right := normalizeWithinStable p other fuel (.intro _ agreement)
  rw [Nat.add_comm other fuel] at right
  rw [left, success, agreement] at right
  exact Option.some.inj right

namespace Candidates
variable {P G} {h : History S N P G} {a : Formula S N P G}

/-- Candidate membership supplies the termination proof, not a chosen output.
    Proving membership for every accepted input remains the adequacy goal. -/
def Saturated.normalize {g} (x : Saturated h a) (p : Tree .full h g a) (member : x.predicate p) :
    {q : Tree .free h g a // q.check = true /\ q.hasCut = false} :=
  p.normalizeAccessible (x.normalizing p member).1 (x.reflects p member)

theorem Saturated.normalizeAgreement {g} (x : Saturated h a) (p : Tree .full h g a)
    (member : x.predicate p) :
    Exists fun fuel => p.normalizeWithin fuel = some (x.normalize p member) :=
  p.normalizeAccessibleAgreement (x.normalizing p member).1 (x.reflects p member)

theorem Saturated.normalizeUnique {g} (x y : Saturated h a) (p : Tree .full h g a)
    (hx : x.predicate p) (hy : y.predicate p) : x.normalize p hx = y.normalize p hy := by
  let .intro fuel success := x.normalizeAgreement p hx
  exact p.normalizeAccessibleUnique (y.normalizing p hy).1 (y.reflects p hy) fuel _ success

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
