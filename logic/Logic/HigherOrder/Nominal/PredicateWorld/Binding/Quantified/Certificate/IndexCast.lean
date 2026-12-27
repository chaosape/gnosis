import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Termination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Change only the indexed context and conclusion of a certificate. The
    equality arguments contain no logical evidence and are eliminated before
    any operational argument. -/
def Tree.retype {mode P G} {h : History S N P G}
    {g g' : Context S N P G} {c c' : Formula S N P G}
    (contextEq : g = g') (conclusionEq : c = c')
    (p : Tree mode h g c) : Tree mode h g' c' := by
  subst g'
  subst c'
  exact p

theorem Tree.retype_check {mode P G} {h : History S N P G}
    {g g' : Context S N P G} {c c' : Formula S N P G}
    (contextEq : g = g') (conclusionEq : c = c') (p : Tree mode h g c) :
    (p.retype contextEq conclusionEq).check = p.check := by
  subst g'
  subst c'
  rfl

theorem Tree.retype_hasCut {mode P G} {h : History S N P G}
    {g g' : Context S N P G} {c c' : Formula S N P G}
    (contextEq : g = g') (conclusionEq : c = c') (p : Tree mode h g c) :
    (p.retype contextEq conclusionEq).hasCut = p.hasCut := by
  subst g'
  subst c'
  rfl

/-- The actual sweeper observes the indexed proof data and not the route by
    which equal indices were identified. -/
theorem Tree.retype_sweep {P G} {h : History S N P G}
    {g g' : Context S N P G} {c c' : Formula S N P G}
    (contextEq : g = g') (conclusionEq : c = c') (p : Tree .full h g c) :
    (p.retype contextEq conclusionEq).sweep.val =
      (p.sweep.val).retype contextEq conclusionEq := by
  subst g'
  subst c'
  rfl

theorem Tree.retype_reduce {P G} {h : History S N P G}
    {g g' : Context S N P G} {c c' : Formula S N P G}
    (contextEq : g = g') (conclusionEq : c = c')
    (fuel : Nat) (p : Tree .full h g c) :
    ((p.retype contextEq conclusionEq).reduce fuel).val =
      ((p.reduce fuel).val).retype contextEq conclusionEq := by
  subst g'
  subst c'
  rfl

theorem Tree.retype_terminates_iff {P G} {h : History S N P G}
    {g g' : Context S N P G} {c c' : Formula S N P G}
    (contextEq : g = g') (conclusionEq : c = c') (p : Tree .full h g c) :
    Terminates (p.retype contextEq conclusionEq) <-> Terminates p := by
  subst g'
  subst c'
  rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
