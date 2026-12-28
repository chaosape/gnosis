import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConstructorTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- The actual principal term-universal step instantiates the evaluated
    producer. It does not first substitute into an active source body. -/
theorem universalTermPrincipal {g d} {s : Ty S.arity} {a : Formula S N P (s :: G)} {c : Formula S N P G}
    (p : Tree .full (.ordinary s h) (weakenTerm s g) a) (t : Term S G s)
    (q : Tree .full h (a.instantiateTerm t :: d) c)
    (hp : p.hasCut = false) (hq : q.hasCut = false) :
    (Tree.cut (.allR p) (.allL t q)).sweep.val = .cut (p.universalTermInstance t).tree q := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, Bool.false_eq_true, dite_false]
  rfl

theorem existentialTermPrincipal {g d} {s : Ty S.arity} {a : Formula S N P (s :: G)} {c : Formula S N P G} (t : Term S G s)
    (p : Tree .full h g (a.instantiateTerm t))
    (q : Tree .full (.ordinary s h) (a :: weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (hp : p.hasCut = false) (hq : q.hasCut = false) :
    (Tree.cut (.exR t p) (.exL q)).sweep.val = .cut p (q.existentialTermInstance t).tree := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, Bool.false_eq_true, dite_false]
  rfl

/-- The witness may contain captured terms and further predicate binders.
    No formula-size decrease is asserted or needed for this equation. -/
theorem universalPredicatePrincipal {g d} {K : List (Ty S.arity)} {a : Formula S N (K :: P) G} {c : Formula S N P G}
    (p : Tree .full (.predicate K h) (weakenPredicate K g) a)
    (v : Formula S N P (K ++ G)) (q : Tree .full h (a.instantiatePredicate v :: d) c)
    (hp : p.hasCut = false) (hq : q.hasCut = false) :
    (Tree.cut (.allPredR p) (.allPredL v q)).sweep.val = .cut (p.universalPredicateInstance v).tree q := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, Bool.false_eq_true, dite_false]
  rfl

theorem existentialPredicatePrincipal {g d} {K : List (Ty S.arity)} {a : Formula S N (K :: P) G} {c : Formula S N P G} (v : Formula S N P (K ++ G))
    (p : Tree .full h g (a.instantiatePredicate v))
    (q : Tree .full (.predicate K h) (a :: weakenPredicate K d) (c.rename (fun i => .there i)))
    (hp : p.hasCut = false) (hq : q.hasCut = false) :
    (Tree.cut (.exPredR v p) (.exPredL q)).sweep.val = .cut p (q.existentialPredicateInstance v).tree := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, Bool.false_eq_true, dite_false]
  rfl

/-- Finite evaluation of premises is compatible with the enclosing cut.
    This law allows premises at different eigenhistories. No transport law
    or global termination premise is assumed. -/
theorem unaryCutReduce_iff {Q R H J} {k : History S N Q H} {j : History S N R J}
    {pg qg g d pa qa a c}
    (u : UnarySweep k h pg g pa a) (v : UnarySweep j h qg (a :: d) qa c)
    (p : Tree .full k pg pa) (q : Tree .full j qg qa) (n m : Nat)
    (done : (p.reduce n).val.hasCut = false) :
    Terminates (.cut (u.apply p) (v.apply q)) <->
      Terminates (.cut (u.apply (p.reduce n).val) (v.apply (q.reduce m).val)) := by
  have first := (cutReduceLeftTerminates_iff (u.apply p) (v.apply q) n).symm
  rw [u.reduce] at first
  have no : (u.apply (p.reduce n).val).hasCut = false := (u.hasCut _).trans done
  have second := (cutReduceRightTerminates_iff (u.apply (p.reduce n).val) (v.apply q) m
    (terminatesOfCutFree _ no)).symm
  rw [v.reduce] at second
  exact first.trans second

/-- These equivalences identify the exact residual obligation for active
    quantified premises. The residual contains an instance of the cut-free
    body, not the result of reducing the original instance. They do not assume
    or prove a candidate substitution lemma. -/
theorem universalTermTerminates_iff {g d} {s : Ty S.arity} {a : Formula S N P (s :: G)} {c : Formula S N P G}
    (p : Tree .full (.ordinary s h) (weakenTerm s g) a) (t : Term S G s)
    (q : Tree .full h (a.instantiateTerm t :: d) c) (n m : Nat)
    (hp : (p.reduce n).val.hasCut = false) (hq : (q.reduce m).val.hasCut = false) :
    Terminates (.cut (.allR p) (.allL t q)) <->
      Terminates (.cut ((p.reduce n).val.universalTermInstance t).tree (q.reduce m).val) := by
  have evaluated := unaryCutReduce_iff UnarySweep.allR (UnarySweep.allL t) p q n m hp
  apply evaluated.trans
  have step := (nextTerminates_iff (p := .cut (.allR (p.reduce n).val)
    (.allL t (q.reduce m).val)) (.intro rfl rfl)).symm
  rw [universalTermPrincipal _ _ _ hp hq] at step
  exact step

theorem existentialTermTerminates_iff {g d} {s : Ty S.arity} {a : Formula S N P (s :: G)} {c : Formula S N P G} (t : Term S G s)
    (p : Tree .full h g (a.instantiateTerm t))
    (q : Tree .full (.ordinary s h) (a :: weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))) (n m : Nat)
    (hp : (p.reduce n).val.hasCut = false) (hq : (q.reduce m).val.hasCut = false) :
    Terminates (.cut (.exR t p) (.exL q)) <->
      Terminates (.cut (p.reduce n).val ((q.reduce m).val.existentialTermInstance t).tree) := by
  have evaluated := unaryCutReduce_iff (UnarySweep.exR t) UnarySweep.exL p q n m hp
  apply evaluated.trans
  have step := (nextTerminates_iff (p := .cut (.exR t (p.reduce n).val)
    (.exL (q.reduce m).val)) (.intro rfl rfl)).symm
  rw [existentialTermPrincipal _ _ _ hp hq] at step
  exact step

theorem universalPredicateTerminates_iff {g d} {K : List (Ty S.arity)} {a : Formula S N (K :: P) G} {c : Formula S N P G}
    (p : Tree .full (.predicate K h) (weakenPredicate K g) a)
    (v : Formula S N P (K ++ G)) (q : Tree .full h (a.instantiatePredicate v :: d) c)
    (n m : Nat) (hp : (p.reduce n).val.hasCut = false) (hq : (q.reduce m).val.hasCut = false) :
    Terminates (.cut (.allPredR p) (.allPredL v q)) <->
      Terminates (.cut ((p.reduce n).val.universalPredicateInstance v).tree (q.reduce m).val) := by
  have evaluated := unaryCutReduce_iff UnarySweep.allPredR (UnarySweep.allPredL v) p q n m hp
  apply evaluated.trans
  have step := (nextTerminates_iff (p := .cut (.allPredR (p.reduce n).val)
    (.allPredL v (q.reduce m).val)) (.intro rfl rfl)).symm
  rw [universalPredicatePrincipal _ _ _ hp hq] at step
  exact step

theorem existentialPredicateTerminates_iff {g d} {K : List (Ty S.arity)} {a : Formula S N (K :: P) G} {c : Formula S N P G} (v : Formula S N P (K ++ G))
    (p : Tree .full h g (a.instantiatePredicate v))
    (q : Tree .full (.predicate K h) (a :: weakenPredicate K d) (c.rename (fun i => .there i)))
    (n m : Nat) (hp : (p.reduce n).val.hasCut = false) (hq : (q.reduce m).val.hasCut = false) :
    Terminates (.cut (.exPredR v p) (.exPredL q)) <->
      Terminates (.cut (p.reduce n).val ((q.reduce m).val.existentialPredicateInstance v).tree) := by
  have evaluated := unaryCutReduce_iff (UnarySweep.exPredR v) UnarySweep.exPredL p q n m hp
  apply evaluated.trans
  have step := (nextTerminates_iff (p := .cut (.exPredR v (p.reduce n).val)
    (.exPredL (q.reduce m).val)) (.intro rfl rfl)).symm
  rw [existentialPredicatePrincipal _ _ _ hp hq] at step
  exact step

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
