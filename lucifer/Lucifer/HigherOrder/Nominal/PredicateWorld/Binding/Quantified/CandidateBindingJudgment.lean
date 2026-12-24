import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateJudgment

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {world : History S N P G}

theorem Realizes.allRight {s} {a : Formula S N P (s :: G)} {g : Context S N P G}
    (h : Realizes (.ordinary s world) (weakenTerm s g) a) : Realizes world g (.all s a) := by
  intro Q H k e ea he R J l m d hd T L v n t
  change Term S L s at t
  apply h ((e.transport (m.compose n)).term t)
    ((ea.transport _).term t)
    (Assignment.representedTerm (Assignment.representedTransport @he _) t) v (Action.identity v)
  rw [predicateEq (contextWeakenTerm _ t g), contextHere]
  exact contextNatural e g m n d hd

theorem Realizes.allLeft {s} {a : Formula S N P (s :: G)} {g : Context S N P G} {c}
    (t : Term S G s) (h : Realizes world (a.instantiateTerm t :: g) c) : Realizes world (.all s a :: g) c := by
  intro Q H k e ea he R J l m d hd
  apply h e ea he l m d
  refine tensorMono ?_ (fun _ _ _ v => v) l m d hd
  intro T L v n f hf
  have inst := everyHere hf (subst (e.transport n).terms t)
  change ((interpretation a).eval ((e.transport n).term (subst (e.transport n).terms t))).predicate v (Action.identity v) f at inst
  rw [<- interpretationInstantiateTerm, evaluationHere] at inst
  exact inst

theorem Realizes.exRight {s} {a : Formula S N P (s :: G)} {g : Context S N P G}
    (t : Term S G s) (h : Realizes world g (a.instantiateTerm t)) : Realizes world g (.ex s a) := by
  intro Q H k e ea he R J l m d hd
  apply enter (someNatural _)
  refine .intro (subst (e.transport m).terms t) ?_
  have inst := (evaluationHere (interpretation (a.instantiateTerm t)) e m d).mpr (h e ea he l m d hd)
  rw [interpretationInstantiateTerm] at inst
  exact inst

theorem Realizes.exLeft {s} {a : Formula S N P (s :: G)} {g : Context S N P G} {c}
    (h : Realizes (.ordinary s world) (a :: weakenTerm s g) (c.substitute (weakeningSubstitution s))) : Realizes world (.ex s a :: g) c := by
  intro Q H k e ea he
  apply tensorElim ((interpretation c).eval e).closed
  intro R J l m d f hd hf
  apply appendLeft ((interpretation c).eval e).closed _ hd
  intro T L v n q hq
  let .intro t ht := hq
  change Term S L s at t
  let ev := e.transport (m.compose n)
  have tail : context (ev.term t) (weakenTerm s g) v (Action.identity v) (n.context f) := by
    rw [predicateEq (contextWeakenTerm ev t g), contextHere]
    exact contextNatural e g m n f hf
  have result := h (ev.term t) ((ea.transport _).term t) (Assignment.representedTerm (Assignment.representedTransport @he _) t)
    v (Action.identity v) (q ++ n.context f)
    (tensorIntro ((interpretation a).eval (ev.term t)).natural (contextNatural (ev.term t) (weakenTerm s g)) ht tail)
  rw [interpretationWeakenTerm] at result
  exact (evaluationHere (interpretation c) e (m.compose n) _).mp result

theorem Realizes.allPredicateRight {K} {a : Formula S N (K :: P) G} {g : Context S N P G}
    (h : Realizes (.predicate K world) (weakenPredicate K g) a) : Realizes world g (.allPred K a) := by
  intro Q H k e ea he R J l m d hd T L v n p
  change Parameter v K at p
  apply h ((e.transport (m.compose n)).predicate p)
    ((ea.transport _).predicate p)
    (Assignment.representedPredicate (Assignment.representedTransport @he _) p) v (Action.identity v)
  rw [predicateEq (contextWeakenPredicate _ p g), contextHere]
  exact contextNatural e g m n d hd

theorem Realizes.allPredicateLeft {K} {a : Formula S N (K :: P) G} {g : Context S N P G} {c}
    (value : Formula S N P (K ++ G)) (h : Realizes world (a.instantiatePredicate value :: g) c) : Realizes world (.allPred K a :: g) c := by
  intro Q H k e ea he R J l m d hd
  apply h e ea he l m d
  refine tensorMono ?_ (fun _ _ _ v => v) l m d hd
  intro T L v n f hf
  let p := (e.transport n).parameter (Assignment.representedTransport @he _) value
  have inst := everyHere hf p
  change ((interpretation a).eval ((e.transport n).predicate p)).predicate v (Action.identity v) f at inst
  rw [<- interpretationInstantiatePredicate a value (e.transport n) (Assignment.representedTransport @he _), evaluationHere] at inst
  exact inst

theorem Realizes.exPredicateRight {K} {a : Formula S N (K :: P) G} {g : Context S N P G}
    (value : Formula S N P (K ++ G)) (h : Realizes world g (a.instantiatePredicate value)) : Realizes world g (.exPred K a) := by
  intro Q H k e ea he R J l m d hd
  apply enter (someNatural _)
  refine .intro ((e.transport m).parameter (Assignment.representedTransport @he _) value) ?_
  have inst := (evaluationHere (interpretation (a.instantiatePredicate value)) e m d).mpr (h e ea he l m d hd)
  rw [interpretationInstantiatePredicate a value (e.transport m) (Assignment.representedTransport @he _)] at inst
  exact inst

theorem Realizes.exPredicateLeft {K} {a : Formula S N (K :: P) G} {g : Context S N P G} {c}
    (h : Realizes (.predicate K world) (a :: weakenPredicate K g) (c.rename (fun i => .there i))) : Realizes world (.exPred K a :: g) c := by
  intro Q H k e ea he
  apply tensorElim ((interpretation c).eval e).closed
  intro R J l m d f hd hf
  apply appendLeft ((interpretation c).eval e).closed _ hd
  intro T L v n q hq
  let .intro p hp := hq
  change Parameter v K at p
  let ev := e.transport (m.compose n)
  have tail : context (ev.predicate p) (weakenPredicate K g) v (Action.identity v) (n.context f) := by
    rw [predicateEq (contextWeakenPredicate ev p g), contextHere]
    exact contextNatural e g m n f hf
  have result := h (ev.predicate p) ((ea.transport _).predicate p) (Assignment.representedPredicate (Assignment.representedTransport @he _) p)
    v (Action.identity v) (q ++ n.context f)
    (tensorIntro ((interpretation a).eval (ev.predicate p)).natural (contextNatural (ev.predicate p) (weakenPredicate K g)) hp tail)
  rw [interpretationWeakenPredicate] at result
  exact (evaluationHere (interpretation c) e (m.compose n) _).mp result

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
