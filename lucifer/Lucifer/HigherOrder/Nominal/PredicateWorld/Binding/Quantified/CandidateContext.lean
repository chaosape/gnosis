import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateInstances

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G Q H} {k : History S N Q H}

def contextExpression : Context S N P G -> Expression S N P G
  | [] => Expression.unit
  | a :: g => (interpretation a).tensor (contextExpression g)

def context (e : Assignment k P G) (g : Context S N P G) : Predicate k := (contextExpression g).eval e |>.predicate

theorem contextClosed (e : Assignment k P G) (g : Context S N P G) : Closed (context e g) := ((contextExpression g).eval e).closed
theorem contextNatural (e : Assignment k P G) (g : Context S N P G) : Natural (context e g) := ((contextExpression g).eval e).natural

theorem contextNil (e : Assignment k P G) : @Eq (Predicate k) (context e []) unit.predicate := rfl
theorem contextCons (e : Assignment k P G) (a : Formula S N P G) (g : Context S N P G) :
    @Eq (Predicate k) (context e (a :: g)) (tensor ((interpretation a).eval e).predicate (context e g)) := rfl

theorem contextSingleton (e : Assignment k P G) (a : Formula S N P G) :
    @Eq (Predicate k) (context e [a]) ((interpretation a).eval e).predicate := by
  rw [contextCons, contextNil, tensorComm ((interpretation a).eval e).natural unit.natural,
    tensorUnit ((interpretation a).eval e).closed ((interpretation a).eval e).natural]

theorem contextAppend (e : Assignment k P G) (g d : Context S N P G) :
    @Eq (Predicate k) (context e (g ++ d)) (tensor (context e g) (context e d)) := by
  induction g with
  | nil => exact (tensorUnit (contextClosed e d) (contextNatural e d)).symm
  | cons a g ih =>
    simp only [List.cons_append, contextCons, ih,
      tensorAssoc ((interpretation a).eval e).natural (contextNatural e g) (contextNatural e d)]

theorem contextPerm (e : Assignment k P G) {g d : Context S N P G} (p : g.Perm d) :
    @Eq (Predicate k) (context e g) (context e d) := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [contextCons, ih]
  | swap a b g =>
    simp only [contextCons]
    rw [<- tensorAssoc ((interpretation b).eval e).natural ((interpretation a).eval e).natural (contextNatural e g),
      tensorComm ((interpretation b).eval e).natural ((interpretation a).eval e).natural,
      tensorAssoc ((interpretation a).eval e).natural ((interpretation b).eval e).natural (contextNatural e g)]
  | trans _ _ ih jh => exact ih.trans jh

theorem contextMember (e : Assignment k P G) (he : e.Represented) (g : Context S N P G)
    {R J} (l : History S N R J) (m : Action k l) : context e g l m (g.map (fun a => m.apply (e.apply a))) := by
  induction g with
  | nil => exact enter emptyNatural l m [] rfl
  | cons a g ih =>
    exact @tensorIntro S N Q H k ((interpretation a).eval e).predicate (context e g)
      ((interpretation a).eval e).natural (contextNatural e g) R J l m [m.apply (e.apply a)] _
      ((interpretationRepresents a e he).identity l m) ih

theorem contextReusable (e : Assignment k P G) {g : Context S N P G} (h : Reusable g) :
    Included (context e g) (bang (context e g)) := by
  induction g with
  | nil => exact bangUnit
  | cons a g ih =>
    have lift : Included ((interpretation a).eval e).predicate (bang ((interpretation a).eval e).predicate) := by
      cases h a (.head _) with
      | inl boxed =>
        let .intro b hb := boxed
        subst a
        exact @bangDig S N Q H k ((interpretation b).eval e).predicate ((interpretation b).eval e).natural
      | inr pure =>
        let .intro f hf := pure
        subst a
        rw [interpretationFact]
        exact @factBang S N Q H k (f.substitute e.terms)
    intro R J l m d hd
    exact bangMul ((interpretation a).eval e).natural (contextNatural e g) l m d
      (tensorMono lift (ih h.tail) l m d hd)

theorem contextHere {R J} {l : History S N R J} (e : Assignment k P G) (m : Action k l)
    (g : Context S N P G) (d : Context S N R J) :
    context (e.transport m) g l (Action.identity l) d = context e g l m d := evaluationHere (contextExpression g) e m d

theorem interpretationWeakenTerm {s} (a : Formula S N P G) (e : Assignment k P G) (t : Term S H s) :
    (interpretation (a.substitute (weakeningSubstitution s))).eval (e.term t) = (interpretation a).eval e := by
  rw [interpretationSubstitute]
  rfl

theorem interpretationWeakenPredicate {K} (a : Formula S N P G) (e : Assignment k P G) (p : Parameter k K) :
    (interpretation (a.rename (fun i => .there i))).eval (e.predicate p) = (interpretation a).eval e := by
  rw [interpretationRename]
  rfl

theorem contextWeakenTerm {s} (e : Assignment k P G) (t : Term S H s) (g : Context S N P G) :
    @Eq (Predicate k) (context (e.term t) (weakenTerm s g)) (context e g) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change @Eq (Predicate k) (tensor ((interpretation (a.substitute (weakeningSubstitution s))).eval (e.term t)).predicate (context (e.term t) (weakenTerm s g))) _
    rw [interpretationWeakenTerm, ih]
    rfl

theorem contextWeakenPredicate {K} (e : Assignment k P G) (p : Parameter k K) (g : Context S N P G) :
    @Eq (Predicate k) (context (e.predicate p) (weakenPredicate K g)) (context e g) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change @Eq (Predicate k) (tensor ((interpretation (a.rename (fun i => .there i))).eval (e.predicate p)).predicate (context (e.predicate p) (weakenPredicate K g))) _
    rw [interpretationWeakenPredicate, ih]
    rfl
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
