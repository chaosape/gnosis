import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidatePureStructural
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateReindex
import Lucifer.HigherOrder.Nominal.Equational.TermCongruence

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Equal formal arguments may change; captured terms and predicate labels
    remain identical. The finite pure theory belongs to the target world. -/
structure ArgumentEquality {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (fs : List (Equational.Fact S N H))
    (m n : Action (Binding.History.arguments K h) k) : Prop where
  capturedTerms : @Eq (Substitution S G H)
    (composeSubstitution (captureArguments K G) m.terms) (composeSubstitution (captureArguments K G) n.terms)
  predicates : @Eq (Replacement S N P Q H) m.predicates n.predicates
  terms : forall {s} (v : Var (K ++ G) s), Equational.Entails k.terms fs (.equal (m.terms v) (n.terms v))

namespace ArgumentEquality
variable {P Q R G H J K} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
  {fs : List (Equational.Fact S N H)} {m n : Action (Binding.History.arguments K h) k}

theorem refl (fs : List (Equational.Fact S N H)) (m : Action (Binding.History.arguments K h) k) :
    ArgumentEquality fs m m := .mk rfl rfl (fun _ => .refl _)

theorem symm (p : ArgumentEquality fs m n) : ArgumentEquality fs n m :=
  .mk p.capturedTerms.symm p.predicates.symm (fun v => .symm (p.terms v))

theorem captures (p : ArgumentEquality fs m n) :
    (Action.dropArguments h K).compose m = (Action.dropArguments h K).compose n := by
  apply Action.ext p.capturedTerms
  change @Eq (Replacement S N P Q H)
    (Replacement.compose (Replacement.identity P (K ++ G)) m.terms m.predicates)
    (Replacement.compose (Replacement.identity P (K ++ G)) n.terms n.predicates)
  rw [Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity,
    Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity, p.predicates]

theorem ofCaptures (captured : (Action.dropArguments h K).compose m = (Action.dropArguments h K).compose n)
    (related : forall {s} (v : Var (K ++ G) s), Equational.Entails k.terms fs (.equal (m.terms v) (n.terms v))) :
    ArgumentEquality fs m n where
  capturedTerms := congrArg (fun a : Action h k => @a.terms) captured
  predicates := by
    have result := congrArg (fun a : Action h k => @a.predicates) captured
    change @Eq (Replacement S N P Q H)
      (Replacement.compose (Replacement.identity P (K ++ G)) m.terms m.predicates)
      (Replacement.compose (Replacement.identity P (K ++ G)) n.terms n.predicates) at result
    simpa only [Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity] using result
  terms := related

theorem transport (p : ArgumentEquality fs m n) (u : Action k l) :
    ArgumentEquality (fs.map (Equational.Fact.substitute u.terms)) (m.compose u) (n.compose u) :=
  .ofCaptures (by rw [<- Action.associative, <- Action.associative, p.captures])
    (fun v => u.assumedFactTransport (p.terms v))

/-- Reindexing a parameter does not turn a formal argument into a capture. -/
theorem reindex {T L} {v : History S N T L} (u : Action v h)
    (p : ArgumentEquality fs m n) :
    ArgumentEquality fs ((u.liftArguments K).compose m) ((u.liftArguments K).compose n) :=
  .ofCaptures (by rw [<- Action.associative, <- Action.associative, Action.dropLift,
      Action.associative, Action.associative, p.captures])
    (fun z => Equational.Entails.termSubstitution m.terms n.terms ((u.liftArguments K).terms z) p.terms)

end ArgumentEquality

namespace Candidates
variable {P G K} {h : History S N P G}

/-- Equality transport spends only the explicitly supplied pure facts. It
    never changes or contracts any occurrence of a linear resource. -/
def RespectsArguments (x : Predicate (Binding.History.arguments K h)) : Prop :=
  forall {Q H} (k : History S N Q H) (m n : Action (Binding.History.arguments K h) k)
    (fs : List (Equational.Fact S N H)), ArgumentEquality fs m n ->
    forall g, x k m g -> x k n (fs.map Formula.fact ++ g)

theorem proofRespectsArguments (a : Formula S N P (K ++ G)) :
    RespectsArguments (proofCandidate (h := Binding.History.arguments K h) a).predicate := by
  intro Q H k m n fs eq g member
  apply Derives.rewrite (a := m.apply a) _ member
  change InstanceEquality k fs ((a.substitute m.terms).replace m.predicates)
    ((a.substitute n.terms).replace n.predicates)
  rw [<- eq.predicates]
  exact .substitute a m.terms n.terms m.predicates eq.terms

/-- A raw equality step may land in the saturated predicate. Continuation
    saturation then propagates that step to every saturated member. -/
theorem closeRespectsArguments {x : Predicate (Binding.History.arguments K h)}
    (step : forall {Q H} (k : History S N Q H) (m n : Action (Binding.History.arguments K h) k)
      (fs : List (Equational.Fact S N H)), ArgumentEquality fs m n ->
      forall g, x k m g -> close x k n (fs.map Formula.fact ++ g)) :
    RespectsArguments (close x) := by
  intro Q H k m n fs related g member R J l u d c test
  let es := fs.map (Equational.Fact.substitute u.terms)
  have converted : Tests x l (m.compose u) (es.map Formula.fact ++ d) c := by
    intro T L v z q hq
    have hr : close x v ((n.compose u).compose z)
        ((es.map (Equational.Fact.substitute z.terms)).map Formula.fact ++ q) :=
      step v _ _ (es.map (Equational.Fact.substitute z.terms))
      ((related.transport u).transport z) q hq
    have result := hr v (Action.identity v) (z.context d) (z.apply c)
    simp only [Action.contextIdentity, Action.rightIdentity] at result
    have proof := result (test.transport z)
    apply Derives.exchange _ proof
    rw [Action.contextAppend, Action.factContext]
    simp only [List.append_assoc]
    simpa only [List.append_assoc] using (List.perm_append_comm.append_right _)
  have result := member l u (es.map Formula.fact ++ d) c converted
  apply Derives.exchange _ result
  simp only [Action.contextAppend, Action.factContext, List.append_assoc]
  have perm : (u.context g ++ es.map Formula.fact ++ d).Perm
      (es.map Formula.fact ++ u.context g ++ d) := List.perm_append_comm.append_right d
  simpa only [List.append_assoc, es] using perm

theorem RespectsArguments.reindex {x : Saturated (Binding.History.arguments K h)}
    (rx : RespectsArguments x.predicate) {Q H} {k : History S N Q H} (u : Action h k) :
    RespectsArguments (x.reindex (u.liftArguments K)).predicate := by
  intro R J l m n fs related g member
  exact rx l _ _ fs (related.reindex u) g member

end Candidates
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
