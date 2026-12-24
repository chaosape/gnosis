import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidatePureStructural
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateQuantifiers

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Conditional candidate inclusion, with the same finite pure theory
    transported to every future world. Linear resources retain multiplicity. -/
def UnderFacts (fs : List (Equational.Fact S N G)) (x y : Predicate h) : Prop :=
  forall {Q H} (k : History S N Q H) (m : Action h k) g,
    x k m g -> y k m (m.context (fs.map Formula.fact) ++ g)

namespace UnderFacts
variable {fs : List (Equational.Fact S N G)}

theorem refl (x : Saturated h) : UnderFacts fs x.predicate x.predicate := by
  intro Q H k m g member
  rw [m.factContext]
  exact Closed.dropFacts x.closed x.natural _ member

/-- Saturation propagates a conditional raw step. The extra tests are moved
    into the continuation, so no object cut is used. -/
theorem closure {x y : Predicate h} (step : UnderFacts fs x (close y)) :
    UnderFacts fs (close x) (close y) := by
  intro Q H k m g member R J l n d c test
  have converted : Tests x l (m.compose n) ((m.compose n).context (fs.map Formula.fact) ++ d) c := by
    intro T L v u q hq
    have hr : close y v ((m.compose n).compose u)
        (((m.compose n).compose u).context (fs.map Formula.fact) ++ q) := step v _ q hq
    have result := hr v (Action.identity v) (u.context d) (u.apply c)
    simp only [Action.contextIdentity, Action.rightIdentity] at result
    have proof := result (test.transport u)
    apply Derives.exchange _ proof
    rw [Action.contextAppend, Action.contextComposition]
    have perm : ((((m.compose n).compose u).context (fs.map Formula.fact) ++ q) ++ u.context d).Perm
        ((q ++ ((m.compose n).compose u).context (fs.map Formula.fact)) ++ u.context d) :=
      List.perm_append_comm.append_right _
    simpa only [List.append_assoc] using perm
  have result := member l n ((m.compose n).context (fs.map Formula.fact) ++ d) c converted
  apply Derives.exchange _ result
  rw [Action.contextAppend, Action.contextComposition]
  have perm : ((n.context g ++ (m.compose n).context (fs.map Formula.fact)) ++ d).Perm
      (((m.compose n).context (fs.map Formula.fact) ++ n.context g) ++ d) :=
    List.perm_append_comm.append_right _
  simpa only [List.append_assoc] using perm

theorem close {x y : Predicate h} (ny : Natural y) (step : UnderFacts fs x y) :
    UnderFacts fs (Candidates.close x) (Candidates.close y) := by
  apply closure
  intro Q H k m g member
  exact enter ny k m _ (step k m g member)

theorem trans {x y : Predicate h} {z : Saturated h}
    (xy : UnderFacts fs x y) (yz : UnderFacts fs y z.predicate) : UnderFacts fs x z.predicate := by
  intro Q H k m g member
  have result := yz k m _ (xy k m g member)
  rw [m.factContext] at result |-
  exact Closed.contractFacts z.closed z.natural _ (by simpa only [List.append_assoc] using result)

theorem reindex {x y : Saturated h} (xy : UnderFacts fs x.predicate y.predicate)
    {Q H} {k : History S N Q H} (m : Action h k) :
    UnderFacts (fs.map (Equational.Fact.substitute m.terms)) (x.reindex m).predicate (y.reindex m).predicate := by
  intro R J l n g member
  have result := xy l (m.compose n) g member
  change y.predicate l (m.compose n) (n.context _ ++ g)
  rw [<- m.factContext, Action.contextComposition]
  exact result

theorem tensor {x y u v : Saturated h} (left : UnderFacts fs x.predicate u.predicate)
    (right : UnderFacts fs y.predicate v.predicate) :
    UnderFacts fs (x.tensor y).predicate (u.tensor v).predicate := by
  apply closure
  intro Q H k m g member
  let .intro d (.intro e (.intro eq (.intro hd he))) := member
  subst g
  have result : (u.tensor v).predicate k m
      ((m.context (fs.map Formula.fact) ++ d) ++ (m.context (fs.map Formula.fact) ++ e)) :=
    tensorIntro u.natural v.natural (left k m d hd) (right k m e he)
  let facts := m.context (fs.map Formula.fact)
  have perm : ((facts ++ d) ++ (facts ++ e)).Perm ((facts ++ facts) ++ (d ++ e)) := by
    have middle : (d ++ facts).Perm (facts ++ d) := List.perm_append_comm
    simpa only [List.append_assoc] using (middle.append_left facts).append_right e
  have grouped : (u.tensor v).predicate k m ((facts ++ facts) ++ (d ++ e)) :=
    closedPerm (u.tensor v).closed (u.tensor v).natural perm result
  change (u.tensor v).predicate k m (facts ++ (d ++ e))
  dsimp only [facts] at grouped |-
  rw [m.factContext] at grouped |-
  exact Closed.contractFacts (u.tensor v).closed (u.tensor v).natural _ grouped

theorem conj {x y u v : Saturated h} (left : UnderFacts fs x.predicate u.predicate)
    (right : UnderFacts fs y.predicate v.predicate) :
    UnderFacts fs (x.conj y).predicate (u.conj v).predicate :=
  fun k m g member => .intro (left k m g member.1) (right k m g member.2)

theorem plus {x y u v : Saturated h} (left : UnderFacts fs x.predicate u.predicate)
    (right : UnderFacts fs y.predicate v.predicate) :
    UnderFacts fs (x.plus y).predicate (u.plus v).predicate := by
  apply UnderFacts.close (unionNatural u.natural v.natural)
  intro Q H k m g member
  exact member.elim (fun hx => .inl (left k m g hx)) (fun hy => .inr (right k m g hy))

theorem bang {x y : Saturated h} (step : UnderFacts fs x.predicate y.predicate) :
    UnderFacts fs x.bang.predicate y.bang.predicate := by
  apply UnderFacts.close (reusableNatural y.natural)
  intro Q H k m g member
  refine .intro ?_ (step k m g member.2)
  rw [m.factContext]
  exact (Reusable.facts _).append member.1

/-- Implication is contravariant in its domain. Both equality uses share
    only the pure theory; the argument and function resources are disjoint. -/
theorem lolli {x y u v : Saturated h} (domain : UnderFacts fs u.predicate x.predicate)
    (codomain : UnderFacts fs y.predicate v.predicate) :
    UnderFacts fs (x.lolli y).predicate (u.lolli v).predicate := by
  apply UnderFacts.close (arrowNatural u.predicate v.predicate)
  intro Q H k m g member R J l n d hd
  have argument := domain l (m.compose n) d hd
  have result := codomain l (m.compose n) _ (member l n _ argument)
  rw [<- List.append_assoc] at result
  rw [(m.compose n).factContext] at result
  have contracted : v.predicate l (m.compose n)
      ((fs.map (Equational.Fact.substitute (m.compose n).terms)).map Formula.fact ++ (d ++ n.context g)) :=
    Closed.contractFacts v.closed v.natural _ (by simpa only [List.append_assoc] using result)
  rw [Action.contextAppend, Action.contextComposition, Action.factContext]
  have perm : ((m.compose n).context (fs.map Formula.fact) ++ d ++ n.context g).Perm
      (d ++ (m.compose n).context (fs.map Formula.fact) ++ n.context g) :=
    List.perm_append_comm.append_right _
  rw [Action.factContext] at perm
  exact closedPerm v.closed v.natural (by simpa only [List.append_assoc] using perm) contracted

theorem universal {i : Indices S N} {f j : Family i h}
    (step : forall {Q H} (k : History S N Q H) (m : Action h k) w,
      UnderFacts (fs.map (Equational.Fact.substitute m.terms)) (f.body k m w).predicate (j.body k m w).predicate) :
    UnderFacts fs f.universal.predicate j.universal.predicate := by
  intro Q H k m g member R J l n w
  have result := step l (m.compose n) w l (Action.identity l) _ (member l n w)
  rw [Action.contextIdentity, <- Action.factContext] at result
  simpa only [Action.contextAppend, Action.contextComposition] using result

theorem existential {i : Indices S N} {f j : Family i h}
    (step : forall {Q H} (k : History S N Q H) (m : Action h k) w,
      UnderFacts (fs.map (Equational.Fact.substitute m.terms)) (f.body k m w).predicate (j.body k m w).predicate) :
    UnderFacts fs f.existential.predicate j.existential.predicate := by
  apply UnderFacts.close (someNatural j)
  intro Q H k m g member
  let .intro w hw := member
  refine .intro w ?_
  have result := step k m w k (Action.identity k) g hw
  rw [Action.contextIdentity, <- Action.factContext] at result
  exact result

end UnderFacts
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
