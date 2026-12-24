import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateOperations
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateQuantifiers

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem dropReusable (x : Saturated h) {Q H} {k : History S N Q H} {m : Action h k}
    {es : Context S N Q H} (reuse : Reusable es) {g} (member : x.predicate k m g) :
    x.predicate k m (es ++ g) := by
  apply x.closed
  intro R J l n d c test
  have result := Derives.weakenMany (n.reusable reuse) (test.here (x.natural m n g member))
  simpa only [Action.contextAppend, List.append_assoc] using result

theorem contractReusable (x : Saturated h) {Q H} {k : History S N Q H} {m : Action h k}
    {es : Context S N Q H} (reuse : Reusable es) {g}
    (member : x.predicate k m (es ++ es ++ g)) : x.predicate k m (es ++ g) := by
  apply x.closed
  intro R J l n d c test
  have result := test.here (x.natural m n _ member)
  simp only [Action.contextAppend, List.append_assoc] at result
  have contracted := Derives.contractMany (n.reusable reuse) (d := n.context g ++ d)
    (by simpa only [List.append_assoc] using result)
  simpa only [Action.contextAppend, List.append_assoc] using contracted

/-- Conditional candidate inclusion, with an explicit reusable context
    transported to every future world. Linear resources retain multiplicity. -/
def UnderContext (es : Context S N P G) (x y : Predicate h) : Prop :=
  forall {Q H} (k : History S N Q H) (m : Action h k) g,
    x k m g -> y k m (m.context (es) ++ g)

namespace UnderContext
variable {es : Context S N P G}

theorem refl (reuse : Reusable es) (x : Saturated h) : UnderContext es x.predicate x.predicate := by
  intro Q H k m g member
  exact dropReusable x (m.reusable reuse) member

/-- Saturation propagates a conditional raw step. The extra tests are moved
    into the continuation, so no object cut is used. -/
theorem closure {x y : Predicate h} (step : UnderContext es x (close y)) :
    UnderContext es (close x) (close y) := by
  intro Q H k m g member R J l n d c test
  have converted : Tests x l (m.compose n) ((m.compose n).context (es) ++ d) c := by
    intro T L v u q hq
    have hr : close y v ((m.compose n).compose u)
        (((m.compose n).compose u).context (es) ++ q) := step v _ q hq
    have result := hr v (Action.identity v) (u.context d) (u.apply c)
    simp only [Action.contextIdentity, Action.rightIdentity] at result
    have proof := result (test.transport u)
    apply Derives.exchange _ proof
    rw [Action.contextAppend, Action.contextComposition]
    have perm : ((((m.compose n).compose u).context (es) ++ q) ++ u.context d).Perm
        ((q ++ ((m.compose n).compose u).context (es)) ++ u.context d) :=
      List.perm_append_comm.append_right _
    simpa only [List.append_assoc] using perm
  have result := member l n ((m.compose n).context (es) ++ d) c converted
  apply Derives.exchange _ result
  rw [Action.contextAppend, Action.contextComposition]
  have perm : ((n.context g ++ (m.compose n).context (es)) ++ d).Perm
      (((m.compose n).context (es) ++ n.context g) ++ d) :=
    List.perm_append_comm.append_right _
  simpa only [List.append_assoc] using perm

theorem close {x y : Predicate h} (ny : Natural y) (step : UnderContext es x y) :
    UnderContext es (Candidates.close x) (Candidates.close y) := by
  apply closure
  intro Q H k m g member
  exact enter ny k m _ (step k m g member)

theorem trans (reuse : Reusable es) {x y : Predicate h} {z : Saturated h}
    (xy : UnderContext es x y) (yz : UnderContext es y z.predicate) : UnderContext es x z.predicate := by
  intro Q H k m g member
  have result := yz k m _ (xy k m g member)
  exact contractReusable z (m.reusable reuse) (by simpa only [List.append_assoc] using result)

theorem reindex {x y : Saturated h} (xy : UnderContext es x.predicate y.predicate)
    {Q H} {k : History S N Q H} (m : Action h k) :
    UnderContext (m.context es) (x.reindex m).predicate (y.reindex m).predicate := by
  intro R J l n g member
  have result := xy l (m.compose n) g member
  change y.predicate l (m.compose n) (n.context _ ++ g)
  rw [Action.contextComposition]
  exact result

theorem tensor (reuse : Reusable es) {x y u v : Saturated h} (left : UnderContext es x.predicate u.predicate)
    (right : UnderContext es y.predicate v.predicate) :
    UnderContext es (x.tensor y).predicate (u.tensor v).predicate := by
  apply closure
  intro Q H k m g member
  let .intro d (.intro e (.intro eq (.intro hd he))) := member
  subst g
  have result : (u.tensor v).predicate k m
      ((m.context (es) ++ d) ++ (m.context (es) ++ e)) :=
    tensorIntro u.natural v.natural (left k m d hd) (right k m e he)
  let facts := m.context (es)
  have perm : ((facts ++ d) ++ (facts ++ e)).Perm ((facts ++ facts) ++ (d ++ e)) := by
    have middle : (d ++ facts).Perm (facts ++ d) := List.perm_append_comm
    simpa only [List.append_assoc] using (middle.append_left facts).append_right e
  have grouped : (u.tensor v).predicate k m ((facts ++ facts) ++ (d ++ e)) :=
    closedPerm (u.tensor v).closed (u.tensor v).natural perm result
  change (u.tensor v).predicate k m (facts ++ (d ++ e))
  dsimp only [facts] at grouped |-
  exact contractReusable (u.tensor v) (m.reusable reuse) grouped

theorem conj {x y u v : Saturated h} (left : UnderContext es x.predicate u.predicate)
    (right : UnderContext es y.predicate v.predicate) :
    UnderContext es (x.conj y).predicate (u.conj v).predicate :=
  fun k m g member => .intro (left k m g member.1) (right k m g member.2)

theorem plus {x y u v : Saturated h} (left : UnderContext es x.predicate u.predicate)
    (right : UnderContext es y.predicate v.predicate) :
    UnderContext es (x.plus y).predicate (u.plus v).predicate := by
  apply UnderContext.close (unionNatural u.natural v.natural)
  intro Q H k m g member
  exact member.elim (fun hx => .inl (left k m g hx)) (fun hy => .inr (right k m g hy))

theorem bang (reuse : Reusable es) {x y : Saturated h} (step : UnderContext es x.predicate y.predicate) :
    UnderContext es x.bang.predicate y.bang.predicate := by
  apply UnderContext.close (reusableNatural y.natural)
  intro Q H k m g member
  refine .intro ?_ (step k m g member.2)
  exact (m.reusable reuse).append member.1

/-- Implication is contravariant in its domain. Both uses share
    only the reusable context; the argument and function resources are disjoint. -/
theorem lolli (reuse : Reusable es) {x y u v : Saturated h} (domain : UnderContext es u.predicate x.predicate)
    (codomain : UnderContext es y.predicate v.predicate) :
    UnderContext es (x.lolli y).predicate (u.lolli v).predicate := by
  apply UnderContext.close (arrowNatural u.predicate v.predicate)
  intro Q H k m g member R J l n d hd
  have argument := domain l (m.compose n) d hd
  have result := codomain l (m.compose n) _ (member l n _ argument)
  rw [<- List.append_assoc] at result
  have contracted : v.predicate l (m.compose n) ((m.compose n).context es ++ (d ++ n.context g)) :=
    contractReusable v ((m.compose n).reusable reuse) (by simpa only [List.append_assoc] using result)
  rw [Action.contextAppend, Action.contextComposition]
  have perm : ((m.compose n).context (es) ++ d ++ n.context g).Perm
      (d ++ (m.compose n).context (es) ++ n.context g) :=
    List.perm_append_comm.append_right _
  exact closedPerm v.closed v.natural (by simpa only [List.append_assoc] using perm) contracted

theorem universal {i : Indices S N} {f j : Family i h}
    (step : forall {Q H} (k : History S N Q H) (m : Action h k) w,
      UnderContext (m.context es) (f.body k m w).predicate (j.body k m w).predicate) :
    UnderContext es f.universal.predicate j.universal.predicate := by
  intro Q H k m g member R J l n w
  have result := step l (m.compose n) w l (Action.identity l) _ (member l n w)
  rw [Action.contextIdentity] at result
  simpa only [Action.contextAppend, Action.contextComposition] using result

theorem existential {i : Indices S N} {f j : Family i h}
    (step : forall {Q H} (k : History S N Q H) (m : Action h k) w,
      UnderContext (m.context es) (f.body k m w).predicate (j.body k m w).predicate) :
    UnderContext es f.existential.predicate j.existential.predicate := by
  apply UnderContext.close (someNatural j)
  intro Q H k m g member
  let .intro w hw := member
  refine .intro w ?_
  have result := step k m w k (Action.identity k) g hw
  rw [Action.contextIdentity] at result
  exact result

end UnderContext
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
