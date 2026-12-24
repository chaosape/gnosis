import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateLabels

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

theorem dropTermApply {P G} (h : History S N P G) (s : Ty S.arity) (a : Formula S N P G) :
    (Action.ofMap (.dropOrdinary h s)).apply a = a.substitute (weakeningSubstitution s) := by
  change (a.substitute (weakeningSubstitution s)).replace (Replacement.identity P (s :: G)) = _
  exact Formula.replaceIdentity _

theorem dropPredicateApply {P G} (h : History S N P G) (K : List (Ty S.arity)) (a : Formula S N P G) :
    (Action.ofMap (.dropPredicate h K)).apply a = a.rename (fun i => .there i) := by
  change (a.substitute (Lucifer.HigherOrder.Quantified.identitySubstitution G)).replace
    (Replacement.rename (fun i => .there i) (Replacement.identity P G)) = _
  rw [Formula.substituteIdentity, <- Formula.replaceRename, Formula.replaceIdentity]

theorem dropTermContext {P G} (h : History S N P G) (s : Ty S.arity) (g : Context S N P G) :
    (Action.ofMap (.dropOrdinary h s)).context g = weakenTerm s g := by
  unfold Action.context weakenTerm
  rw [funext (dropTermApply h s)]

theorem dropPredicateContext {P G} (h : History S N P G) (K : List (Ty S.arity)) (g : Context S N P G) :
    (Action.ofMap (.dropPredicate h K)).context g = weakenPredicate K g := by
  unfold Action.context weakenPredicate
  rw [funext (dropPredicateApply h K)]

namespace Expression
variable {P G}

def Represents (a : Formula S N P G) (f : Expression S N P G) : Prop :=
  forall {Q H} {k : History S N Q H} (e : Assignment k P G), e.Represented -> Candidates.Represents (e.apply a) (f.eval e)

theorem representsAllPred {K} {a : Formula S N (K :: P) G} {f : Expression S N (K :: P) G}
    (rep : f.Represents a) : f.allPred.Represents (.allPred K a) := by
  intro Q H k e he
  constructor
  . intro R J l m T L v n p
    change Parameter v K at p
    change (f.eval ((e.transport (m.compose n)).predicate p)).predicate v (Action.identity v)
      (n.context [m.apply (e.apply (.allPred K a))])
    apply (f.eval _).closed
    intro U V z u d c test
    have r := rep ((e.transport (m.compose n)).predicate p) (Assignment.representedPredicate (Assignment.representedTransport @he _) p)
    rw [Action.leftIdentity] at test
    have result := test.here (r.identity z u)
    change CutFree z (u.apply (((e.transport (m.compose n)).predicate p).apply a) :: d) c at result
    rw [<- Assignment.applyTransport, Assignment.predicateTransport, Assignment.applyPredicate] at result
    have proof := Derives.allPredL (p.transport u).label result
    change CutFree z (((e.transport (m.compose n)).transport u).apply (.allPred K a) :: d) c at proof
    simp only [Assignment.applyTransport, Action.applyComposition] at proof
    simpa only [Action.context, List.map_cons, List.map_nil, List.singleton_append, Action.applyComposition,
      Action.associative] using proof
  . intro R J l m g member
    let n := Action.ofMap (.dropPredicate l K)
    let p := Assignment.eigenParameter K l
    have inst := member (.predicate K l) n p
    change (f.eval ((e.transport (m.compose n)).predicate p)).predicate (.predicate K l)
      (Action.identity _) (n.context g) at inst
    have r := rep ((e.transport (m.compose n)).predicate p) (Assignment.representedPredicate (Assignment.representedTransport @he _) p)
    have proof := r.reflects _ (Action.identity _) _ inst
    change CutFree (.predicate K l) (n.context g) ((Action.identity _).apply (((e.transport (m.compose n)).predicate p).apply a)) at proof
    rw [Action.applyIdentity, <- Assignment.transportComposition] at proof
    change CutFree (.predicate K l) (n.context g) (((e.transport m).eigenPredicate K).apply a) at proof
    rw [Assignment.eigenPredicateLabel] at proof
    rw [dropPredicateContext] at proof
    change CutFree l g (m.apply (e.apply (.allPred K a)))
    rw [<- Assignment.applyTransport]
    exact .allPredR proof
theorem representsAll {s} {a : Formula S N P (s :: G)} {f : Expression S N P (s :: G)}
    (rep : f.Represents a) : f.all.Represents (.all s a) := by
  intro Q H k e he
  constructor
  . intro R J l m T L v n p
    change Term S L s at p
    change (f.eval ((e.transport (m.compose n)).term p)).predicate v (Action.identity v)
      (n.context [m.apply (e.apply (.all s a))])
    apply (f.eval _).closed
    intro U V z u d c test
    have r := rep ((e.transport (m.compose n)).term p) (Assignment.representedTerm (Assignment.representedTransport @he _) p)
    rw [Action.leftIdentity] at test
    have result := test.here (r.identity z u)
    change CutFree z (u.apply (((e.transport (m.compose n)).term p).apply a) :: d) c at result
    rw [<- Assignment.applyTransport, Assignment.termTransport, Assignment.applyTerm] at result
    have proof := Derives.allL (subst u.terms p) result
    change CutFree z (((e.transport (m.compose n)).transport u).apply (.all s a) :: d) c at proof
    simp only [Assignment.applyTransport, Action.applyComposition] at proof
    simpa only [Action.context, List.map_cons, List.map_nil, List.singleton_append, Action.applyComposition,
      Action.associative] using proof
  . intro R J l m g member
    let n := Action.ofMap (.dropOrdinary l s)
    let p : Term S (s :: J) s := .var .here
    have inst := member (.ordinary s l) n p
    change (f.eval ((e.transport (m.compose n)).term p)).predicate (.ordinary s l)
      (Action.identity _) (n.context g) at inst
    have r := rep ((e.transport (m.compose n)).term p) (Assignment.representedTerm (Assignment.representedTransport @he _) p)
    have proof := r.reflects _ (Action.identity _) _ inst
    change CutFree (.ordinary s l) (n.context g) ((Action.identity _).apply (((e.transport (m.compose n)).term p).apply a)) at proof
    rw [Action.applyIdentity, <- Assignment.transportComposition] at proof
    change CutFree (.ordinary s l) (n.context g) (((e.transport m).eigenTerm s).apply a) at proof
    rw [Assignment.eigenTermLabel] at proof
    rw [dropTermContext] at proof
    change CutFree l g (m.apply (e.apply (.all s a)))
    rw [<- Assignment.applyTransport]
    exact .allR proof
theorem representsExPred {K} {a : Formula S N (K :: P) G} {f : Expression S N (K :: P) G}
    (rep : f.Represents a) : f.exPred.Represents (.exPred K a) := by
  intro Q H k e he
  constructor
  . intro R J l m T L v n d c test
    let u := Action.ofMap (.dropPredicate v K)
    let p := Assignment.eigenParameter K v
    have r := rep ((e.transport ((m.compose n).compose u)).predicate p)
      (Assignment.representedPredicate (Assignment.representedTransport @he _) p)
    have member := r.identity (.predicate K v) (Action.identity _)
    rw [Action.applyIdentity] at member
    have proof := test (.predicate K v) u _ (.intro p member)
    change CutFree (.predicate K v)
      ((((e.transport ((m.compose n).compose u)).predicate p).apply a) :: u.context d) (u.apply c) at proof
    rw [<- Assignment.transportComposition] at proof
    change CutFree (.predicate K v) (((e.transport (m.compose n)).eigenPredicate K).apply a :: u.context d) (u.apply c) at proof
    rw [Assignment.eigenPredicateLabel, dropPredicateContext, dropPredicateApply] at proof
    have result := Derives.exPredL proof
    change CutFree v ((e.transport (m.compose n)).apply (.exPred K a) :: d) c at result
    simp only [Assignment.applyTransport] at result
    simpa only [Action.context, List.map_cons, List.map_nil, List.singleton_append, Action.applyComposition] using result
  . apply closeLeast (proofClosed _)
    intro R J l m g member
    let .intro p hp := member
    change Parameter l K at p
    have r := rep ((e.transport m).predicate p)
      (Assignment.representedPredicate (Assignment.representedTransport @he _) p)
    have proof := r.reflects l (Action.identity l) g hp
    change CutFree l g ((Action.identity l).apply (((e.transport m).predicate p).apply a)) at proof
    rw [Action.applyIdentity, Assignment.applyPredicate] at proof
    have result := Derives.exPredR p.label proof
    change CutFree l g ((e.transport m).apply (.exPred K a)) at result
    rw [Assignment.applyTransport] at result
    exact result

theorem representsEx {s} {a : Formula S N P (s :: G)} {f : Expression S N P (s :: G)}
    (rep : f.Represents a) : f.ex.Represents (.ex s a) := by
  intro Q H k e he
  constructor
  . intro R J l m T L v n d c test
    let u := Action.ofMap (.dropOrdinary v s)
    let p : Term S (s :: L) s := .var .here
    have r := rep ((e.transport ((m.compose n).compose u)).term p)
      (Assignment.representedTerm (Assignment.representedTransport @he _) p)
    have member := r.identity (.ordinary s v) (Action.identity _)
    rw [Action.applyIdentity] at member
    have proof := test (.ordinary s v) u _ (.intro p member)
    change CutFree (.ordinary s v)
      ((((e.transport ((m.compose n).compose u)).term p).apply a) :: u.context d) (u.apply c) at proof
    rw [<- Assignment.transportComposition] at proof
    change CutFree (.ordinary s v) (((e.transport (m.compose n)).eigenTerm s).apply a :: u.context d) (u.apply c) at proof
    rw [Assignment.eigenTermLabel, dropTermContext, dropTermApply] at proof
    have result := Derives.exL proof
    change CutFree v ((e.transport (m.compose n)).apply (.ex s a) :: d) c at result
    simp only [Assignment.applyTransport] at result
    simpa only [Action.context, List.map_cons, List.map_nil, List.singleton_append, Action.applyComposition] using result
  . apply closeLeast (proofClosed _)
    intro R J l m g member
    let .intro p hp := member
    change Term S J s at p
    have r := rep ((e.transport m).term p)
      (Assignment.representedTerm (Assignment.representedTransport @he _) p)
    have proof := r.reflects l (Action.identity l) g hp
    change CutFree l g ((Action.identity l).apply (((e.transport m).term p).apply a)) at proof
    rw [Action.applyIdentity, Assignment.applyTerm] at proof
    have result := Derives.exR p proof
    change CutFree l g ((e.transport m).apply (.ex s a)) at result
    rw [Assignment.applyTransport] at result
    exact result

theorem representsNabla {s} (allowed : List.Mem s N) {a : Formula S N P (s :: G)} {f : Expression S N P (s :: G)}
    (rep : f.Represents a) : (f.nabla s allowed).Represents (.nabla s allowed a) := by
  intro Q H k e he
  constructor
  . intro R J l m
    apply enter (blockNatural s allowed f e)
    refine .intro [((e.transport m).fresh s allowed).apply a] (.intro [] (.intro ?_ ?_))
    . rw [<- Assignment.applyTransport, Assignment.applyNabla]
      rfl
    . have member := (rep ((e.transport m).fresh s allowed)
        (Assignment.freshRepresented s allowed (Assignment.representedTransport @he _))).identity (.fresh s allowed l) (Action.identity _)
      rw [Action.applyIdentity] at member
      exact member
  . apply closeLeast (proofClosed _)
    intro R J l m g member
    let .intro bodies (.intro d (.intro eq hb)) := member
    subst g
    have r := rep ((e.transport m).fresh s allowed)
      (Assignment.freshRepresented s allowed (Assignment.representedTransport @he _))
    have proof := r.reflects (.fresh s allowed l) (Action.identity _) _ hb
    change CutFree (.fresh s allowed l) (bodies ++ weakenTerm s d)
      ((Action.identity _).apply (((e.transport m).fresh s allowed).apply a)) at proof
    rw [Action.applyIdentity] at proof
    change CutFree l _ (m.apply (e.apply (.nabla s allowed a)))
    rw [<- Assignment.applyTransport, Assignment.applyNabla]
    exact .blockR proof

end Expression
/-- Adequacy at the formula level: every interpreted formula contains its
    identity context and reflects to a cut-free derivation at every world. -/
theorem interpretationRepresents {P G} (a : Formula S N P G) : (interpretation a).Represents a := by
  induction a with
  | fixed a =>
    intro Q H k e he
    cases a with
    | equal t u => exact factRepresents (.equal (subst e.terms t) (subst e.terms u))
    | fresh s allowed n v => exact factRepresents (.fresh allowed (subst e.terms n) (subst e.terms v))
    | _ => first | exact unitRepresents | exact greatestRepresents | exact bottomRepresents | exact proofRepresents _
  | pred i args =>
    intro Q H k e he
    have r := (he i).reindex (Action.arguments k (Lucifer.HigherOrder.Quantified.composeSubstitution args e.terms))
    rw [Action.applyArguments] at r
    exact r
  | tensor a b ha hb => exact fun e he => (ha e he).tensor (hb e he)
  | lolli a b ha hb => exact fun e he => (ha e he).lolli (hb e he)
  | conj a b ha hb => exact fun e he => (ha e he).conj (hb e he)
  | plus a b ha hb => exact fun e he => (ha e he).plus (hb e he)
  | bang a ha => exact fun e he => (ha e he).bang
  | all s a ha => exact Expression.representsAll ha
  | ex s a ha => exact Expression.representsEx ha
  | nabla s allowed a ha => exact Expression.representsNabla allowed ha
  | allPred K a ha => exact Expression.representsAllPred ha
  | exPred K a ha => exact Expression.representsExPred ha

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
