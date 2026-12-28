import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RemainingCuts
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ShapeEvaluation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Skeleton

theorem Skeleton.allCuts_of_inactive {p : Skeleton} (free : p.active = false) (test : Skeleton -> Skeleton -> Prop) :
    p.AllCuts test := by
  induction p <;> simp_all [Skeleton.AllCuts, Skeleton.active, Bool.or_eq_false_iff]

namespace ProducerDescent

/-- The left rules whose result is passed through from a premise. The minor
    premise of implication and both alternatives of disjunction are unrestricted. -/
def Commuting : Skeleton -> Prop
  | .exchange _ _ | .oneL _ | .tensorL _ | .withL1 _ | .withL2 _ | .derelict _
  | .weaken _ | .contract _ | .allL _ | .allPredL _ | .exL _ | .exPredL _
  | .factL _ | .contractFact _ | .blockL _ _ | .lolliL _ _ | .plusL _ _ => True
  | _ => False

/-- Height along the longer premise. A rewrite carries enough weight for
    its next exposure, including contractions of its entire pure prefix.
    Only one branch survives on any path through a duplicated rewrite. -/
def rank : Skeleton -> Nat
  | .id => 3
  | .cut p q => rank p + rank q + 1
  | .rewrite n p => (6*n + 6) * rank p
  | .tensorR p q | .withR p q | .plusL p q | .lolliL p q => max (rank p) (rank q) + 1
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .promote _ p | .derelict p | .weaken p | .contract p
  | .allL p | .allR p | .exL p | .exR p | .allPredL p | .allPredR p
  | .exPredL p | .exPredR p | .factR p | .factL p | .contractFact p
  | .blockL _ p | .blockR _ p => rank p + 1
  | _ => 1

def Smaller (p x y : Skeleton) := x.active = false /\ y.active = false /\ rank x < rank p

private theorem produced {p : Skeleton} (hp : Commuting p) (fp : p.active = false)
    (d : Demand) (q : Skeleton) (fq : q.active = false) :
    (produce d p q).AllCuts (Smaller p) := by
  cases p <;> simp_all only [Commuting, Skeleton.active, Bool.or_eq_false_iff] <;> try contradiction
  all_goals simp only [produce, Skeleton.AllCuts, Smaller]
  all_goals first
    | solve | simp_all [rank, Skeleton.allCuts_of_inactive] <;> omega
    | grind [rank, Skeleton.allCuts_of_inactive]

private theorem tags {p : Skeleton} (hp : Commuting p) : p.reusableTags = none := by
  cases p <;> simp_all [Commuting, reusableTags]

private theorem pureEq {p : Skeleton} (hp : Commuting p) (build : Nat -> Skeleton) (n i : Nat) :
    pure p build n i = produce (.mk .fact .id) p (.exchange (.front i) (build n)) := by
  cases p <;> simp_all [Commuting, Skeleton.pure]

private theorem duplicateEq {p : Skeleton} (hp : Commuting p) (q : Skeleton) :
    duplicateFact p q = produce (.mk .fact .id) p (.contractFact q) := by
  cases p <;> simp_all [Commuting, duplicateFact]

private theorem genericEq {p : Skeleton} (hp : Commuting p) (f : Nat -> Skeleton -> Skeleton)
    (q : Skeleton) (n i : Nat) :
    generic f p q n i = produce (.mk .nabla (.blockR 1 .id)) p (.exchange (.front i) (f n q)) := by
  cases p <;> simp_all [Commuting, generic]

set_option maxHeartbeats 1200000 in
private theorem routed {p : Skeleton} (hp : Commuting p) (fp : p.active = false)
    (q : Skeleton) (i : Nat) (fq : q.active = false)
    (valid : (consume (.zeroL 0) q i).active = false) : (consume p q i).AllCuts (Smaller p) := by
  have zeroTags : (Skeleton.zeroL 0).reusableTags = none := rfl
  induction q generalizing i <;> rw [Skeleton.consume.eq_def] at valid |-
  all_goals
    try simp only [tags hp, zeroTags, Skeleton.width] at *
    repeat' split
  all_goals
    try simp_all only [Skeleton.active, Bool.or_eq_false_iff, Bool.true_eq_false,
      ite_true, ite_false, Nat.reduceAdd]
    first
    | solve | apply produced hp fp; first | rfl | assumption | exact Bool.or_eq_false_iff.mpr fq
    | solve | rw [pureEq hp]; apply produced hp fp; first | assumption | rfl
    | solve | rw [duplicateEq hp]; exact produced hp fp _ _ fq
    | solve | rw [genericEq hp]; exact produced hp fp _ _ fq
    | skip
  all_goals try simp only [Skeleton.AllCuts] at *
  all_goals try grind only [Skeleton.allCuts_of_inactive]

/-- Every residual cut of a commuting producer uses a strictly smaller
    producer. Its consumer can acquire arbitrary exchanges, so its size is free. -/
theorem interaction {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}
    {g d a c} (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : Commuting p.shape) (fp : p.hasCut = false) (fq : q.hasCut = false) :
    (p.shape.interact q.shape).AllCuts (Smaller p.shape) := by
  have nonId : Not (p.shape = .id) := by intro e; rw [e] at hp; exact hp
  have result := routed hp (p.shape_active.trans fp) q.shape 0 (q.shape_active.trans fq)
    (q.zeroConsumeInactive 0 Focus.head fq)
  unfold Skeleton.interact
  split <;> simp_all

end ProducerDescent
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
