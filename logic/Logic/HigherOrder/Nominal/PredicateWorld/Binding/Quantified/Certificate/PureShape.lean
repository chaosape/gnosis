import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ProducerShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureCut
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FocusShape

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

variable {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
    {g d : Context S N P G} {a c : Formula S N P G} {f : Equational.Fact S N G}

def PureConsumer.shape (q : PureConsumer h fs d c) (n : Nat) : Skeleton :=
  match q with
  | .facts _ => .facts n
  | .absurd (d := side) _ => .absurdFacts n side.length
  | .rewrite _ p => .rewrite n p.shape
  | .drop p => Skeleton.weakenList (List.replicate n false) p.shape

theorem PureConsumer.shape_build (q : PureConsumer h fs d c) :
    q.build.tree.shape = q.shape fs.length := by
  cases q <;> try rfl
  all_goals simp only [build, ReductionResult.shape_cast, Tree.shape_weakenReusable, flags_facts] <;> rfl

theorem PureConsumer.shape_splice {pre rest} (q : PureConsumer h fs d c)
    (e : FactTree h.terms pre f) (i : Focus f fs rest) (n : Nat) :
    (q.splice e i).val.shape n = q.shape n := by cases q <;> rfl

def Skeleton.pure (p : Skeleton) (build : Nat -> Skeleton) (n i : Nat) : Skeleton :=
  match p with
  | .facts k => build (k + (n - 1))
  | .factR r => .cut r (.oneL (build (n - 1)))
  | _ => produce (.mk .fact .id) p (.exchange (.front i) (build n))

def Skeleton.duplicateFact (p q : Skeleton) : Skeleton :=
  match p with
  | .facts n => contractList (List.replicate n false)
      (.cut p (.exchange (.front n) (.cut p q)))
  | .factR r => .cut r (.oneL (.cut (.facts 0) (.cut (.facts 0) q)))
  | _ => produce (.mk .fact .id) p (.contractFact q)

theorem Tree.shape_factFallback {rest} (p : Tree .full h g (.fact f)) (q : PureConsumer h fs d c)
    (i : Focus f fs rest) (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (p.producerCut (.exchange ((i.map Formula.fact).appendRight d).front q.build.tree)).tree.shape =
      Skeleton.produce (.mk .fact .id) p.shape (.exchange (.front i.index) (q.shape fs.length)) := by
  rw [Tree.shape_producerCut _ _ hp (q.buildAccepted hq) free (.exchange _ _)]
  rw [demand_fact, Tree.shape, Focus.route_front, Focus.index_right, Focus.index_map, q.shape_build]

theorem Tree.shape_factContraction (p : Tree .full h g (.fact f))
    (q : Tree .full h (.fact f :: .fact f :: d) c)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (p.producerCut (.contractFact f q)).tree.shape =
      Skeleton.produce (.mk .fact .id) p.shape (.contractFact q.shape) := by
  rw [Tree.shape_producerCut p (.contractFact f q) hp hq free (.contractFact _ _), demand_fact]
  rfl

set_option maxHeartbeats 900000 in
theorem Tree.shape_pureCut {rest} (p : Tree .full h g a) (q : PureConsumer h fs d c)
    (i : Focus f fs rest) (isFact : a = Formula.fact f)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (p.pureCut q i isFact).tree.shape = Skeleton.pure p.shape q.shape fs.length i.index := by
  cases p
  case facts =>
    cases factInjective isFact
    simp only [Tree.pureCut.eq_def, ReductionResult.shape_cast, PureConsumer.shape_build,
      PureConsumer.shape_splice, Tree.shape, Skeleton.pure, List.length_append,
      i.length, Nat.add_sub_cancel]
  case factR =>
    cases factInjective isFact
    simp only [Tree.pureCut.eq_def, PureConsumer.shape_build, PureConsumer.shape_splice, Tree.shape,
      Skeleton.pure, List.nil_append, i.length, Nat.add_sub_cancel]
  all_goals
    first
    | solve | cases isFact; exact Tree.shape_factFallback _ q i hp hq free
    | cases f <;> cases isFact

set_option maxHeartbeats 900000 in
theorem Tree.shape_pureContractCut (p : Tree .full h g a) (q : Tree .full h (.fact f :: .fact f :: d) c)
    (isFact : a = Formula.fact f) (hp : p.check = true) (hq : q.check = true)
    (free : p.hasCut = false) :
    (p.pureContractCut q isFact).tree.shape = Skeleton.duplicateFact p.shape q.shape := by
  cases p
  case facts =>
    cases factInjective isFact
    simp only [Tree.pureContractCut.eq_def, Tree.shape_contractReusable, flags_facts, Tree.shape,
      Permutation.route_pullFront, List.length_map, Skeleton.duplicateFact]
  case factR => cases factInjective isFact; rfl
  all_goals
    first
    | solve | cases isFact; exact Tree.shape_factContraction _ q hp hq free
    | cases f <;> cases isFact

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
