import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ProducerDescent

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
namespace IntroductionDescent
open Skeleton
variable {S : Signature} {N : List (Ty S.arity)}

/-- Exchanges only route a demand. They do not increase the size of a
    consumer, including exchanges inserted around a selected occurrence. -/
def consumerSize : Skeleton -> Nat
  | .exchange _ p => consumerSize p
  | .cut p q | .tensorR p q | .withR p q | .lolliL p q | .plusL p q => consumerSize p + consumerSize q + 1
  | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p | .plusR1 p | .plusR2 p
  | .promote _ p | .derelict p | .weaken p | .contract p | .allR p | .allL p | .exR p | .exL p
  | .allPredR p | .allPredL p | .exPredR p | .exPredL p | .blockR _ p | .blockL _ p
  | .factR p | .factL p | .contractFact p | .rewrite _ p => consumerSize p + 1
  | _ => 1

def Covered : Skeleton -> Prop
  | .oneR | .topR _ | .tensorR _ _ | .withR _ _ | .plusR1 _ | .plusR2 _ | .allR _ | .exR _
  | .allPredR _ | .exPredR _ | .blockR _ _ | .factR _ => True
  | _ => False

inductive Tag where
  | one | top | zero | tensor | conjunction | disjunction | function | box | all | ex | allPred | exPred | block | fact
  deriving DecidableEq

private def introduced : Skeleton -> Option Tag
  | .oneR => some .one
  | .topR _ => some .top
  | .tensorR _ _ => some .tensor
  | .withR _ _ => some .conjunction
  | .plusR1 _ | .plusR2 _ => some .disjunction
  | .allR _ => some .all
  | .exR _ => some .ex
  | .allPredR _ => some .allPred
  | .exPredR _ => some .exPred
  | .blockR _ _ => some .block
  | .factR _ => some .fact
  | _ => none

private def eliminated : Skeleton -> Option Tag
  | .oneL _ => some .one
  | .tensorL _ => some .tensor
  | .withL1 _ | .withL2 _ => some .conjunction
  | .plusL _ _ => some .disjunction
  | .allL _ => some .all
  | .exL _ => some .ex
  | .allPredL _ => some .allPred
  | .exPredL _ => some .exPred
  | .zeroL _ => some .zero
  | .lolliL _ _ => some .function
  | .derelict _ | .weaken _ | .contract _ => some .box
  | _ => none

private def tag {P G} : Formula S N P G -> Option Tag
  | .fixed .one => some .one
  | .fixed .top => some .top
  | .fixed .zero => some .zero
  | .fixed (.equal _ _) | .fixed (.fresh _ _ _ _) => some .fact
  | .tensor _ _ => some .tensor
  | .conj _ _ => some .conjunction
  | .plus _ _ => some .disjunction
  | .lolli _ _ => some .function
  | .bang _ => some .box
  | .all _ _ => some .all
  | .ex _ _ => some .ex
  | .allPred _ _ => some .allPred
  | .exPred _ _ => some .exPred
  | .nabla _ _ _ => some .block
  | _ => none

private theorem typedTag {P G} {h : History S N P G} {g a} (p : Tree .full h g a)
    (hp : Covered p.shape) : introduced p.shape = tag a := by
  cases p <;> simp only [Tree.shape, Covered] at hp <;> try contradiction
  all_goals try solve | simp [Tree.shape, introduced, tag]
  rename_i f _ _
  cases f <;> simp [Tree.shape, introduced, tag, Formula.fact]

private def Ready (k : Option Tag) (q : Skeleton) (i : Nat) : Prop := match q with
  | .exchange r t => Ready k t (r.pull i).1
  | .oneR | .cut _ _ => False
  | .oneL _ | .tensorL _ | .lolliL _ _ | .withL1 _ | .withL2 _ | .plusL _ _
  | .derelict _ | .weaken _ | .contract _ | .zeroL _ | .allL _ | .exL _ | .allPredL _ | .exPredL _ =>
    i = 0 -> k = eliminated q
  | .facts _ => k = some .fact
  | .factL _ | .contractFact _ => i = 0 -> k = some .fact
  | .absurdFacts n _ | .rewrite n _ => i < n -> k = some .fact
  | .blockR n _ | .blockL n _ => i < n -> k = some .block
  | .promote _ _ => k = some .box \/ k = some .fact
  | _ => True

private theorem prefixTag {X : Type} {P G} (f : X -> Formula S N P G)
    (xs : List X) (t : Tag) (tags : forall x, tag (f x) = some t) {a d tail}
    (i : Focus a (xs.map f ++ d) tail) (lt : i.index < xs.length) : tag a = some t := by
  have pos := i.split_index (xs.map f) d
  generalize i.split (xs.map f) d = choice at pos
  cases choice with
  | left j =>
    cases j.unmap f xs with
    | found x same => rw [<- same]; exact tags _
  | right j => simp only [Focus.Split.locate, List.length_map] at pos; omega

private theorem factTag {P G} (f : Equational.Fact S N G) : tag (P := P) (.fact f) = some .fact := by
  cases f <;> rfl

private theorem typedReady {P G} {h : History S N P G} {g c} (q : Tree .full h g c) :
    forall {a rest} (i : Focus a g rest), q.check = true -> q.hasCut = false ->
      Ready (tag a) q.shape i.index := by
  induction q <;> intro a rest i ok free
  case exchange perm q ih =>
    change Ready (tag a) q.shape (perm.route.pull i.index).1
    rw [perm.route_pull i]
    exact ih (perm.pullback i).selected ok free
  case cut => cases free
  case oneR => cases i
  case facts =>
    change tag a = some .fact
    cases i.unmap Formula.fact _ with
    | found f same => rw [<- same]; exact factTag _
  case rewrite => exact prefixTag Formula.fact _ _ factTag i
  case absurdFacts => exact prefixTag Formula.fact _ _ factTag i
  case blockR => exact prefixTag (Formula.nabla _ _) _ _ (fun _ => rfl) i
  case blockL => exact prefixTag (Formula.nabla _ _) _ _ (fun _ => rfl) i
  case promote =>
    change tag a = some .box \/ tag a = some .fact
    have legal := (Bool.and_eq_true_iff.mp ok).1
    have selected {g rest} (j : Focus a g rest) (hg : reusable g = true) : reusableFormula a = true := by
      induction j with
      | head => exact (Bool.and_eq_true_iff.mp hg).1
      | tail _ ih => exact ih (Bool.and_eq_true_iff.mp hg).2
    cases (reusableFormula_iff a).mp (selected i legal) with
    | inl box => let .intro _ eq := box; rw [eq]; exact Or.inl rfl
    | inr pure => let .intro f eq := pure; rw [eq]; exact Or.inr (factTag f)
  all_goals first
    | exact True.intro
    | cases i with
      | head => first | exact fun _ => rfl | exact fun _ => factTag _
      | tail _ => exact fun impossible => by cases impossible

/-- Every residual has a known value producer, a smaller producer, or the
    original producer with a smaller, finished consumer. -/
def Child (p : Skeleton) (limit : Nat) (x y : Skeleton) : Prop :=
  ClosedValueCuts.Value x \/ (x.active = false /\ ProducerDescent.rank x < ProducerDescent.rank p) \/
    (x = p /\ y.active = false /\ consumerSize y < limit)

private theorem fallback {p q : Skeleton} (limit : Nat) (fp : p.active = false)
    (fq : q.active = false) (lt : consumerSize q < limit) : (cut p q).AllCuts (Child p limit) :=
  .intro (.inr (.inr (.intro rfl (.intro fq lt)))) (.intro (allCuts_of_inactive fp _) (allCuts_of_inactive fq _))

set_option maxHeartbeats 2200000 in
private theorem leaf {p q : Skeleton} (free : p.active = false) (child : q.active = false)
    (limit : Nat) (budget : consumerSize q <= limit) (hp : Covered p)
    (demand : Demand) (ok : consumerSize q = limit -> introduced p = eliminated q) :
    (produce demand p q).AllCuts (Child p limit) := by
  cases p <;> simp only [Covered] at hp <;> try contradiction
  case factR r =>
    simp only [produce, AllCuts, true_and]
    exact .intro (.inr (.inl (.intro free (by simp [ProducerDescent.rank])))) (.intro (allCuts_of_inactive free _)
      (.intro (.inl .evidence) (allCuts_of_inactive child _)))
  all_goals cases q
  all_goals first
    | solve | apply fallback _ free child; simp [introduced, eliminated] at ok; omega
    | solve | apply allCuts_of_inactive; exact child
    | skip
  all_goals simp only [produce, Skeleton.principal, Skeleton.AllCuts, Skeleton.active, Bool.or_eq_false_iff] at *
  all_goals simp_all [Child, ProducerDescent.rank, allCuts_of_inactive] <;> omega

private theorem builtinFact {b q : Skeleton} (free : b.active = false) (fq : q.active = false)
    (d : Demand) (limit : Nat) :
    (produce d (.factR b) q).AllCuts (Child (.factR b) limit) := by
  simp only [produce, AllCuts, true_and]
  exact .intro (.inr (.inl (.intro free (by simp [ProducerDescent.rank])))) (.intro (allCuts_of_inactive free _)
    (.intro (.inl .evidence) (allCuts_of_inactive fq _)))

private theorem factShape {p : Skeleton} (eq : introduced p = some .fact) :
    Exists fun b => p = .factR b := by cases p <;> first | exact .intro _ rfl | cases eq

private theorem pureStep {p : Skeleton} (hp : Covered p) (fp : p.active = false) (build : Nat -> Skeleton)
    (n i limit : Nat) (free : forall k, (build k).active = false)
    (budget : consumerSize (build n) <= limit)
    (ready : consumerSize (build n) = limit -> introduced p = some .fact) :
    (Skeleton.pure p build n i).AllCuts (Child p limit) := by
  by_cases fact : introduced p = some .fact
  . let .intro b eq := factShape fact
    subst p
    simp only [Skeleton.pure, AllCuts]
    exact .intro (.inr (.inl (.intro fp (by simp [ProducerDescent.rank])))) (.intro (allCuts_of_inactive fp _) (allCuts_of_inactive (free _) _))
  have eq : Skeleton.pure p build n i = produce (.mk .fact .id) p (.exchange (.front i) (build n)) := by
    cases p <;> simp_all [Covered, introduced, Skeleton.pure]
  rw [eq]
  exact leaf (q := .exchange (.front i) (build n)) fp (free n) limit budget hp _ (fun same => False.elim (fact (ready same)))

private theorem duplicate {p q : Skeleton} (hp : Covered p) (fp : p.active = false) (fq : q.active = false)
    (limit : Nat) (budget : consumerSize (.contractFact q) <= limit)
    (ready : consumerSize (.contractFact q) = limit -> introduced p = some .fact) :
    (duplicateFact p q).AllCuts (Child p limit) := by
  by_cases fact : introduced p = some .fact
  . let .intro b eq := factShape fact
    subst p
    simp only [duplicateFact, AllCuts, true_and]
    exact .intro (.inr (.inl (.intro fp (by simp [ProducerDescent.rank])))) (.intro (allCuts_of_inactive fp _)
      (.intro (.inl .evidence) (.intro (.inl .evidence) (allCuts_of_inactive fq _))))
  have eq : duplicateFact p q = produce (.mk .fact .id) p (.contractFact q) := by
    cases p <;> simp_all [Covered, introduced, duplicateFact]
  rw [eq]
  exact leaf (q := .contractFact q) fp fq limit budget hp _ (fun same => False.elim (fact (ready same)))

private theorem promoteStep {p q : Skeleton} (hp : Covered p) (fp : p.active = false) (fq : q.active = false)
    (bs : List Bool) (i limit : Nat) (budget : consumerSize (.promote bs q) <= limit)
    (ready : consumerSize (.promote bs q) = limit -> introduced p = some .box \/ introduced p = some .fact) :
    (produce (Focus.reuseDemand bs[i]?) p (.exchange (.front i) (.promote bs q))).AllCuts (Child p limit) := by
  by_cases fact : introduced p = some .fact
  . let .intro b eq := factShape fact
    subst p
    exact builtinFact (b := b) (q := .exchange (.front i) (.promote bs q)) fp fq _ _
  have noBox : Not (introduced p = some .box) := by cases p <;> simp [introduced]
  exact leaf (q := .exchange (.front i) (.promote bs q)) fp fq limit budget hp _ (fun same => False.elim ((ready same).elim noBox fact))

private def block (right : Bool) := if right then Skeleton.blockR else Skeleton.blockL

private theorem genericStep {p q : Skeleton} (hp : Covered p) (fp : p.active = false) (fq : q.active = false)
    (b : Bool) (n i limit : Nat) (budget : consumerSize (block b n q) <= limit)
    (ready : consumerSize (block b n q) = limit -> introduced p = some .block) :
    (generic (block b) p q n i).AllCuts (Child p limit) := by
  by_cases isBlock : introduced p = some .block
  . have shape : Exists fun k => Exists fun r => p = .blockR k r := by
      cases p <;> first | exact .intro _ (.intro _ rfl) | cases isBlock
    let .intro k (.intro r eq) := shape
    subst p
    cases b <;> simp only [block, Skeleton.generic, AllCuts, Bool.false_eq_true, ite_false, ite_true]
    all_goals exact .intro (.inr (.inl (.intro fp (by simp [ProducerDescent.rank])))) (.intro (allCuts_of_inactive fp _) (allCuts_of_inactive fq _))
  have eq : generic (block b) p q n i = produce (.mk .nabla (.blockR 1 .id)) p
      (.exchange (.front i) (block b n q)) := by cases p <;> simp_all [introduced, Skeleton.generic]
  have free : (block b n q).active = false := by cases b <;> exact fq
  rw [eq]
  exact leaf (q := .exchange (.front i) (block b n q)) fp free limit budget hp _ (fun same => False.elim (isBlock (ready same)))

set_option maxHeartbeats 1600000 in
private theorem route {p : Skeleton} (hp : Covered p) (fp : p.active = false)
    (limit : Nat) (q : Skeleton) :
    forall i, q.active = false -> consumerSize q <= limit ->
      (consumerSize q = limit -> Ready (introduced p) q i) -> (consume p q i).AllCuts (Child p limit) := by
  have tags : p.reusableTags = none := by cases p <;> simp_all [Covered, reusableTags]
  induction q <;> intro i fq budget ok <;> rw [consume.eq_def]
  case cut => cases fq
  case oneR =>
    have ne : Not (consumerSize .oneR = limit) := fun eq => ok eq
    exact fallback _ fp fq (by omega)
  case exchange s t ih => exact ih _ fq budget ok
  case promote bs t ih =>
    simp only [tags]
    exact promoteStep (q := t) hp fp fq bs i limit budget ok
  case facts n => exact pureStep hp fp _ _ _ _ (fun _ => rfl) budget (fun e => ok e)
  all_goals
    try dsimp only
    repeat' split
  all_goals first
    | solve | apply leaf fp fq limit budget hp _ (fun eq => ok eq rfl)
    | solve | apply duplicate <;> first | assumption | exact fun eq => ok eq rfl
    | solve | apply genericStep (b := true) <;> first | assumption | exact fun eq => ok eq (by assumption)
    | solve | apply genericStep (b := false) <;> first | assumption | exact fun eq => ok eq (by assumption)
    | skip
  all_goals try simp only [AllCuts, consumerSize, Skeleton.active, Bool.or_eq_false_iff] at *
  all_goals try grind only [allCuts_of_inactive]
  case h_1 t ih j =>
    apply pureStep hp fp (fun n => weakenList (List.replicate n false) t) 1 0 limit _ budget (fun eq => ok eq rfl)
    intro n
    induction n with
    | zero => exact fq
    | succ n ih => exact ih
  case absurdFacts.isTrue n k lt =>
    exact pureStep hp fp (fun j => absurdFacts j k) n i limit (fun _ => rfl) budget (fun eq => ok eq lt)
  case rewrite.isTrue n t ih lt =>
    exact pureStep hp fp (fun j => Skeleton.rewrite j t) n i limit (fun _ => fq) budget (fun eq => ok eq lt)


/-- At an accepted cut every reachable demand either selects the matching
    introduction, or was reached below a smaller non-exchange consumer. -/
theorem interaction {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : Covered p.shape) (fp : p.hasCut = false) (aq : q.check = true) (fq : q.hasCut = false) :
    (p.shape.interact q.shape).AllCuts (Child p.shape (consumerSize q.shape)) := by
  have good := typedReady q (Focus.head (a := a) (xs := d)) aq fq
  rw [<- typedTag p hp] at good
  have routed := route hp (p.shape_active.trans fp) _ q.shape 0 (q.shape_active.trans fq) (Nat.le_refl _)
    (fun _ => good)
  have nonId : Not (p.shape = .id) := by intro eq; rw [eq] at hp; exact hp
  unfold Skeleton.interact
  split <;> simp_all


end IntroductionDescent
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
