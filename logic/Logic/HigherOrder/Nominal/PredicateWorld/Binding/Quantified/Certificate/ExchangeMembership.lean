import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ShapeEvaluation
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RemainingCuts

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate

namespace ProducerExchange
open Skeleton

private def Finishes (p : Skeleton) := Exists fun z => p.Evaluates z

private theorem ofFree {p : Skeleton} (free : p.active = false) : Finishes p :=
  .intro p (.done free)

private theorem unary {f} (op : SweepWrapper f) (p : Skeleton) : Finishes (f p) <-> Finishes p := by
  constructor
  . intro e
    let .intro z ez := e
    let .intro x hx := op.invert ez
    exact .intro x hx.1
  . intro e
    let .intro x hx := e
    exact .intro _ (op.eval hx)

private theorem binary (f : Skeleton -> Skeleton -> Skeleton)
    (active : forall p q, (f p q).active = (p.active || q.active))
    (sweep : forall p q, (f p q).sweep = f p.sweep q.sweep) (p q : Skeleton) :
    Finishes (f p q) <-> Finishes p /\ Finishes q := by
  have run (a b : Skeleton) (n : Nat) : (f a b).run n = f (a.run n) (b.run n) := by
    induction n generalizing a b with
    | zero => rfl
    | succ n ih => rw [run_succ, sweep, run_succ a, run_succ b, ih]
  constructor
  . intro e
    let .intro z (.intro n (.intro eq free)) := e
    rw [<- eq, run, active] at free
    let .intro l r := Bool.or_eq_false_iff.mp free
    exact .intro (.intro _ (.intro n (.intro rfl l))) (.intro _ (.intro n (.intro rfl r)))
  . intro e
    let .intro x (.intro n hx) := e.1
    let .intro y (.intro m hy) := e.2
    refine .intro (f x y) (.intro (n+m) (.intro ?_ ?_))
    . rw [run, run_stable hx.1 hx.2, Nat.add_comm, run_stable hy.1 hy.2]
    . rw [active, hx.2, hy.2]; rfl

/-- The outermost cuts are independent until a cut has finished. -/
private def Frontier : Skeleton -> Prop
  | .cut p q => Finishes (.cut p q)
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => Frontier p /\ Frontier q
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .promote _ p | .derelict p | .weaken p | .contract p
  | .allR p | .allL p | .exR p | .exL p | .allPredR p | .allPredL p | .exPredR p
  | .exPredL p | .blockR _ p | .blockL _ p | .factR p | .factL p | .contractFact p
  | .rewrite _ p => Frontier p
  | .id | .oneR | .topR _ | .zeroL _ | .facts _ | .absurdFacts _ _ => True

private theorem frontier (p : Skeleton) : Finishes p <-> Frontier p := by
  induction p <;> simp only [Frontier] <;> first
    | rfl
    | exact iff_true_intro (ofFree rfl)
    | rename_i ih; apply Iff.trans _ ih; apply unary; exact .mk (fun _ => rfl) (fun _ => rfl)
    | rename_i ih jh; apply Iff.trans _ (and_congr ih jh); apply binary <;> intros <;> rfl

private theorem head {p : Skeleton} (id : Not (p = .id)) (fp : p.active = false)
    (q : Skeleton) (fq : q.active = false) :
    Finishes (.cut p q) <-> Frontier (p.consume q 0) := by
  have eq : p.interact q = p.consume q 0 := by unfold interact; split <;> simp_all
  apply Iff.trans _ (frontier _)
  apply exists_congr
  intro z
  rw [evaluates_cut_iff (.done fp) (.done fq), eq]

private theorem focus {p : Skeleton} (id : Not (p = .id)) (fp : p.active = false)
    (q : Skeleton) (fq : q.active = false) (i : Nat) :
    Finishes (.cut p (.exchange (.front i) q)) <-> Frontier (p.consume q i) := by
  rw [head id fp (exchange (.front i) q) fq, Skeleton.consume.eq_def]
  simp only [Frontier, Route.front_at_zero]

private theorem stuck_one {p : Skeleton} (fp : p.active = false) (id : Not (p = .id)) :
    Not (Finishes (.cut p .oneR)) := by
  have eq : (cut p .oneR).sweep = .cut p .oneR := by
    rw [cut_sweep_free fp rfl]
    unfold interact
    split
    . contradiction
    . rw [Skeleton.consume.eq_def]
  have stays (n : Nat) : (cut p .oneR).run n = cut p .oneR := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run_succ, eq, ih]
  intro e
  let .intro z (.intro n (.intro same free)) := e
  rw [<- same, stays] at free
  cases free

/-- Structural actions on the producer's own assumptions. On a principal
    demand they pass the cut to their sole premise. -/
inductive Frame where
  | permute (r : Route)
  | contractBox
  | contractTest
  | weakenBox
  | weakenTest

def Frame.wrap : Frame -> Skeleton -> Skeleton
  | .permute r => exchange r
  | .contractBox => contract
  | .contractTest => contractFact
  | .weakenBox => Skeleton.weaken
  | .weakenTest => factL

private theorem Frame.frontier (s : Frame) (p : Skeleton) :
    Frontier (s.wrap p) = Frontier p := by cases s <;> rfl
private theorem Frame.active (s : Frame) (p : Skeleton) :
    (s.wrap p).active = p.active := by cases s <;> rfl
private theorem Frame.neutral (s : Frame) (p : Skeleton) :
    NeutralCuts.Head (s.wrap p) = NeutralCuts.Head p := by cases s <;> rfl
private theorem Frame.nonId (s : Frame) (p : Skeleton) : Not (s.wrap p = .id) := by
  cases s <;> intro bad <;> cases bad
private theorem Frame.tags (s : Frame) (p : Skeleton) : (s.wrap p).reusableTags = none := by
  cases s <;> rfl
private theorem Frame.produce (s : Frame) (d : Demand) (p q : Skeleton) :
    Skeleton.produce d (s.wrap p) q = s.wrap (.cut p q) := by cases s <;> rfl
private theorem Frame.duplicate (s : Frame) (p q : Skeleton) :
    duplicateFact (s.wrap p) q = s.wrap (.cut p (.contractFact q)) := by cases s <;> rfl
private theorem Frame.pure (s : Frame) (p : Skeleton) (build : Nat -> Skeleton) (n i : Nat) :
    Skeleton.pure (s.wrap p) build n i = s.wrap (.cut p (.exchange (.front i) (build n))) := by
  cases s <;> rfl
private theorem Frame.block (s : Frame) (p q : Skeleton) (build : Nat -> Skeleton -> Skeleton) (n i : Nat) :
    generic build (s.wrap p) q n i = s.wrap (.cut p (.exchange (.front i) (build n q))) := by
  cases s <;> rfl

set_option maxHeartbeats 1800000 in
private theorem routed (s : Frame) {p : Skeleton} (id : Not (p = .id)) (fp : p.active = false)
    (q : Skeleton) (fq : q.active = false) (i : Nat) :
    Frontier ((s.wrap p).consume q i) <-> Frontier (p.consume q i) := by
  induction q generalizing i with
  | cut _ _ => cases fq
  | oneR =>
    simp only [Skeleton.consume.eq_def, Frontier]
    exact iff_of_false (stuck_one ((s.active p).trans fp) (s.nonId p)) (stuck_one fp id)
  | _ =>
    rw [Skeleton.consume.eq_def (p := s.wrap p)]
    simp only [Frame.tags, Frame.duplicate, Frame.block, Frame.pure, Frame.produce, Frame.frontier, Frontier, List.replicate_succ, List.replicate_zero,
      Skeleton.weakenList, Skeleton.active, Bool.or_eq_false_iff] at *
    try split
    all_goals try simp only [Frame.frontier, Frontier]
    all_goals first
      | apply head id fp; first | rfl | exact fq | exact Bool.or_eq_false_iff.mpr fq
      | apply focus id fp; first | rfl | exact fq | exact Bool.or_eq_false_iff.mpr fq
      | solve | apply head id fp; rfl
      | solve | apply focus id fp; rfl
      | skip
    all_goals conv => rhs; rw [Skeleton.consume.eq_def (p := p)]
    all_goals simp_all only [Frontier, ite_true, ite_false]
    all_goals try split <;> simp_all only [Frontier]

variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private theorem typed {g a} (p : Tree .full h g a) (ap : p.check = true) :
    Terminates p <-> Finishes p.shape := by
  constructor
  . intro done
    let .intro z hz := p.evaluates_of_terminates ap done
    exact .intro z hz.1
  . intro run
    let .intro _ hz := run
    exact p.terminates_of_evaluates ap hz

private theorem cutFree {g k d a c} (s : Frame) (op : UnarySweep h h g k a a)
    (shape : forall t, (op.apply t).shape = s.wrap t.shape)
    (check : forall t, (op.apply t).check = t.check)
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (ap : p.check = true) (aq : q.check = true) (fp : p.hasCut = false) (fq : q.hasCut = false) :
    Terminates (.cut (op.apply p) q) <-> Terminates (.cut p q) := by
  have ax := (check p).trans ap
  by_cases identity : p.shape = .id
  . have headp : NeutralCuts.Head p.shape := by rw [identity]; trivial
    have headex : NeutralCuts.Head (op.apply p).shape := by rw [shape, s.neutral]; exact headp
    exact iff_of_true (NeutralCuts.cutTerminates _ headex ax q aq (terminatesOfCutFree _ fq))
      (NeutralCuts.cutTerminates _ headp ap q aq (terminatesOfCutFree _ fq))
  rw [typed (.cut (op.apply p) q) (Bool.and_eq_true_iff.mpr (.intro ax aq)),
    typed (.cut p q) (Bool.and_eq_true_iff.mpr (.intro ap aq))]
  have fp' := p.shape_active.trans fp
  have fq' := q.shape_active.trans fq
  change Finishes (.cut (op.apply p).shape q.shape) <-> Finishes (.cut p.shape q.shape)
  rw [shape, head (s.nonId _) ((s.active _).trans fp') q.shape fq', head identity fp' q.shape fq']
  exact routed s identity fp' q.shape fq' 0

private theorem frameCut {g k d a c} (s : Frame) (op : UnarySweep h h g k a a)
    (shape : forall t, (op.apply t).shape = s.wrap t.shape)
    (check : forall t, (op.apply t).check = t.check)
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c) (ap : p.check = true) (aq : q.check = true) :
    Terminates (.cut (op.apply p) q) <-> Terminates (.cut p q) := by
  have compare (hp : Terminates p) (hq : Terminates q) :
      Terminates (.cut (op.apply p) q) <-> Terminates (.cut p q) := by
    let .intro n fn := hp
    let .intro m fm := hq
    rw [<- cutReduceLeftTerminates_iff (op.apply p) q n, op.reduce,
      <- cutReduceLeftTerminates_iff p q n,
      <- cutReduceRightTerminates_iff _ q m (terminatesOfCutFree (op.apply (p.reduce n).val) ((op.hasCut _).trans fn)),
      <- cutReduceRightTerminates_iff _ q m (terminatesOfCutFree (p.reduce n).val fn)]
    exact cutFree s op shape check _ _ (p.reduceAccepted n ap) (q.reduceAccepted m aq) fn fm
  constructor
  . intro t
    exact (compare ((op.terminates_iff p).mp (cutProducerTerminates _ _ t)) (cutConsumerTerminates _ _ t)).mp t
  . intro t
    exact (compare (cutProducerTerminates _ _ t) (cutConsumerTerminates _ _ t)).mpr t

/-- Reordering the producer context preserves and reflects termination against
    arbitrary accepted consumers, including promotion, contraction and rewriting. -/
theorem cut_iff {g k d a c} (s : Permutation g k) (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (ap : p.check = true) (aq : q.check = true) :
    Terminates (.cut (.exchange s p) q) <-> Terminates (.cut p q) :=
  frameCut (.permute s.route) (.exchange s) (fun _ => rfl) (fun _ => rfl) p q ap aq

theorem member_iff {g k a} (s : Frame) (op : UnarySweep h h g k a a)
    (shape : forall t, (op.apply t).shape = s.wrap t.shape)
    (check : forall t, (op.apply t).check = t.check)
    (x : Candidates.Saturated h a) (p : Tree .full h g a) :
    x.predicate (op.apply p) <-> x.predicate p := by
  constructor
  . intro m
    have ap := (check p).symm.trans (x.membersTerminate _ m).1
    exact x.closed p (.intro ap (fun q t => (frameCut s op shape check p q ap t.1.1).mp (t.2 _ m)))
  . intro m
    have ap := (x.membersTerminate _ m).1
    exact x.closed _ (.intro ((check p).trans ap)
      (fun q t => (frameCut s op shape check p q ap t.1.1).mpr (t.2 _ m)))

end ProducerExchange

theorem Tree.stripExchange {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G} {g c} (p : Tree .full h g c) {s z}
    (eq : p.shape = .exchange s z) :
    Exists fun d => Exists fun perm : Permutation d g => Exists fun t : Tree .full h d c =>
      p = .exchange perm t /\ t.shape = z := by
  cases p <;> simp only [Tree.shape] at eq <;> try cases eq
  rename_i d perm t
  exact .intro _ (.intro perm (.intro t (.intro rfl rfl)))

/-- Every saturated candidate respects exchange of the producer assumptions. -/
theorem Candidates.Saturated.exchangeMember_iff {S : Signature} {N : List (Ty S.arity)}
    {P G} {h : History S N P G} {g k a} (x : Candidates.Saturated h a)
    (s : Permutation g k) (p : Tree .full h g a) :
    x.predicate (.exchange s p) <-> x.predicate p :=
  ProducerExchange.member_iff (.permute s.route) (.exchange s) (fun _ => rfl) (fun _ => rfl) x p

namespace Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Equal final shapes against the same consumers give membership in the
    same candidate, even if the two producer contexts differ. -/
theorem Saturated.sameResultsMember_iff {g k a} (x : Saturated h a)
    (p : Tree .full h g a) (q : Tree .full h k a) (ap : p.check = true) (aq : q.check = true)
    (same : Skeleton.SameResults p.shape q.shape) : x.predicate p <-> x.predicate q := by
  have runs {d c} (t : Tree .full h (a :: d) c) (atree : t.check = true) :
      Terminates (.cut p t) <-> Terminates (.cut q t) := by
    rw [ProducerExchange.typed (.cut p t) (Bool.and_eq_true_iff.mpr (.intro ap atree)),
      ProducerExchange.typed (.cut q t) (Bool.and_eq_true_iff.mpr (.intro aq atree))]
    exact exists_congr (same.cut (fun _ => Iff.rfl))
  constructor
  . intro m
    exact x.closed _ (.intro aq (fun t ht => (runs t ht.1.1).mp (ht.2 p m)))
  . intro m
    exact x.closed _ (.intro ap (fun t ht => (runs t ht.1.1).mpr (ht.2 q m)))

/-- Only exchange constructors separate the two shapes. -/
inductive Exchanges (source : Skeleton) : Skeleton -> Prop where
  | same : Exchanges source source
  | wrap {t} (r : Route) : Exchanges source t -> Exchanges source (.exchange r t)

theorem Saturated.member_of_exchanges {g k a} (x : Saturated h a)
    (p : Tree .full h g a) (q : Tree .full h k a) (aq : q.check = true)
    (rel : Exchanges p.shape q.shape) (m : x.predicate p) : x.predicate q := by
  generalize target : q.shape = z at rel
  induction rel generalizing k with
  | same => exact (x.sameResultsMember_iff p q (x.membersTerminate _ m).1 aq
      (fun _ => by rw [target])).mp m
  | wrap r rel ih =>
    let .intro d (.intro perm (.intro t info)) := q.stripExchange target
    rw [info.1] at aq |-
    exact (x.exchangeMember_iff perm t).mpr (ih t aq info.2)

theorem Saturated.cutReduceLeftMember_iff {g d a c} (x : Saturated h c)
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c) (n : Nat)
    (ap : p.check = true) (aq : q.check = true) :
    x.predicate (.cut (p.reduce n).val q) <-> x.predicate (.cut p q) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [p.reduceSuccessor, ih _ (p.sweepAccepted ap)]
    exact x.cutLeftMember_iff p q (Bool.and_eq_true_iff.mpr (.intro ap aq))

theorem Saturated.contractMember_iff {d a c} (x : Saturated h c)
    (p : Tree .full h (.bang a :: .bang a :: d) c) : x.predicate (.contract p) <-> x.predicate p :=
  ProducerExchange.member_iff .contractBox UnarySweep.contract (fun _ => rfl) (fun _ => rfl) x p

theorem Saturated.contractFactMember_iff {d c} (x : Saturated h c) (f : Equational.Fact S N G)
    (p : Tree .full h (.fact f :: .fact f :: d) c) : x.predicate (.contractFact f p) <-> x.predicate p :=
  ProducerExchange.member_iff .contractTest (UnarySweep.contractFact f) (fun _ => rfl) (fun _ => rfl) x p

theorem Saturated.weakenMember_iff {d a c} (x : Saturated h c)
    (p : Tree .full h d c) : x.predicate (.weaken (A := a) p) <-> x.predicate p :=
  ProducerExchange.member_iff .weakenBox UnarySweep.weaken (fun _ => rfl) (fun _ => rfl) x p

theorem Saturated.factLeftMember_iff {d c} (x : Saturated h c) (f : Equational.Fact S N G)
    (p : Tree .full h d c) : x.predicate (.factL f p) <-> x.predicate p :=
  ProducerExchange.member_iff .weakenTest (UnarySweep.factL f) (fun _ => rfl) (fun _ => rfl) x p

/-- Contracting an entire reusable context preserves and reflects result
    membership, including mixed contexts of boxed assumptions and pure tests. -/
theorem Saturated.contractReusableMember_iff {d c} (x : Saturated h c)
    (g : Context S N P G) (ok : reusable g = true) (p : Tree .full h (g ++ (g ++ d)) c) :
    x.predicate (Tree.contractReusable g ok p).tree <-> x.predicate p := by
  induction g generalizing d with
  | nil => rfl
  | cons a gs ih =>
    let legal := Bool.and_eq_true_iff.mp ok
    unfold Tree.contractReusable
    cases a <;> try cases legal.1
    case' fixed b => cases b <;> try cases legal.1
    all_goals
      dsimp only [reusableHead]
      simp only [x.exchangeMember_iff, ih legal.2, x.contractMember_iff]
    all_goals
      exact (x.exchangeMember_iff _ _).trans
        ((x.contractFactMember_iff _ _).trans (x.exchangeMember_iff _ _))

end Candidates

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
