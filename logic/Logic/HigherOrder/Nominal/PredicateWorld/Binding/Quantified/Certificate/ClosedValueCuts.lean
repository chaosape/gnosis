import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SweepShape

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace ClosedValueCuts

/-- A value carries no assumptions. Promotion can nest to arbitrary depth. -/
inductive Value : Skeleton -> Prop where
  | one : Value .oneR
  | evidence : Value (.facts 0)
  | box {p} : Value p -> Value (.promote [] p)

private def fee : List Bool -> Nat
  | [] => 0
  | _ :: _ => 1

private theorem fee_le (bs : List Bool) : fee bs <= 1 := by cases bs <;> simp [fee]
private theorem fee_nil : fee [] = 0 := rfl
private theorem fee_nonempty {bs : List Bool} (ne : Not (bs = [])) : fee bs = 1 := by
  cases bs <;> simp_all [fee]
private theorem fee_erase (bs : List Bool) (i : Nat) : fee (bs.eraseIdx i) <= fee bs := by
  cases bs with
  | nil => exact Nat.le_refl 0
  | cons _ _ => exact fee_le _

/-- Exchanges preserve weight. A contraction budgets for two cuts into its
    premise. A promotion with an empty context adds no weight, so a closed
    value has weight one at every box depth. At a nonempty promotion, routing
    an accepted focus pays for the sweep even when its last input disappears. -/
def weight : Skeleton -> Nat
  | .exchange _ q => weight q
  | .cut _ q => 2 * weight q
  | .contractFact q | .contract q => 2 * weight q + 1
  | .promote bs q => weight q + fee bs
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q =>
    weight p + weight q + 1
  | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .derelict p | .weaken p
  | .allR p | .allL p | .exR p | .exL p | .allPredR p
  | .allPredL p | .exPredR p | .exPredL p | .blockR _ p | .blockL _ p
  | .factR p | .factL p | .rewrite _ p => weight p + 1
  | .oneR | .id | .topR _ | .zeroL _ | .facts _ | .absurdFacts _ _ => 1

/-- Every cut in the tree substitutes a closed value. -/
def Only : Skeleton -> Prop
  | .cut p q => Value p /\ Only q
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => Only p /\ Only q
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .promote _ p | .derelict p | .weaken p
  | .contract p | .allR p | .allL p | .exR p | .exL p | .allPredR p
  | .allPredL p | .exPredR p | .exPredL p | .blockR _ p | .blockL _ p
  | .factR p | .factL p | .contractFact p | .rewrite _ p => Only p
  | .oneR | .id | .topR _ | .zeroL _ | .facts _ | .absurdFacts _ _ => True

private theorem weight_pos (q : Skeleton) : 0 < weight q := by
  induction q <;> simp only [weight] <;> omega

theorem only_of_free (q : Skeleton) (free : q.active = false) : Only q := by
  induction q <;> simp_all [Only, Skeleton.active, Bool.or_eq_false_iff]

private theorem valueOnly {p : Skeleton} (v : Value p) : Only p /\ weight p = 1 /\ p.active = false := by
  induction v <;> simp_all [Only, weight, fee, Skeleton.active]

private theorem valueFree {p : Skeleton} (v : Value p) : p.active = false := (valueOnly v).2.2

private def Ready (p : Skeleton) : Skeleton -> Nat -> Prop
  | .exchange r q, i => Ready p q (r.pull i).1
  | .oneR, _ | .cut _ _, _ => False
  | .oneL _, i => i = 0 -> p = .oneR
  | .derelict _, i | .weaken _, i | .contract _, i =>
    i = 0 -> Exists fun b => p = .promote [] b
  | .factL _, i | .contractFact _, i => i = 0 -> p = .facts 0
  | .facts _, _ => p = .facts 0
  | .rewrite n _, i | .absurdFacts n _, i => i < n -> p = .facts 0
  | .promote bs _, _ => Not (bs = []) /\ Not (p = .oneR)
  | .blockL n _, i | .blockR n _, i => n <= i
  | .tensorL _, i | .lolliL _ _, i | .withL1 _, i
  | .withL2 _, i | .plusL _ _, i | .zeroL _, i | .allL _, i
  | .allPredL _, i | .exL _, i | .exPredL _, i => 0 < i
  | _, _ => True

private theorem routeBound {p : Skeleton} (v : Value p) (q : Skeleton) (i : Nat) (ok : Only q) :
    Only (Skeleton.consume p q i) /\ weight (Skeleton.consume p q i) <= 2 * weight q := by
  have small := valueOnly v
  induction q generalizing i <;> cases v <;> rw [Skeleton.consume.eq_def]
  all_goals
    try simp only [Skeleton.reusableTags, Skeleton.width] at *
    repeat' split
  all_goals
    try simp_all only [Skeleton.duplicateFact, Skeleton.pure, Skeleton.generic,
      Skeleton.produce, Skeleton.principal, List.replicate_succ, List.replicate_zero, List.nil_append,
      Skeleton.contractList, Nat.reduceSub, Skeleton.weakenList, weight, Only, fee_nil,
      Nat.add_zero, Nat.zero_add, true_and]
    all_goals grind [Value.one, Value.evidence, Value.box, fee_erase, fee_le, fee_nonempty]

private theorem routeLt {p : Skeleton} (v : Value p) (q : Skeleton) (i : Nat)
    (ok : Only q) (r : Ready p q i) :
    weight (Skeleton.consume p q i) < 2 * weight q := by
  have small : weight p = 1 := (valueOnly v).2.1
  induction q generalizing i <;> cases v <;> rw [Skeleton.consume.eq_def]
  all_goals
    try simp only [Skeleton.reusableTags, Skeleton.width] at *
    repeat' split
  all_goals
    try simp_all only [Skeleton.duplicateFact, Skeleton.pure, Skeleton.generic,
      Skeleton.produce, Skeleton.principal, List.replicate_succ, List.replicate_zero, List.nil_append,
      Skeleton.contractList, Nat.reduceSub, Skeleton.weakenList, weight, Only, fee_nil, Ready,
      Nat.add_zero, Nat.zero_add]
    all_goals grind [routeBound, Value.one, Value.evidence, Value.box, fee_erase, fee_le, fee_nonempty]

private def View {P G} (p : Skeleton) : Formula S N P G -> Prop
  | .fixed .one => p = .oneR
  | .fixed (.equal _ _) | .fixed (.fresh _ _ _ _) => p = .facts 0
  | .bang _ => Exists fun b => p = .promote [] b
  | _ => False

private theorem shapeView {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (v : Value p.shape) : View p.shape a := by
  generalize eq : p.shape = sk at v |-
  cases v with
  | one => cases p <;> first | exact rfl | cases eq
  | box => cases p <;> first | exact .intro _ rfl | cases eq
  | evidence =>
    cases p <;> try cases eq
    rename_i f _
    cases f <;> rfl

private theorem factView {P G p} (f : Equational.Fact S N G)
    (v : View (P := P) p (.fact f)) : p = .facts 0 := by cases f <;> exact v

private theorem pureFocus {P G p} {fs : List (Equational.Fact S N G)} {a rest}
    (i : Focus a (fs.map (Formula.fact (P := P))) rest) (v : View p a) :
    p = .facts 0 := by
  cases i.unmap Formula.fact fs with
  | found _ eq =>
    rw [<- eq] at v
    exact factView _ v

private theorem purePrefix {P G p} (fs : List (Equational.Fact S N G))
    {side rest : Context S N P G} {a} (i : Focus a (fs.map Formula.fact ++ side) rest)
    (v : View p a) (lt : i.index < fs.length) : p = .facts 0 := by
  have pos := i.split_index (fs.map Formula.fact) side
  generalize i.split (fs.map Formula.fact) side = choice at pos
  cases choice with
  | left j => exact pureFocus j v
  | right j => simp only [Focus.Split.locate, List.length_map] at pos; omega

private theorem afterBlock {P G s p} {allowed : List.Mem s N}
    (bs : Context S N P (s :: G)) {side rest : Context S N P G} {a}
    (i : Focus a (bs.map (Formula.nabla s allowed) ++ side) rest)
    (v : View p a) : bs.length <= i.index := by
  have pos := i.split_index (bs.map (Formula.nabla s allowed)) side
  generalize i.split (bs.map (Formula.nabla s allowed)) side = choice at pos
  cases choice with
  | left j =>
    cases j.unmap (Formula.nabla s allowed) bs with
    | found _ same => rw [<- same] at v; exact False.elim v
  | right j => simp only [Focus.Split.locate, List.length_map] at pos; omega

private theorem focusReusable {P G} {a : Formula S N P G} {g rest}
    (i : Focus a g rest) (ok : reusable g = true) : reusableFormula a = true := by
  induction i with
  | head => exact (Bool.and_eq_true_iff.mp ok).1
  | tail _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

private theorem promotionReady {P G p} {a : Formula S N P G} {g rest}
    (i : Focus a g rest) (ok : reusable g = true) (v : View p a) :
    Not (flags g = []) /\ Not (p = .oneR) := by
  refine .intro ?_ ?_
  . cases i <;> intro eq <;> cases eq
  . cases (reusableFormula_iff a).mp (focusReusable i ok) with
    | inl box =>
      let .intro b eq := box
      rw [eq] at v
      let .intro t vt := v
      rw [vt]
      intro impossible; cases impossible
    | inr fact =>
      let .intro f eq := fact
      rw [eq] at v
      rw [factView f v]
      intro impossible; cases impossible

private theorem typedReady {P G} {h : History S N P G} {g c} (q : Tree .full h g c) :
    forall {p a rest} (i : Focus a g rest), View p a -> q.check = true ->
      q.hasCut = false -> Ready p q.shape i.index := by
  induction q <;> intro p a rest i v ok free
  case exchange perm q ih =>
    change Ready p q.shape (perm.route.pull i.index).1
    rw [perm.route_pull i]
    exact ih (perm.pullback i).selected v ok free
  case cut => cases free
  case oneR => cases i
  case facts => exact pureFocus i v
  case rewrite => exact purePrefix _ i v
  case absurdFacts => exact purePrefix _ i v
  case blockR => exact afterBlock _ i v
  case blockL => exact afterBlock _ i v
  case promote => exact promotionReady i (Bool.and_eq_true_iff.mp ok).1 v
  all_goals first
    | exact True.intro
    | cases i with
      | head => first | exact fun _ => v | exact fun _ => factView _ v | exact False.elim v
      | tail _ => first | exact Nat.zero_lt_succ _ | exact fun eq => by cases eq

private def Progress (p : Skeleton) : Prop :=
  Only p.sweep /\ weight p.sweep <= weight p /\ (p.active = true -> weight p.sweep < weight p)

private theorem cutProgress {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (v : Value p.shape) (ok : Only q.shape) (accepted : q.check = true)
    (ih : Progress q.shape) : Progress (.cut p.shape q.shape) := by
  simp only [Progress, Skeleton.sweep, valueFree v, Bool.false_eq_true, ite_false,
    Skeleton.active, weight, true_implies]
  cases active : q.shape.active with
  | true =>
    have lt := ih.2.2 active
    simp only [ite_true, Only, weight]
    exact .intro (.intro v ih.1) (.intro (by omega) (by omega))
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have legal := typedReady q Focus.head (shapeView p v) accepted (q.shape_active.symm.trans active)
    have lt := routeLt v q.shape 0 ok legal
    split
    next =>
      have pos := weight_pos q.shape
      exact .intro ok (.intro (by omega) (by omega))
    next =>
      exact .intro (routeBound v q.shape 0 ok).1 (.intro (Nat.le_of_lt lt) lt)

private theorem progress {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (ap : p.check = true) (ok : Only p.shape) : Progress p.shape := by
  induction p with
  | cut p q _ ih =>
    have aq := (Bool.and_eq_true_iff.mp ap).2
    exact cutProgress p q ok.1 ok.2 aq (ih aq ok.2)
  | _ =>
    simp only [Tree.check, Bool.and_eq_true, Tree.shape, Progress, Skeleton.sweep,
      Skeleton.active, weight, Only, Bool.or_eq_true, Bool.false_eq_true,
      false_implies, and_true, true_and] at *
    all_goals grind

/-- Every guarded step decreases the consumer weight, including contraction
    at an arbitrarily nested box. Other rules in a consumer are unrestricted. -/
theorem accessible {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (accepted : p.check = true) (ok : Only p.shape) : Acc Next p := by
  apply Acc.intro p
  intro q step
  have move := progress p accepted ok
  have shape : q.shape = p.shape.sweep := by rw [step.2, p.shape_sweep accepted]
  have smaller : weight q.shape < weight p.shape := by
    rw [shape]
    exact move.2.2 (p.shape_active.trans step.1)
  exact accessible q (step.accepted accepted) (by rw [shape]; exact move.1)
termination_by weight p.shape

theorem cutTerminates {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (v : Value p.shape) (ap : p.check = true)
    (q : Tree .full h (a :: d) c) (aq : q.check = true) (finite : Terminates q) :
    Terminates (.cut p q) := by
  let .intro n free := finite
  apply (cutReduceRightTerminates_iff p q n (terminatesOfCutFree _ (p.shape_active.symm.trans
    (valueFree v)))).mp
  exact accessibleTerminates _ (accessible _ (Bool.and_eq_true_iff.mpr (.intro ap
    (q.reduceAccepted n aq))) (.intro v (only_of_free _ ((q.reduce n).val.shape_active.trans free))))

end ClosedValueCuts
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
