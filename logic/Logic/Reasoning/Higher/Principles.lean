import Logic.Reasoning.Higher.Interpretation

/-! Leastness and greatestness inside a Kripke implication. An invariant
need only be closed at worlds above the one where the premise was proved. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst FixedPoints

variable {M : Model K} {S : List Ty}

def Above (M : Model K) (w : World M) (p q : Relation M.frame (Input K S)) :=
  forall v, M.frame.le w v -> forall x, p.holds v x -> q.holds v x

variable {p q : Relation M.frame (Input K S)} {w : World M}

theorem Body.local_mono (d : Body S V) (e : Subst V K) (inc : Above M w p q)
    (h : d.holds M p w e) : d.holds M q w e := by
  induction d generalizing w with
  | call => exact inc w (M.frame.refl w) _ h
  | test | eq => exact h
  | guard _ _ _ ih =>
    intro v le test
    exact ih e (fun _ k => inc _ (M.frame.trans le k)) (h v le test)
  | both _ _ ih jh => exact And.intro (ih e inc h.1) (jh e inc h.2)
  | either _ _ ih jh => exact h.elim (fun l => Or.inl (ih e inc l)) (fun r => Or.inr (jh e inc r))
  | all _ _ ih =>
    intro v le x
    exact ih _ (fun _ k => inc _ (M.frame.trans le k)) (h v le x)
  | ex _ _ ih =>
    cases h; rename_i x hx
    exact Exists.intro x (ih _ inc hx)
  | nabla _ ih => exact Generic.map h (fun _ hn => ih _ inc hn)

theorem Body.above (d : Block S) (inc : Above M w p q) :
    Above M w ((operator M d).step p) ((operator M d).step q) := by
  intro v le z
  cases z with
  | atSlot i x =>
    induction x using Quotient.inductionOn with
    | _ t => exact (d.get i).local_mono (push t empty) (fun _ k => inc _ (M.frame.trans le k))

theorem Body.leastAbove (d : Block S) (closed : Above M w ((operator M d).step p) p) :
    Above M w (operator M d).least p := by
  let op := operator M d
  let localP : Relation M.frame (Input K S) :=
    { holds := fun v x => forall u, M.frame.le v u -> M.frame.le w u -> p.holds u x
      future := fun le h u vu => h u (M.frame.trans le vu) }
  have sub : Above M w localP p := fun v wv _ h => h v (M.frame.refl v) wv
  have pre : Below (op.step localP) localP := by
    intro v x h u vu wu
    exact closed u wu x (Body.above d sub u wu x ((op.step localP).future vu h))
  exact fun v wv x h => sub v wv x (op.inductionRule localP pre v x h)

theorem Body.greatestAbove (d : Block S) (closed : Above M w p ((operator M d).step p)) :
    Above M w p (operator M d).greatest := by
  let op := operator M d
  let localP : Relation M.frame (Input K S) :=
    { holds := fun v x => M.frame.le w v /\ p.holds v x
      future := fun le h => And.intro (M.frame.trans h.1 le) (p.future le h.2) }
  have sub : Above M w p localP := fun _ le _ h => And.intro le h
  have post : Below localP (op.step localP) := by
    intro v x h
    exact Body.above d sub v h.1 x (closed v h.1 x h.2)
  exact fun v wv x h => op.coinductionRule localP post v x (sub v wv x h)

/-- Requiring every clause is essential. No component can use the
simultaneous hypothesis while bypassing another component's step. -/
theorem entails_components (w : World M) (A B : Family S) :
    Forces M w empty (entails A B) <->
    forall a (i : Var S a), Forces M w empty (.all a (.imp (A a i) (B a i))) := by
  induction S with
  | nil =>
    constructor
    next => intro _ _ i; cases i
    next => exact fun _ _ _ h => h
  | cons s rest ih =>
    rw [entails, Forces, ih]
    constructor
    next =>
      intro h _ i
      cases i with
      | head => exact h.1
      | tail => exact h.2 _ _
    next => exact fun h => And.intro (h _ (.head s)) (fun a i => h a (.tail s i))

theorem entails_iff (w : World M) (A B : Family S) :
    Forces M w empty (entails A B) <->
    Above M w (invariant M A) (invariant M B) := by
  rw [entails_components]
  constructor
  next =>
    intro h v le z
    cases z with
    | atSlot i x =>
      induction x using Quotient.inductionOn with
      | _ t => exact h _ i v le t v (M.frame.refl v)
  next =>
    exact fun h a i _ le x u vu => h u (M.frame.trans le vu) (.atSlot i (Quotient.mk _ x))

/-- The nominal extensionality law relies on the syntactic carrier. It
would be invalid in the full class of finitely supported functions. -/
theorem Principle.valid (M : Model K) (w : World M) (rule : Principle) :
    Forces M w empty rule.law := by
  cases rule with
  | fold k d =>
    rw [law, entails_iff, step_meaning, point_meaning]
    exact fun v _ x => (Body.equation k d v x).mpr
  | unfoldAt k d =>
    rw [law, entails_iff, step_meaning, point_meaning]
    exact fun v _ x => (Body.equation k d v x).mp
  | induction d i =>
    rw [law, Forces]
    intro v _ h
    rw [entails_iff, step_meaning] at h
    rw [entails_iff, point_meaning]
    exact Body.leastAbove d h
  | coinduction d i =>
    rw [law, Forces]
    intro v _ h
    rw [entails_iff, step_meaning] at h
    rw [entails_iff, point_meaning]
    exact Body.greatestAbove d h
  | genericExt a =>
    intro v _ f u _ g z _ h
    exact (sample_ext (a := a) (Quotient.mk _ f) (Quotient.mk _ g)).mp h

end Logic.Reasoning.Higher
