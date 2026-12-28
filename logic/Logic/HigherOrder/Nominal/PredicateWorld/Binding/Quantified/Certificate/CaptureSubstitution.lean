import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CaptureRouting

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open Skeleton SharedUse
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- The proof finishes at a contextually valid core surrounded by structural
    rules. The credits are universally quantified and can be chosen using
    the rest of the substitution sequence. -/
def Supported (I : Assignment h) {g c} (p : Tree .full h g c) : Prop :=
  forall ws, types ws = g -> Exists fun z =>
    p.shape.Evaluates z /\ Nonempty (Framed I c ws z)

private theorem wireHead {a : Formula S N P G} {d} (ws : Wires) (eq : types ws = a :: d) :
    Exists fun n => Exists fun ds => ws = (a,n) :: ds /\ types ds = d := by
  cases ws with
  | nil => cases eq
  | cons w ws =>
    cases w with
    | mk b n =>
      have parts : b = a /\ types ws = d := List.cons.inj eq
      exact .intro n (.intro ws (.intro (by rw [parts.1]) parts.2))

private theorem wireSplit (g d : Context S N P G) (ws : Wires) (eq : types ws = g ++ d) :
    Exists fun caps => Exists fun rest => ws = caps ++ rest /\ types caps = g /\ types rest = d := by
  induction g generalizing ws with
  | nil => exact .intro [] (.intro ws (.intro rfl (.intro rfl eq)))
  | cons a gs ih =>
    let .intro n (.intro ds (.intro shape tail)) := wireHead ws eq
    let .intro cs (.intro rs (.intro es (.intro ec er))) := ih ds tail
    exact .intro ((a,n)::cs) (.intro rs (.intro (by rw [shape, es]; rfl) (.intro (congrArg (a :: .) ec) er)))

private theorem wirePerm {g d : Context S N P G} (r : Permutation g d) (ws : Wires)
    (eq : types ws = d) : Exists fun gs => Exists fun t : Permutation gs ws =>
      types gs = g /\ t.route = r.route := by
  induction r generalizing ws with
  | nil => cases ws with
           | nil => exact .intro [] (.intro .nil (.intro rfl rfl))
           | cons _ _ => cases eq
  | cons a r ih =>
    let .intro n (.intro ds (.intro shape tail)) := wireHead ws eq
    let .intro gs (.intro t pair) := ih _ tail
    subst ws
    exact .intro ((a,n)::gs) (.intro (.cons (a,n) t) (.intro (congrArg (a :: .) pair.1) (congrArg Route.keep pair.2)))
  | swap a b d =>
    let .intro m (.intro bs (.intro shape tail)) := wireHead ws eq
    let .intro n (.intro ds (.intro shape' tail')) := wireHead bs tail
    subst ws; subst bs
    exact .intro ((b,n)::(a,m)::ds) (.intro (.swap _ _ _) (.intro (congrArg (fun x => b::a::x) tail') rfl))
  | trans r t ir it =>
    let .intro ds (.intro t' p) := it ws eq
    let .intro gs (.intro r' q) := ir ds p.1
    exact .intro gs (.intro (.trans r' t') (.intro q.1 (by change Route.trans r'.route t'.route = Route.trans r.route t.route; rw [q.2, p.2])))

private theorem sameContext {I : Assignment h} {g c z}
    (p : Tree .full h g c) (v : GeneratorValid I p) (eq : p.shape = z) (ws : Wires) (ctx : types ws = g) :
    Nonempty (Framed I c ws z) := by
  subst g
  exact .intro (.leaf p v eq)

theorem GeneratorValid.supported (I : Assignment h) {g c} (p : Tree .full h g c) (v : GeneratorValid I p) : Supported I p := by
  intro ws ctx
  let .intro ok (.intro n done) := (I c).membersTerminate _ (v .empty trivial trivial)
  have ev : p.shape.Evaluates (p.reduce n).val.shape := .intro n
    (.intro (p.shape_reduce n ok).symm ((p.reduce n).val.shape_active.trans done))
  exact .intro _ (.intro ev (sameContext _ (v.of_results (p.reduceAccepted _ ok) ev.sameResults) rfl ws ctx))

theorem Supported.exchange {I : Assignment h} {g d c} (r : Permutation g d)
    (p : Tree .full h g c) (hp : Supported I p) : Supported I (.exchange r p) := by
  intro ws eq
  let .intro gs (.intro t (.intro ctx route)) := wirePerm r ws eq
  let .intro z (.intro ez (.intro f)) := hp gs ctx
  refine .intro _ (.intro ?_ (.intro (.perm t f)))
  change (Skeleton.exchange r.route p.shape).Evaluates _
  rw [<- route]; exact ez.exchange t.route

private theorem idCtx {g a} (p : Tree .full h g a) (isId : p.shape = .id) : g = [a] := by
  cases p <;> first | rfl | cases isId

theorem Supported.supply {I : Assignment h} {g d a c} (v : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (vm : (I a).predicate v) (gen : AdmissibleInput v)
    (hq : Supported I q) : Supported I (.cut v q) := by
  intro ws eq
  let .intro av (.intro n done) := (I a).membersTerminate _ vm
  let p := (v.reduce n).val
  have vp : v.shape.Evaluates p.shape := .intro n (.intro (v.shape_reduce n av).symm (p.shape_active.trans done))
  by_cases id : p.shape = .id
  . have ctx : types ws = a :: d := eq.trans (by rw [idCtx p id]; rfl)
    let .intro z (.intro ez f) := hq ws ctx
    exact .intro z (.intro ((evaluates_cut_iff vp ez z).mpr (by rw [id]; exact .done ez.free)) f)
  have canonical := (gen n done).resolve_left id
  let .intro caps (.intro rest (.intro ew (.intro ec er))) := wireSplit g d ws eq
  subst ws; subst g; subst d
  let credit := credits caps + 1
  let .intro z (.intro ez (.intro f)) := hq ((a,credit) :: rest) rfl
  let .intro out (.intro reached (.intro f' _)) := f.route p ((I a).reduceMember_iff v n av |>.mpr vm)
    canonical done id (Nat.lt_succ_self _) Focus.head ez.free
  refine .intro out (.intro ((evaluates_cut_iff vp ez out).mpr ?_) (.intro f'))
  rwa [show interact p.shape z = p.shape.consume z 0 from by unfold interact; split <;> simp_all]

theorem Supported.weaken {I : Assignment h} {a d c}
    (q : Tree .full h d c) (hq : Supported I q) : Supported I (.weaken (A := a) q) := by
  intro ws eq
  let .intro n (.intro ds (.intro shape ctx)) := wireHead ws eq
  subst ws
  let .intro z (.intro ez (.intro frame)) := hq ds ctx
  have wrap : SweepWrapper Skeleton.weaken := .mk (fun _ => rfl) (fun _ => rfl)
  exact .intro _ (.intro (wrap.eval ez) (.intro (.drop (.box a) frame)))

theorem Supported.factL {I : Assignment h} {d c} (f : Equational.Fact S N G)
    (q : Tree .full h d c) (hq : Supported I q) : Supported I (.factL f q) := by
  intro ws eq
  let .intro n (.intro ds (.intro shape ctx)) := wireHead ws eq
  subst ws
  let .intro z (.intro ez (.intro frame)) := hq ds ctx
  have wrap : SweepWrapper Skeleton.factL := .mk (fun _ => rfl) (fun _ => rfl)
  exact .intro _ (.intro (wrap.eval ez) (.intro (.drop (.fact f) frame)))

theorem Supported.contract {I : Assignment h} {a d c}
    (q : Tree .full h (.bang a :: .bang a :: d) c) (hq : Supported I q) :
    Supported I (.contract q) := by
  intro ws eq
  let .intro n (.intro ds (.intro shape ctx)) := wireHead ws eq
  subst ws
  let .intro z (.intro ez (.intro f)) := hq ((.bang a,n) :: (.bang a,n) :: ds)
    (by change Formula.bang a :: Formula.bang a :: types ds = _; rw [ctx])
  have wrap : SweepWrapper Skeleton.contract := .mk (fun _ => rfl) (fun _ => rfl)
  exact .intro _ (.intro (wrap.eval ez) (.intro (.copy (.box a) f)))

theorem Supported.contractFact {I : Assignment h} {d c} (f : Equational.Fact S N G)
    (q : Tree .full h (.fact f :: .fact f :: d) c) (hq : Supported I q) :
    Supported I (.contractFact f q) := by
  intro ws eq
  let .intro n (.intro ds (.intro shape ctx)) := wireHead ws eq
  subst ws
  let .intro z (.intro ez (.intro fr)) := hq ((.fact f,n) :: (.fact f,n) :: ds)
    (by change Formula.fact f :: Formula.fact f :: types ds = _; rw [ctx])
  have wrap : SweepWrapper Skeleton.contractFact := .mk (fun _ => rfl) (fun _ => rfl)
  exact .intro _ (.intro (wrap.eval ez) (.intro (.copy (.fact f) fr)))

theorem Supported.substitutions {I : Assignment h} {g d c} (q : Tree .full h g c)
    (hq : Supported I q) (s : Substitutions h g d) (ok : Reducible I s) (gen : GeneratorInputs s) :
    Supported I (s.apply q) := by
  induction s with
  | empty => exact hq
  | exchange _ r ih => exact Supported.exchange r _ (ih ok gen)
  | supply _ p ih => exact Supported.supply p _ ok.2 gen.2 (ih ok.1 gen.1)

theorem Supported.member {I : Assignment h} {g c} (p : Tree .full h g c) (ok : p.check = true)
    (sup : Supported I p) : (I c).predicate p := by
  let ws := g.map (fun a => (a,0))
  have ctx : types ws = g := by simp [types, ws, List.map_map, Function.comp_def]
  let .intro z (.intro ev (.intro f)) := sup ws ctx
  let .intro t (.intro ht m) := f.member
  exact ((I c).sameResultsMember_iff p t ok ((I c).membersTerminate _ m).1 (by
    rw [ht]; exact ev.sameResults)).mpr m

/-- On accepted certificates, framed evaluation characterizes validity for
    the very same substitution schedules as the leaf induction hypothesis. -/
theorem generatorValid_iff_supported (I : Assignment h) {g c} (p : Tree .full h g c) :
    GeneratorValid I p <-> p.check = true /\ Supported I p := by
  constructor
  . intro v
    exact .intro ((I c).membersTerminate _ (v .empty trivial trivial)).1 (GeneratorValid.supported I p v)
  . intro hp d s good gen
    exact (hp.2.substitutions p s good gen).member _ (s.accepts (good.accepted s) p hp.1)

theorem GeneratorValid.contract {I : Assignment h} {a d c} {q : Tree .full h (.bang a :: .bang a :: d) c}
    (ih : GeneratorValid I q) : GeneratorValid I (.contract q) := by
  let hp := (generatorValid_iff_supported I q).mp ih
  intro _ s ok gen
  exact (generatorValid_iff_supported I (.contract q)).mpr (.intro hp.1 (hp.2.contract q)) s ok gen

theorem GeneratorValid.contractFact {I : Assignment h} {d c} (f : Equational.Fact S N G)
    {q : Tree .full h (.fact f :: .fact f :: d) c} (ih : GeneratorValid I q) :
    GeneratorValid I (.contractFact f q) := by
  let hp := (generatorValid_iff_supported I q).mp ih
  intro _ s ok gen
  exact (generatorValid_iff_supported I (.contractFact f q)).mpr (.intro hp.1 (hp.2.contractFact f q)) s ok gen

theorem GeneratorValid.weaken {I : Assignment h} {a d c} {q : Tree .full h d c} (ih : GeneratorValid I q) :
    GeneratorValid I (.weaken (A := a) q) := by
  let hp := (generatorValid_iff_supported I q).mp ih
  intro _ s ok gen
  exact (generatorValid_iff_supported I (.weaken (A := a) q)).mpr (.intro hp.1 (hp.2.weaken q)) s ok gen

theorem GeneratorValid.factL {I : Assignment h} {d c} (f : Equational.Fact S N G)
    {q : Tree .full h d c} (ih : GeneratorValid I q) : GeneratorValid I (.factL f q) := by
  let hp := (generatorValid_iff_supported I q).mp ih
  intro _ s ok gen
  exact (generatorValid_iff_supported I (.factL f q)).mpr (.intro hp.1 (hp.2.factL f q)) s ok gen

theorem AdmissibleInput.promote {g a} (p : Tree .full h g a) (legal : reusable g = true) :
    AdmissibleInput (.promote p) := by
  intro n _
  have red : ((Tree.promote p).reduce n).val = .promote (p.reduce n).val := UnarySweep.promote.reduce p n
  rw [red]
  refine .inr (.intro (fun _ _ => .intro legal (.intro _ rfl)) ?_)
  intro f eq
  cases f <;> cases eq

theorem AdmissibleInput.facts {fs f} (p : FactTree h.terms fs f) :
    AdmissibleInput (Tree.facts (h := h) p) := by
  apply Generator.admissible _ rfl
  constructor
  . intro b eq
    cases f <;> cases eq
  . intro _ _
    have legal : reusable (P := P) (fs.map Formula.fact) = true := by
      clear p
      induction fs with
      | nil => rfl
      | cons f fs ih =>
        have yes := (reusableFormula_iff (P := P) (Formula.fact f)).mpr (.inr (.intro f rfl))
        change (reusableFormula _ && reusable _) = true
        exact Bool.and_eq_true_iff.mpr (.intro yes ih)
    exact .intro legal (.intro (by simpa only [List.length_map] using flags_facts (P := P) fs)
      (by simp only [Tree.shape, List.length_map]))

theorem AdmissibleInput.linear {g a} (p : Tree .full h g a) (linear : reusableFormula a = false) :
    AdmissibleInput p := by
  have no : Not (reusableFormula a = true) := by rw [linear]; decide
  intro _ _
  exact .inr (.intro (fun b eq => (no ((reusableFormula_iff a).mpr (.inl (.intro b eq)))).elim)
    (fun f eq => (no ((reusableFormula_iff a).mpr (.inr (.intro f eq)))).elim))

/-- For the ordinary termination observation of a contracted box, testing
    generation suffices even for a boxed candidate member of another shape. -/
theorem GeneratorValid.contractionTest {I : Assignment h} {a c d}
    (box : I (.bang a) = Candidates.exponential (I a))
    {q : Tree .full h (.bang a :: .bang a :: d) c} (ih : GeneratorValid I q) :
    Candidates.Tests (Candidates.exponential (I a)).predicate (.contract q) := by
  apply (SplitUse.contractTest_iff (I a) q).mpr
  refine .intro ((I c).membersTerminate _ (ih .empty trivial trivial)) ?_
  intro g p legal hp
  have mem : (I (.bang a)).predicate (.promote p) := by
    rw [box]
    exact Candidates.exponentialIntro _ p legal hp
  have gen := AdmissibleInput.promote p legal
  apply ((I c).membersTerminate _ ?_).2
  exact ih (.supply (.exchange (.supply .empty (.promote p)) (Permutation.pullFront _ g d)) (.promote p))
    (.intro (.intro trivial mem) mem) (.intro (.intro trivial gen) gen)

/-- An arbitrary finite sequence of generator supplies and exchanges can
    target the captures introduced by any earlier supply. The output belongs
    to its result candidate, so every test of that candidate terminates. -/
theorem contractUnderSubstitutions {I : Assignment h} {d e a c}
    (q : Tree .full h (.bang a :: .bang a :: d) c) (ih : GeneratorValid I q)
    (s : Substitutions h (.bang a :: d) e) (ok : Reducible I s) (gen : GeneratorInputs s) :
    (I c).predicate (s.apply (.contract q)) :=
  ih.contract s ok gen

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
