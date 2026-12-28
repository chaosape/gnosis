import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.NullaryCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TensorCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ImplicationCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.AdditiveCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ExponentialCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InstanceTransport
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionArguments
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.QuantifierCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Scope
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureFactCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation

open Logic.HigherOrder.Quantified (identitySubstitution composeSubstitution
  weakeningSubstitution liftSubstitution)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding (appendSubstitution underArguments
  captureArguments)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)

variable {S : Signature} {N : List (Ty S.arity)}

theorem Saturated.ext {P G} {h : History S N P G} {a : Formula S N P G}
    {x y : Saturated h a} (predicate : @Eq (Predicate h a) x.predicate y.predicate) : x = y := by
  cases x
  cases y
  congr

def Saturated.retype {P G} {h : History S N P G} {a b : Formula S N P G}
    (eq : a = b) (x : Saturated h a) : Saturated h b :=
  Eq.rec (motive := fun z _ => Saturated h z) x eq

/-- Reindexing a saturated candidate by a formula equality is the same as
    retyping every consumer by the reverse equality. No semantic hypothesis
    about formula equality is needed. -/
theorem Saturated.retypeTests_iff {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b) (x : Saturated h a) {d c}
    (q : Tree .full h (b :: d) c) :
    Tests (Saturated.retype eq x).predicate q <->
      Tests x.predicate
        (q.retype (congrArg (fun formula => formula :: d) eq.symm) rfl) := by
  cases eq
  rfl

theorem Saturated.retypeMember {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b)
    (x : Saturated h a) {g : Context S N P G} (p : Tree .full h g b) :
    (Saturated.retype eq x).predicate p <->
      x.predicate (p.retype rfl eq.symm) := by
  subst b
  rfl

theorem Saturated.retype_cutFree {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b) :
    Saturated.retype eq (cutFreeCandidate h a) = cutFreeCandidate h b := by
  cases eq
  rfl

theorem Saturated.retype_proofIrrel {P G} {h : History S N P G}
    {a b : Formula S N P G} (one two : a = b) (x : Saturated h a) :
    Saturated.retype one x = Saturated.retype two x := by
  rw [Subsingleton.elim one two]

theorem Saturated.retype_trans {P G} {h : History S N P G}
    {a b c : Formula S N P G} (one : a = b) (two : b = c) (x : Saturated h a) :
    Saturated.retype two (Saturated.retype one x) =
      Saturated.retype (one.trans two) x := by
  cases one
  cases two
  rfl

namespace PushSame

theorem terminationOfShape {Q H} {k : History S N Q H}
    {g1 g2 : Context S N Q H} {c1 c2 : Formula S N Q H}
    (p : Tree .full k g1 c1) (q : Tree .full k g2 c2)
    (checkEq : p.check = q.check) (shapeEq : p.shape = q.shape) :
    CheckedTerminating p <-> CheckedTerminating q := by
  constructor
  case mp =>
    intro checkedRun
    have ok : q.check = true :=
      Eq.rec (motive := fun z _ => z = true) checkedRun.1 checkEq
    exact .intro ok ((Tree.sameShape_terminates_iff p q checkedRun.1 ok shapeEq).mp checkedRun.2)
  case mpr =>
    intro checkedRun
    have ok : p.check = true :=
      Eq.rec (motive := fun z _ => z = true) checkedRun.1 checkEq.symm
    exact .intro ok ((Tree.sameShape_terminates_iff p q ok checkedRun.1 shapeEq).mpr checkedRun.2)

theorem imageTestsOfShape {P G} {h : History S N P G} {Q H} {k : History S N Q H}
    {a : Formula S N P G} (x : Saturated h a)
    (m n : WorldMap h k) {dm cn dn : _} {cm : Formula S N Q H}
    (qm : Tree .full k (m.apply a :: dm) cm)
    (qn : Tree .full k (n.apply a :: dn) cn)
    (checkEq : qm.check = qn.check) (shapeEq : qm.shape = qn.shape) :
    Tests (Image x m) qm <-> Tests (Image x n) qn := by
  constructor
  case mp =>
    intro test
    refine .intro ((terminationOfShape qm qn checkEq shapeEq).mp test.1) ?_
    intro side r member
    cases member with
    | mapped p hp =>
      have pm := test.2 _ (.mapped p hp)
      have okp := x.membersTerminate p hp
      have okpm := p.transportAccepted m okp.1
      have okpn := p.transportAccepted n okp.1
      have pShape : (p.transport m).tree.shape = (p.transport n).tree.shape :=
        (p.shape_transport m okp.1).trans (p.shape_transport n okp.1).symm
      have cutShape : (Tree.cut (p.transport m).tree qm).shape =
          (Tree.cut (p.transport n).tree qn).shape := by
        simp only [Tree.shape, pShape, shapeEq]
      have okqm := test.1.1
      have okqn : qn.check = true :=
        Eq.rec (motive := fun z _ => z = true) okqm checkEq
      have leftOk : (Tree.cut (p.transport m).tree qm).check = true :=
        (by simp [Tree.check, fullMode, okpm, okqm])
      have rightOk : (Tree.cut (p.transport n).tree qn).check = true :=
        (by simp [Tree.check, fullMode, okpn, okqn])
      exact (Tree.sameShape_terminates_iff _ _ leftOk rightOk cutShape).mp pm
  case mpr =>
    intro test
    refine .intro ((terminationOfShape qm qn checkEq shapeEq).mpr test.1) ?_
    intro side r member
    cases member with
    | mapped p hp =>
      have pn := test.2 _ (.mapped p hp)
      have okp := x.membersTerminate p hp
      have okpm := p.transportAccepted m okp.1
      have okpn := p.transportAccepted n okp.1
      have pShape : (p.transport m).tree.shape = (p.transport n).tree.shape :=
        (p.shape_transport m okp.1).trans (p.shape_transport n okp.1).symm
      have cutShape : (Tree.cut (p.transport m).tree qm).shape =
          (Tree.cut (p.transport n).tree qn).shape := by
        simp only [Tree.shape, pShape, shapeEq]
      have okqn := test.1.1
      have okqm : qm.check = true :=
        Eq.rec (motive := fun z _ => z = true) okqn checkEq.symm
      have leftOk : (Tree.cut (p.transport m).tree qm).check = true :=
        (by simp [Tree.check, fullMode, okpm, okqm])
      have rightOk : (Tree.cut (p.transport n).tree qn).check = true :=
        (by simp [Tree.check, fullMode, okpn, okqn])
      exact (Tree.sameShape_terminates_iff _ _ leftOk rightOk cutShape).mpr pn

end PushSame

/-- Saturation of exact images depends only on the extracted substitution,
    not on the syntax tree of the world map. -/
theorem Saturated.pushSame {P G} {h : History S N P G} {Q H} {k : History S N Q H}
    {a : Formula S N P G} (x : Saturated h a)
    (m n : WorldMap h k) (same : m.SameSubstitution n) :
    Saturated.retype (same.apply a) (x.push m) = x.push n := by
  apply Saturated.ext
  funext g p
  rw [Saturated.retypeMember]
  apply propext
  constructor
  case mp =>
    intro member
    have okp : p.check = true :=
      (Tree.retype_check rfl (same.apply a).symm p).symm.trans member.1
    refine .intro okp ?_
    intro d c q test
    let qBack := q.retype (congrArg (fun z => z :: d) (same.apply a).symm) rfl
    have testBack : Tests (Image x m) qBack :=
      (PushSame.imageTestsOfShape x m n qBack q
        (Tree.retype_check _ rfl q) (Tree.shape_retype _ rfl q)).mpr test
    have reduced := member.2 qBack testBack
    have pShape : (p.retype rfl (same.apply a).symm).shape = p.shape :=
      Tree.shape_retype rfl (same.apply a).symm p
    have qShape : qBack.shape = q.shape :=
      Tree.shape_retype _ rfl q
    have cutShape : (Tree.cut (p.retype rfl (same.apply a).symm) qBack).shape =
        (Tree.cut p q).shape := by
      simp only [Tree.shape, pShape, qShape]
    have leftOk : (Tree.cut (p.retype rfl (same.apply a).symm) qBack).check = true :=
      (by simp [Tree.check, fullMode, member.1, testBack.1.1])
    have rightOk : (Tree.cut p q).check = true :=
      (by simp [Tree.check, fullMode, okp, test.1.1])
    exact (Tree.sameShape_terminates_iff _ _ leftOk rightOk cutShape).mp reduced
  case mpr =>
    intro member
    have okBack : (p.retype rfl (same.apply a).symm).check = true := by
      rw [Tree.retype_check]
      exact member.1
    refine .intro okBack ?_
    intro d c q test
    let qForward := q.retype (congrArg (fun z => z :: d) (same.apply a)) rfl
    have testForward : Tests (Image x n) qForward :=
      (PushSame.imageTestsOfShape x m n q qForward
        (Tree.retype_check _ rfl q).symm
        (Tree.shape_retype _ rfl q).symm).mp test
    have reduced := member.2 qForward testForward
    have pShape : (p.retype rfl (same.apply a).symm).shape = p.shape :=
      Tree.shape_retype rfl (same.apply a).symm p
    have qShape : q.shape = qForward.shape :=
      (Tree.shape_retype _ rfl q).symm
    have cutShape : (Tree.cut (p.retype rfl (same.apply a).symm) q).shape =
        (Tree.cut p qForward).shape := by
      simp only [Tree.shape, pShape, qShape]
    have leftOk : (Tree.cut (p.retype rfl (same.apply a).symm) q).check = true :=
      (by simp [Tree.check, fullMode, okBack, test.1.1])
    have rightOk : (Tree.cut p qForward).check = true :=
      (by simp [Tree.check, fullMode, member.1, testForward.1.1])
    exact (Tree.sameShape_terminates_iff _ _ leftOk rightOk cutShape).mpr reduced

theorem WorldMap.applyLiftArguments {P Q G H} {h : History S N P G}
    {k : History S N Q H} (m : WorldMap h k) (K : List (Ty S.arity))
    (a : Formula S N P (K ++ G)) :
    (m.liftArguments K).apply a =
      ((a.substitute (underArguments K m.terms)).replace
        (Replacement.mapTerms m.predicates (captureArguments K H))) := by
  unfold WorldMap.apply
  rw [WorldMap.liftArgumentsTerms, WorldMap.liftArgumentsPredicates]

theorem argumentMapApply {P G K} {h : History S N P G}
    (args : Substitution S K G) (a : Formula S N P (K ++ G)) :
    (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
      (S := S) (N := N) h K args).apply a = a.openArguments args := by
  unfold WorldMap.apply Formula.openArguments
  rw [Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapPredicates,
    Formula.replaceIdentity]

theorem dropPredicateLiftApply {Q H J K} {k : History S N Q H}
    (a : Formula S N Q (J ++ H)) :
    ((WorldMap.dropPredicate k K).liftArguments J).apply a =
      a.rename (fun i => .there i) := by
  rw [WorldMap.applyLiftArguments]
  simp only [WorldMap.terms, underIdentity,
    Logic.HigherOrder.Quantified.identitySubstitution, Formula.substituteIdentity]
  have labels :
      (fun (L : List (Ty S.arity)) =>
        Replacement.mapTerms (WorldMap.dropPredicate k K).predicates
          (captureArguments J H) (K := L)) =
      (fun L => Replacement.rename (fun i => .there i)
        (Replacement.identity Q (J ++ H)) (K := L)) := by
    funext L i
    have args : @Eq (Substitution S L (L ++ (J ++ H)))
        (composeSubstitution (formalArguments L H)
          (underArguments L (captureArguments J H)))
        (formalArguments L (J ++ H)) := by
      funext A v
      exact underFormal (captureArguments J H) v
    change (Formula.pred (.there i) (formalArguments L H)).substitute
        (underArguments L (captureArguments J H)) =
      (Formula.pred i (formalArguments L (J ++ H))).rename (fun i => .there i)
    rw [Formula.substitute, Formula.rename, args]
  rw [labels, <- Formula.replaceRename, Formula.replaceIdentity]

/-- A predicate parameter is a saturated candidate family at the formal
    argument history. Its `at` field is defined for every legal world map,
    and only maps with the same extracted substitution must agree. This is
    the transport law for an arbitrary admissible predicate family. -/
structure Parameter {Q H} (k : History S N Q H) (K : List (Ty S.arity)) where
  label : Formula S N Q (K ++ H)
  candidateAt : {R : List (List (Ty S.arity))} -> {J : List (Ty S.arity)} ->
    (l : History S N R J) ->
    (m : WorldMap (History.arguments K k) l) -> Saturated l (m.apply label)
  same : {R : List (List (Ty S.arity))} -> {J : List (Ty S.arity)} ->
    {l : History S N R J} -> {m n : WorldMap (History.arguments K k) l} ->
    (equal : m.SameSubstitution n) ->
      Saturated.retype (equal.apply label) ((candidateAt l m)) = candidateAt l n

def Parameter.candidate {Q H} {k : History S N Q H} {K}
    (p : Parameter k K) : Saturated (History.arguments K k) p.label :=
  Saturated.retype (identityFormula (History.arguments K k) p.label)
    (p.candidateAt (History.arguments K k) (.identity (History.arguments K k)))

def Parameter.transport {P Q G H} {h : History S N P G} {k : History S N Q H}
    {K} (m : WorldMap h k) (p : Parameter h K) : Parameter k K where
  label := (m.liftArguments K).apply p.label
  candidateAt l n :=
    Saturated.retype ((WorldMap.applyComposition (m.liftArguments K) n p.label).symm)
      (p.candidateAt l ((m.liftArguments K).compose n))
  same {R J l n1 n2} equal := by
    let lifted := m.liftArguments K
    let left := lifted.compose n1
    let right := lifted.compose n2
    have composed : left.SameSubstitution right :=
      (WorldMap.SameSubstitution.refl lifted).compose equal
    have e1 : n1.apply (lifted.apply p.label) = left.apply p.label :=
      WorldMap.applyComposition lifted n1 p.label
    have e2 : n2.apply (lifted.apply p.label) = right.apply p.label :=
      WorldMap.applyComposition lifted n2 p.label
    have source := p.same (l := l) (m := left) (n := right) composed
    have toRight : left.apply p.label = right.apply p.label := composed.apply p.label
    have castEq : e1.symm.trans (equal.apply (lifted.apply p.label)) =
        toRight.trans e2.symm := Subsingleton.elim _ _
    calc
      Saturated.retype (equal.apply (lifted.apply p.label))
          (Saturated.retype e1.symm (p.candidateAt l left)) =
          Saturated.retype
            (e1.symm.trans (equal.apply (lifted.apply p.label))) (p.candidateAt l left) :=
        Saturated.retype_trans e1.symm _ _
      _ = Saturated.retype (toRight.trans e2.symm)
          (p.candidateAt l left) := by rw [castEq]
      _ = Saturated.retype e2.symm
          (Saturated.retype (composed.apply p.label) (p.candidateAt l left)) :=
        (Saturated.retype_trans (composed.apply p.label) e2.symm _).symm
      _ = Saturated.retype e2.symm (p.candidateAt l right) := by rw [source]

theorem Parameter.retype_same {Q H R J} {k : History S N Q H} {K}
    (p : Parameter k K) {l : History S N R J}
    (m n : WorldMap (History.arguments K k) l) (same : m.SameSubstitution n)
    {z : Formula S N R J} (one : m.apply p.label = z)
    (two : n.apply p.label = z) :
    Saturated.retype one (p.candidateAt l m) =
      Saturated.retype two (p.candidateAt l n) := by
  calc
    Saturated.retype one (p.candidateAt l m) =
        Saturated.retype ((same.apply p.label).trans two) (p.candidateAt l m) :=
      Saturated.retype_proofIrrel one _ _
    _ = Saturated.retype two
          (Saturated.retype (same.apply p.label) (p.candidateAt l m)) :=
      (Saturated.retype_trans (same.apply p.label) two _).symm
    _ = Saturated.retype two (p.candidateAt l n) := by rw [p.same same]

/-- A target-history assignment contains a term substitution, target predicate
    labels, and arbitrary candidate values. Candidate values live at the
    histories that contain the predicate's formal arguments. -/
structure Assignment {Q H} (k : History S N Q H)
    (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) where
  terms : Substitution S G H
  values : forall {K} (_i : Slot P K), Parameter k K

namespace Assignment
variable {P G Q H}
variable {k : History S N Q H}

theorem replacementExt {P Q G} {r s : Replacement S N P Q G}
    (equal : forall (K : List (Ty S.arity)) (i : Slot P K),
      @Eq (Formula S N Q (K ++ G)) (@r K i) (@s K i)) :
    @Eq (Replacement S N P Q G) r s := by
  funext K i
  exact equal K i

theorem ext {e f : Assignment k P G}
    (terms : forall {A : Ty S.arity} (v : Var G A), e.terms v = f.terms v)
    (values : forall {K} (i : Slot P K), e.values i = f.values i) : e = f := by
  cases e
  cases f
  congr
  . funext A v
    exact terms v
  . funext K i
    exact values i

def predicates (e : Assignment k P G) : Replacement S N P Q H :=
  fun i => (e.values i).label

def apply (e : Assignment k P G) (a : Formula S N P G) : Formula S N Q H :=
  (a.substitute e.terms).replace e.predicates

theorem applyFact (e : Assignment k P G) (f : Equational.Fact S N G) :
    e.apply (Formula.fact f) = Formula.fact (P := Q) (f.substitute e.terms) := by
  unfold apply
  rw [Formula.factSubstitute, Formula.factReplace]

def restrictTerms {D} (sigma : Substitution S G D) (e : Assignment k P D) :
    Assignment k P G where
  terms := composeSubstitution sigma e.terms
  values := e.values

def restrictPredicates {R} (rho : Renaming P R) (e : Assignment k R G) :
    Assignment k P G where
  terms := e.terms
  values := fun i => e.values (rho i)

def term {s} (t : Term S H s) (e : Assignment k P G) :
    Assignment k P (s :: G) where
  terms := Scoped.History.assign t e.terms
  values := e.values

def predicate {K} (p : Parameter k K) (e : Assignment k P G) :
    Assignment k (K :: P) G where
  terms := e.terms
  values := fun i => match i with
    | .here => p
    | .there j => e.values j

def transport {R J} {l : History S N R J} (m : WorldMap k l)
    (e : Assignment k P G) : Assignment l P G where
  terms := composeSubstitution e.terms m.terms
  values := fun i => (e.values i).transport m

def fresh (s : Ty S.arity) (allowed : List.Mem s N) (e : Assignment k P G) :
    Assignment (.fresh s allowed k) P (s :: G) where
  terms := liftSubstitution s e.terms
  values := fun i => (e.values i).transport (WorldMap.dropFresh k s allowed)

def arguments (K : List (Ty S.arity)) (e : Assignment k P G) :
    Assignment (History.arguments K k) P (K ++ G) where
  terms := underArguments K e.terms
  values := fun i => (e.values i).transport (dropArgumentsMap k K)

def formalParameter (K : List (Ty S.arity)) :
    Parameter (History.predicate K k) K where
  label := .pred .here (formalArguments K H)
  candidateAt _ m := cutFreeCandidate _ (m.apply (.pred .here (formalArguments K H)))
  same equal := Saturated.retype_cutFree (equal.apply _)

def formal (K : List (Ty S.arity)) (e : Assignment k P G) :
    Assignment (History.predicate K k) (K :: P) G where
  terms := e.terms
  values := fun i => match i with
    | .here => formalParameter (k := k) K
    | .there j => (e.values j).transport (WorldMap.dropPredicate k K)

theorem formalPredicates (K : List (Ty S.arity)) (e : Assignment k P G) :
    @Eq (Replacement S N (K :: P) (K :: Q) H)
      (e.formal K).predicates (Replacement.lift K e.predicates) := by
  funext J i
  cases i with
  | here => rfl
  | there j =>
    change ((WorldMap.dropPredicate k K).liftArguments J).apply
        (e.values j).label =
      ((e.values j).label).rename (fun i => .there i)
    exact dropPredicateLiftApply (k := k) (K := K) (J := J) (e.values j).label

theorem predicatesTransport {R J} {l : History S N R J}
    (m : WorldMap k l) (e : Assignment k P G) {K} (i : Slot P K) :
    (e.transport m).predicates i =
      Replacement.compose e.predicates m.terms m.predicates i := by
  change (m.liftArguments K).apply (e.values i).label =
    ((e.values i).label.substitute (underArguments K m.terms)).replace
      (Replacement.mapTerms m.predicates (captureArguments K J))
  exact WorldMap.applyLiftArguments m K (e.values i).label

theorem predicatesFresh {s} (allowed : List.Mem s N) (e : Assignment k P G)
    {K} (i : Slot P K) :
    (e.fresh s allowed).predicates i =
      Replacement.mapTerms e.predicates (weakeningSubstitution s) i := by
  change (WorldMap.liftArguments K (WorldMap.dropFresh k s allowed)).apply
      (e.values i).label =
    ((e.values i).label.substitute (underArguments K (weakeningSubstitution s)))
  rw [WorldMap.applyLiftArguments]
  change ((e.values i).label.substitute
      (underArguments K (weakeningSubstitution s))).replace
        (Replacement.mapTerms (Replacement.identity Q (s :: H))
          (captureArguments K (s :: H))) = _
  rw [Replacement.identityMapTerms, Formula.replaceIdentity]

theorem predicatesArguments (K : List (Ty S.arity)) (e : Assignment k P G)
    {J} (i : Slot P J) :
    (e.arguments K).predicates i =
      Replacement.mapTerms e.predicates (captureArguments K H) i := by
  change (WorldMap.liftArguments J (dropArgumentsMap k K)).apply
      (e.values i).label =
    ((e.values i).label.substitute
      (underArguments J (captureArguments K H)))
  rw [WorldMap.applyLiftArguments]
  rw [dropArgumentsTerms, dropArgumentsPredicates]
  change ((e.values i).label.substitute
      (underArguments J (captureArguments K H))).replace
        (Replacement.mapTerms (Replacement.identity Q (K ++ H))
          (captureArguments J (K ++ H))) = _
  rw [Replacement.identityMapTerms, Formula.replaceIdentity]

theorem predicatesPredicate {K} (p : Parameter k K) (e : Assignment k P G) :
    @Eq (Replacement S N (K :: P) Q H) (e.predicate p).predicates
      (Replacement.cons p.label e.predicates) := by
  funext J i
  cases i <;> rfl

theorem termsPredicate {K} (p : Parameter k K) (e : Assignment k P G) :
    @Eq (Substitution S G H) (e.predicate p).terms e.terms := by
  funext A v
  rfl

theorem predicatesDropOrdinary (s : Ty S.arity) (e : Assignment k P G)
    {K} (i : Slot P K) :
    (e.transport (WorldMap.dropOrdinary k s)).predicates i =
      Replacement.mapTerms e.predicates (weakeningSubstitution s) i := by
  change (WorldMap.liftArguments K (WorldMap.dropOrdinary k s)).apply
      (e.values i).label =
    ((e.values i).label.substitute (underArguments K (weakeningSubstitution s)))
  rw [WorldMap.applyLiftArguments]
  change ((e.values i).label.substitute
      (underArguments K (weakeningSubstitution s))).replace
        (Replacement.mapTerms (Replacement.identity Q (s :: H))
          (captureArguments K (s :: H))) = _
  rw [Replacement.identityMapTerms, Formula.replaceIdentity]

theorem restrictTermsTerm {D} {s} (sigma : Substitution S G D)
    (e : Assignment k P D) (t : Term S H s) :
    restrictTerms (liftSubstitution s sigma) (term t e) =
      term t (restrictTerms sigma e) := by
  apply ext
  . intro A v
    cases v with
    | here => rfl
    | there v =>
      change subst (Scoped.History.assign t e.terms) (weaken s (sigma v)) = subst e.terms (sigma v)
      rw [weaken, substRename]
      rfl
  . intro K i
    rfl

theorem restrictTermsPredicate {R K} (sigma : Substitution S G R)
    (e : Assignment k P R) (p : Parameter k K) :
    restrictTerms sigma (predicate p e) =
      predicate p (restrictTerms sigma e) := by
  apply ext
  . intro A v
    rfl
  . intro K i
    cases i with
    | here => rfl
    | there i => rfl

theorem applyRestrictTerms {D} (sigma : Substitution S G D)
    (e : Assignment k P D) (a : Formula S N P G) :
    apply e (a.substitute sigma) = apply (restrictTerms sigma e) a := by
  unfold apply restrictTerms
  rw [Formula.substituteComposition]
  rfl

theorem restrictPredicatesTerm {s} {R} (rho : Renaming P R)
    (e : Assignment k R G) (t : Term S H s) :
    restrictPredicates rho (term t e) = term t (restrictPredicates rho e) := by
  apply ext
  . intro A v
    rfl
  . intro K i
    rfl

theorem restrictPredicatesPredicate {K R} (rho : Renaming P R)
    (e : Assignment k R G) (p : Parameter k K) :
    restrictPredicates (liftRenaming K rho) (predicate p e) =
      predicate p (restrictPredicates rho e) := by
  apply ext
  . intro A v
    rfl
  . intro K i
    cases i with
    | here => rfl
    | there i => rfl

theorem applyRestrictPredicates {R} (rho : Renaming P R)
    (e : Assignment k R G) (a : Formula S N P G) :
    apply e (a.rename rho) = apply (restrictPredicates rho e) a := by
  unfold apply restrictPredicates
  rw [Formula.renameSubstitute, Formula.renameReplace]
  rfl

theorem restrictTermsFresh {D} {s} (allowed : List.Mem s N)
    (sigma : Substitution S G D) (e : Assignment k P D) :
    restrictTerms (liftSubstitution s sigma) (fresh s allowed e) =
      fresh s allowed (restrictTerms sigma e) := by
  apply ext
  . intro A v
    exact congrFun (congrFun (Scoped.liftComposition sigma e.terms s) A) v
  . intro K i
    rfl

theorem restrictPredicatesFresh {s R} (allowed : List.Mem s N)
    (rho : Renaming P R) (e : Assignment k R G) :
    restrictPredicates rho (fresh s allowed e) =
      fresh s allowed (restrictPredicates rho e) := by
  apply ext
  . intro A v
    rfl
  . intro K i
    rfl

def termBody {s} (e : Assignment k P G) (a : Formula S N P (s :: G)) :
    Formula S N Q (s :: H) :=
  (a.substitute (liftSubstitution s e.terms)).replace
    (Replacement.mapTerms e.predicates (weakeningSubstitution s))

def predicateBody {K} (e : Assignment k P G) (a : Formula S N (K :: P) G) :
    Formula S N (K :: Q) H :=
  (a.substitute e.terms).replace (Replacement.lift K e.predicates)

theorem formalApply (K : List (Ty S.arity)) (e : Assignment k P G)
    (a : Formula S N (K :: P) G) :
    (e.formal K).apply a = e.predicateBody a := by
  unfold apply predicateBody formal
  change (a.substitute e.terms).replace (e.formal K).predicates =
    (a.substitute e.terms).replace (Replacement.lift K e.predicates)
  rw [formalPredicates]

theorem applyTerm {s} (e : Assignment k P G) (a : Formula S N P (s :: G))
    (t : Term S H s) :
    (e.term t).apply a = (e.termBody a).instantiateTerm t := by
  change (a.substitute (Scoped.History.assign t e.terms)).replace e.predicates =
    ((a.substitute (liftSubstitution s e.terms)).replace
      (Replacement.mapTerms e.predicates (weakeningSubstitution s))).substitute
        (Substitution.single t)
  rw [Formula.replaceSubstitute, Formula.substituteComposition,
    Replacement.mapTermsComposition, weakenSingle, Replacement.mapTermsIdentity]
  congr 2
  funext A v
  cases v with
  | here => rfl
  | there v => exact (instantiateWeaken (e.terms v) t).symm

theorem applyPredicate {K} (e : Assignment k P G)
    (a : Formula S N (K :: P) G) (p : Parameter k K) :
    (e.predicate p).apply a =
      (e.predicateBody a).instantiatePredicate p.label := by
  unfold apply predicateBody
  unfold Formula.instantiatePredicate
  rw [termsPredicate, predicatesPredicate]
  rw [Formula.replaceComposition, Replacement.bindLiftSingle]

theorem applyAllTerm {s} (e : Assignment k P G)
    (a : Formula S N P (s :: G)) :
    e.apply (.all s a) = .all s (e.termBody a) := rfl

theorem applyExistsTerm {s} (e : Assignment k P G)
    (a : Formula S N P (s :: G)) :
    e.apply (.ex s a) = .ex s (e.termBody a) := rfl

theorem applyNabla {s} (allowed : List.Mem s N) (e : Assignment k P G)
    (a : Formula S N P (s :: G)) :
    e.apply (.nabla s allowed a) =
      .nabla s allowed ((e.fresh s allowed).apply a) := by
  unfold apply
  change _ =
    Formula.nabla s allowed
      ((a.substitute (e.fresh s allowed).terms).replace (e.fresh s allowed).predicates)
  have fresh :
      (fun (K : List (Ty S.arity)) => (e.fresh s allowed).predicates (K := K)) =
        (fun K => Replacement.mapTerms e.predicates (weakeningSubstitution s) (K := K)) :=
    replacementExt (fun K i => predicatesFresh allowed e i)
  rw [fresh]
  rfl

theorem applyAllPredicate {K} (e : Assignment k P G)
    (a : Formula S N (K :: P) G) :
    e.apply (.allPred K a) = .allPred K (e.predicateBody a) := rfl

theorem applyExistsPredicate {K} (e : Assignment k P G)
    (a : Formula S N (K :: P) G) :
    e.apply (.exPred K a) = .exPred K (e.predicateBody a) := rfl

def eigenTerm (s : Ty S.arity) (e : Assignment k P G) :
    Assignment (.ordinary s k) P (s :: G) :=
  Assignment.term (.var .here) (e.transport (WorldMap.dropOrdinary k s))

theorem applyEigenTerm {s} (e : Assignment k P G)
    (a : Formula S N P (s :: G)) :
    (e.eigenTerm s).apply a = e.termBody a := by
  let transported := e.transport (WorldMap.dropOrdinary k s)
  change (Assignment.term (.var .here) transported).apply a =
    (a.substitute (liftSubstitution s e.terms)).replace
      (Replacement.mapTerms e.predicates (weakeningSubstitution s))
  unfold Assignment.term Assignment.apply
  change (a.substitute (Scoped.History.assign (.var .here)
      (composeSubstitution e.terms (weakeningSubstitution s)))).replace
      transported.predicates =
    (a.substitute (liftSubstitution s e.terms)).replace
      (Replacement.mapTerms e.predicates (weakeningSubstitution s))
  have terms : @Eq (Substitution S (s :: G) (s :: H))
      (Scoped.History.assign (.var .here)
        (composeSubstitution e.terms (weakeningSubstitution s)))
      (liftSubstitution s e.terms) := by
    funext A v
    cases v with
    | here => rfl
    | there v => exact Logic.HigherOrder.Quantified.substituteByWeakening s (e.terms v)
  rw [terms]
  have dropped :
      (fun (K : List (Ty S.arity)) => transported.predicates (K := K)) =
        (fun K => Replacement.mapTerms e.predicates (weakeningSubstitution s) (K := K)) :=
    replacementExt (fun K i => predicatesDropOrdinary s e i)
  rw [dropped]

end Assignment

def fixedInterpretation {P G Q H} {k : History S N Q H} (e : Assignment k P G) :
    (f : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) ->
      Saturated k (e.apply (.fixed f))
  | .one => one
  | .top => top
  | .zero => zero
  | .equal t u => factCandidate (h := k) (f := .equal (subst e.terms t) (subst e.terms u))
  | .fresh _ allowed name value => factCandidate (h := k)
      (f := .fresh allowed (subst e.terms name) (subst e.terms value))
  | f => cutFreeCandidate k (e.apply (.fixed f))

/-- The interpretation is structural in the formula and always returns a
    candidate at the exact conclusion produced by the current assignment.
    Additive `zero` is the intersection of all candidates. Equality and
    freshness use the checked semantic pure-fact candidate. Other fixed
    leaves remain deliberately opaque cut-free seeds. -/
def interpretation {P G Q H} {k : History S N Q H} :
    (a : Formula S N P G) -> (e : Assignment k P G) -> Saturated k (e.apply a)
  | .fixed f, e => fixedInterpretation e f
  | .pred i args, e =>
    let m := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
      (S := S) (N := N) k _ (composeSubstitution args e.terms)
    Saturated.retype (argumentMapApply (h := k)
      (args := composeSubstitution args e.terms) (a := (e.values i).label))
      ((e.values i).candidateAt k m)
  | .tensor a b, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.tensor
        (interpretation a e) (interpretation b e)
  | .lolli a b, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.implication
        (interpretation a e) (interpretation b e)
  | .conj a b, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.conjunction
        (interpretation a e) (interpretation b e)
  | .plus a b, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.disjunction
        (interpretation a e) (interpretation b e)
  | .bang a, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.exponential
        (interpretation a e)
  | .all s a, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.universal
        (Saturated.retype (e.applyEigenTerm a) (interpretation a (e.eigenTerm s)))
  | .ex _ a, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.existential fun t =>
      Saturated.retype (e.applyTerm a t) (interpretation a (e.term t))
  | .nabla s allowed a, e =>
      Saturated.retype (e.applyNabla (s := s) allowed a).symm
        (_root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.block
          (interpretation a (e.fresh s allowed)))
  | .allPred K a, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.universalPredicate
      (Saturated.retype (e.formalApply K a) (interpretation a (e.formal K)))
  | .exPred _ a, e =>
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.existentialPredicate
        (fun p => p.label)
      (fun p => Saturated.retype (e.applyPredicate a p) (interpretation a (e.predicate p)))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation
