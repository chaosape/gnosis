import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InterpretationRename

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation

open Logic.HigherOrder.Quantified (composeSubstitution liftSubstitution
  weakeningSubstitution)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified (Action)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)

variable {S : Signature} {N : List (Ty S.arity)}

theorem Saturated.retype_apply_symm {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b) (x : Saturated h b) :
    Saturated.retype eq (Saturated.retype eq.symm x) = x := by
  cases eq
  rfl

theorem Saturated.retype_symm_apply {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b) (x : Saturated h a) :
    Saturated.retype eq.symm (Saturated.retype eq x) = x := by
  cases eq
  rfl

/- A parameter comparison records the transported labels and every candidate
   in the two families. It avoids asking for equality of proof-carrying
   dependent functions. -/
structure Parameter.Same {Q H} {k : History S N Q H} {K}
    (p q : Parameter k K) : Prop where
  labels : p.label = q.label
  candidates : forall {R : List (List (Ty S.arity))} {J : List (Ty S.arity)}
    (l : History S N R J) (m : WorldMap (History.arguments K k) l),
      Saturated.retype (congrArg (fun a => m.apply a) labels)
        (p.candidateAt l m) = q.candidateAt l m

theorem Parameter.Same.refl {Q H} {k : History S N Q H} {K}
    (p : Parameter k K) : p.Same p where
  labels := rfl
  candidates _ _ := rfl

theorem Parameter.Same.symm {Q H} {k : History S N Q H} {K}
    {p q : Parameter k K} (same : p.Same q) : q.Same p where
  labels := same.labels.symm
  candidates l m := by
    let forward := congrArg (fun a => m.apply a) same.labels
    let backward := congrArg (fun a => m.apply a) same.labels.symm
    calc
      Saturated.retype backward (q.candidateAt l m) =
          Saturated.retype backward
            (Saturated.retype forward (p.candidateAt l m)) := by
        rw [same.candidates l m]
      _ = Saturated.retype (forward.trans backward)
            (p.candidateAt l m) :=
        Saturated.retype_trans forward backward _
      _ = Saturated.retype
            (rfl : m.apply p.label = m.apply p.label)
            (p.candidateAt l m) :=
        Saturated.retype_proofIrrel _ _ _

theorem Parameter.Same.trans {Q H} {k : History S N Q H} {K}
    {p q r : Parameter k K} (first : p.Same q) (second : q.Same r) : p.Same r where
  labels := first.labels.trans second.labels
  candidates l m := by
    let forward := congrArg (fun a => m.apply a) first.labels
    let next := congrArg (fun a => m.apply a) second.labels
    calc
      Saturated.retype (forward.trans next) (p.candidateAt l m) =
          Saturated.retype next
            (Saturated.retype forward (p.candidateAt l m)) :=
        (Saturated.retype_trans forward next _).symm
      _ = Saturated.retype next (q.candidateAt l m) := by
        rw [first.candidates l m]
      _ = r.candidateAt l m := second.candidates l m

theorem Parameter.Same.candidateAcross {Q H} {k : History S N Q H} {K}
    {p q : Parameter k K} (same : p.Same q)
    {R J} {l : History S N R J}
    {m n : WorldMap (History.arguments K k) l}
    (maps : m.SameSubstitution n)
    {z : Formula S N R J} (one : m.apply p.label = z)
    (two : n.apply q.label = z) :
    Saturated.retype one (p.candidateAt l m) =
      Saturated.retype two (q.candidateAt l n) := by
  let labelAtM : m.apply p.label = m.apply q.label :=
    congrArg (fun a => m.apply a) same.labels
  let mapQ : m.apply q.label = n.apply q.label := maps.apply q.label
  let combined : m.apply p.label = z := labelAtM.trans (mapQ.trans two)
  have first := same.candidates l m
  have second := q.same (l := l) maps
  calc
    Saturated.retype one (p.candidateAt l m) =
        Saturated.retype combined (p.candidateAt l m) :=
      Saturated.retype_proofIrrel one _ _
    _ = Saturated.retype (mapQ.trans two)
          (Saturated.retype labelAtM (p.candidateAt l m)) :=
      (Saturated.retype_trans labelAtM (mapQ.trans two) _).symm
    _ = Saturated.retype (mapQ.trans two) (q.candidateAt l m) := by rw [first]
    _ = Saturated.retype two (Saturated.retype mapQ (q.candidateAt l m)) :=
      (Saturated.retype_trans mapQ two _).symm
    _ = Saturated.retype two (q.candidateAt l n) := by rw [second]

theorem WorldMap.SameSubstitution.liftArguments {P Q G H}
    {h : History S N P G} {k : History S N Q H}
    {m n : WorldMap h k} (same : m.SameSubstitution n)
    (K : List (Ty S.arity)) :
    (m.liftArguments K).SameSubstitution (n.liftArguments K) := by
  induction K with
  | nil => exact same
  | cons s K ih => exact ih.liftOrdinary s

theorem Parameter.transport_same {P Q G H} {h : History S N P G}
    {k : History S N Q H} {K} (p : Parameter h K)
    {m n : WorldMap h k} (same : m.SameSubstitution n) :
    (p.transport m).Same (p.transport n) where
  labels := (WorldMap.SameSubstitution.liftArguments same K).apply p.label
  candidates l q := by
    let liftedM := m.liftArguments K
    let liftedN := n.liftArguments K
    let liftedSame : liftedM.SameSubstitution liftedN :=
      WorldMap.SameSubstitution.liftArguments same K
    let mq := liftedM.compose q
    let nq := liftedN.compose q
    let composedSame : mq.SameSubstitution nq :=
      liftedSame.compose (WorldMap.SameSubstitution.refl q)
    let e1 : q.apply (liftedM.apply p.label) = mq.apply p.label :=
      WorldMap.applyComposition liftedM q p.label
    let e2 : q.apply (liftedN.apply p.label) = nq.apply p.label :=
      WorldMap.applyComposition liftedN q p.label
    let labelEq : q.apply (liftedM.apply p.label) =
        q.apply (liftedN.apply p.label) :=
      congrArg (fun a => q.apply a) (liftedSame.apply p.label)
    calc
      Saturated.retype labelEq
          (Saturated.retype e1.symm (p.candidateAt l mq)) =
          Saturated.retype (e1.symm.trans labelEq) (p.candidateAt l mq) :=
        Saturated.retype_trans e1.symm labelEq _
      _ = Saturated.retype e2.symm (p.candidateAt l nq) :=
        p.retype_same mq nq composedSame (e1.symm.trans labelEq) e2.symm

theorem Parameter.Same.transport {Q H R J} {k : History S N Q H} {l : History S N R J}
    {K} {p q : Parameter k K} (same : p.Same q)
    {m n : WorldMap k l} (maps : m.SameSubstitution n) :
    (p.transport m).Same (q.transport n) where
  labels := ((WorldMap.SameSubstitution.liftArguments maps K).apply p.label).trans
    (congrArg (fun a => (n.liftArguments K).apply a) same.labels)
  candidates target qmap := by
    let mq := m.liftArguments K
    let nq := n.liftArguments K
    let liftedSame : mq.SameSubstitution nq :=
      WorldMap.SameSubstitution.liftArguments maps K
    let mqMap := mq.compose qmap
    let nqMap := nq.compose qmap
    let liftedMaps : mqMap.SameSubstitution nqMap :=
      (liftedSame.compose
        (WorldMap.SameSubstitution.refl qmap))
    let e1 : qmap.apply (mq.apply p.label) = mqMap.apply p.label :=
      WorldMap.applyComposition mq qmap p.label
    let e2 : qmap.apply (nq.apply q.label) = nqMap.apply q.label :=
      WorldMap.applyComposition nq qmap q.label
    let targetEq : qmap.apply (mq.apply p.label) =
        qmap.apply (nq.apply q.label) :=
      (congrArg (fun a => qmap.apply a)
        (WorldMap.SameSubstitution.apply liftedSame p.label)).trans
        (congrArg (fun a => qmap.apply (nq.apply a)) same.labels)
    have sameAt := same.candidateAcross liftedMaps
      (e1.symm.trans targetEq) e2.symm
    calc
      Saturated.retype targetEq
          (Saturated.retype e1.symm (p.candidateAt target mqMap)) =
          Saturated.retype (e1.symm.trans targetEq) (p.candidateAt target mqMap) :=
        Saturated.retype_trans e1.symm targetEq _
      _ = Saturated.retype e2.symm (q.candidateAt target nqMap) := sameAt

structure Assignment.Same {Q H} {k : History S N Q H} {P G}
    (e f : Assignment k P G) : Prop where
  terms : @Eq (forall {A : Ty S.arity}, Var G A -> Term S H A) e.terms f.terms
  values : forall {K} (i : Slot P K), Parameter.Same (e.values i) (f.values i)

theorem Assignment.Same.apply {Q H} {k : History S N Q H} {P G}
    {e f : Assignment k P G} (same : e.Same f) (a : Formula S N P G) :
    e.apply a = f.apply a := by
  unfold Assignment.apply
  rw [same.terms]
  congr 1
  apply Assignment.replacementExt
  intro K i
  exact (same.values i).labels

theorem Assignment.Same.refl {Q H} {k : History S N Q H} {P G}
    (e : Assignment k P G) : e.Same e where
  terms := rfl
  values _ := Parameter.Same.refl _

theorem Assignment.sameTransport {P Q G H R J}
    {k : History S N Q H} {l : History S N R J} {m n : WorldMap k l}
    {e f : Assignment k P G} (same : e.Same f)
    (maps : m.SameSubstitution n) :
    (e.transport m).Same (f.transport n) where
  terms := by
    change @Eq (Substitution S G J)
      (composeSubstitution e.terms m.terms)
      (composeSubstitution f.terms n.terms)
    rw [same.terms, maps.1]
  values i := (same.values i).transport maps

theorem Assignment.Same.term {Q H} {k : History S N Q H} {P G s}
    {e f : Assignment k P G} (same : e.Same f)
    (t : Term S H s) :
    (e.term t).Same (f.term t) where
  terms := by
    change @Eq (Substitution S (s :: G) H)
      (Logic.HigherOrder.Nominal.Scoped.History.assign t e.terms)
      (Logic.HigherOrder.Nominal.Scoped.History.assign t f.terms)
    rw [same.terms]
  values i := same.values i

theorem Assignment.Same.eigenTerm {Q H} {k : History S N Q H} {P G s}
    {e f : Assignment k P G} (same : e.Same f) :
    Assignment.Same (e.eigenTerm s) (f.eigenTerm s) := by
  unfold Assignment.eigenTerm
  exact Assignment.Same.term
    (Assignment.sameTransport same
      (WorldMap.SameSubstitution.refl (WorldMap.dropOrdinary k s)))
    (.var .here)

theorem Assignment.Same.fresh {Q H} {k : History S N Q H} {P G s}
    {e f : Assignment k P G} (same : e.Same f)
    (allowed : List.Mem s N) :
    (e.fresh s allowed).Same (f.fresh s allowed) where
  terms := by
    change @Eq (Substitution S (s :: G) (s :: H))
      (liftSubstitution s e.terms) (liftSubstitution s f.terms)
    rw [same.terms]
  values i := (same.values i).transport
    (WorldMap.SameSubstitution.refl (WorldMap.dropFresh k s allowed))

theorem Assignment.Same.predicate {Q H} {k : History S N Q H} {P G}
    {e f : Assignment k P G} (same : e.Same f)
    {K} (p : Parameter k K) :
    (e.predicate p).Same (f.predicate p) where
  terms := same.terms
  values i := by
    cases i with
    | here => exact Parameter.Same.refl p
    | there j => exact same.values j

theorem Assignment.Same.formal {Q H} {k : History S N Q H} {P G}
    {e f : Assignment k P G} (same : e.Same f) (K : List (Ty S.arity)) :
    (e.formal K).Same (f.formal K) where
  terms := same.terms
  values i := by
    cases i with
    | here => exact Parameter.Same.refl _
    | there j =>
      change Parameter.Same
        ((e.values j).transport (WorldMap.dropPredicate k K))
        ((f.values j).transport (WorldMap.dropPredicate k K))
      exact (same.values j).transport
        (WorldMap.SameSubstitution.refl (WorldMap.dropPredicate k K))

theorem Assignment.Same.arguments {Q H} {k : History S N Q H} {P G}
    {e f : Assignment k P G} (same : e.Same f) (K : List (Ty S.arity)) :
    (e.arguments K).Same (f.arguments K) where
  terms := by
    change @Eq (Substitution S (K ++ G) (K ++ H))
      (underArguments K e.terms) (underArguments K f.terms)
    rw [same.terms]
  values i := (same.values i).transport
    (WorldMap.SameSubstitution.refl
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K))

theorem Assignment.applyTransport {P Q G H R J} {k : History S N Q H} {l : History S N R J}
    (m : WorldMap k l) (e : Assignment k P G) (a : Formula S N P G) :
    m.apply (e.apply a) = (e.transport m).apply a := by
  unfold WorldMap.apply Assignment.apply
  rw [Formula.actionComposition]
  change Formula.replace
      (Replacement.compose e.predicates m.terms m.predicates)
      (a.substitute (composeSubstitution e.terms m.terms)) =
    Formula.replace (e.transport m).predicates
      (a.substitute (composeSubstitution e.terms m.terms))
  let combine : Replacement S N P R J -> Formula S N R J :=
    fun replacement => (a.substitute (composeSubstitution e.terms m.terms)).replace
      replacement
  have predicates : @Eq (Replacement S N P R J)
      (Replacement.compose e.predicates m.terms m.predicates)
      (e.transport m).predicates := by
    apply Assignment.replacementExt
    intro K i
    exact (Assignment.predicatesTransport m e i).symm
  exact congrArg combine predicates

theorem WorldMap.sameSubstitution_of_action
    {P Q G H} {h : History S N P G} {k : History S N Q H}
    {m n : WorldMap h k}
    (equal : Action.ofMap m = Action.ofMap n) : m.SameSubstitution n :=
  .intro (congrArg Action.terms equal) (congrArg Action.predicates equal)

theorem WorldMap.applyIdentityFormula {P G} {h : History S N P G}
    (a : Formula S N P G) : (WorldMap.identity h).apply a = a := by
  unfold WorldMap.apply
  change (a.substitute
      (Logic.HigherOrder.Quantified.identitySubstitution G)).replace
        (Replacement.identity P G) = a
  rw [Formula.substituteIdentity, Formula.replaceIdentity]

theorem Action.ofMap_liftArguments
    {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (K : List (Ty S.arity)) :
    Action.ofMap (m.liftArguments K) = (Action.ofMap m).liftArguments K := by
  apply Action.ext
  . exact WorldMap.liftArgumentsTerms m K
  . exact WorldMap.liftArgumentsPredicates m K

theorem WorldMap.liftArguments_compose_same
    {P Q R G H J} {h : History S N P G} {k : History S N Q H}
    {l : History S N R J} (m : WorldMap h k) (n : WorldMap k l)
    (K : List (Ty S.arity)) :
    ((m.liftArguments K).compose (n.liftArguments K)).SameSubstitution
      ((m.compose n).liftArguments K) := by
  apply WorldMap.sameSubstitution_of_action
  calc
    Action.ofMap ((m.liftArguments K).compose (n.liftArguments K)) =
        (Action.ofMap (m.liftArguments K)).compose
          (Action.ofMap (n.liftArguments K)) := rfl
    _ = ((Action.ofMap m).liftArguments K).compose
          ((Action.ofMap n).liftArguments K) := by
      rw [Action.ofMap_liftArguments, Action.ofMap_liftArguments]
    _ = Action.liftArguments K
          ((Action.ofMap m).compose (Action.ofMap n)) :=
      Action.liftArgumentsComposition (Action.ofMap m) (Action.ofMap n) K
    _ = Action.liftArguments K (Action.ofMap (m.compose n)) := rfl
    _ = Action.ofMap ((m.compose n).liftArguments K) :=
      (Action.ofMap_liftArguments (m.compose n) K).symm

theorem WorldMap.liftArguments_identity_same
    {P G} {h : History S N P G} (K : List (Ty S.arity)) :
    ((WorldMap.identity h).liftArguments K).SameSubstitution
      (WorldMap.identity (History.arguments K h)) := by
  apply WorldMap.sameSubstitution_of_action
  calc
    Action.ofMap ((WorldMap.identity h).liftArguments K) =
        (Action.identity h).liftArguments K :=
      Action.ofMap_liftArguments (WorldMap.identity h) K
    _ = Action.identity (History.arguments K h) :=
      Action.liftArgumentsIdentity (h := h) K

theorem WorldMap.dropArguments_argumentMap_identity
    {P G} {h : History S N P G} (K : List (Ty S.arity))
    (args : Substitution S K G) :
    ((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K).compose
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap h K args)).SameSubstitution
        (WorldMap.identity h) := by
  apply WorldMap.sameSubstitution_of_action
  have dropped : Action.ofMap
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K) =
      Action.dropArguments h K := by
    apply Action.ext
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsTerms h K
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsPredicates h K
  have arguments : Action.ofMap
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap h K args) =
      Action.arguments h args := by
    apply Action.ext
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms h K args
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapPredicates h K args
  calc
    Action.ofMap ((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K).compose
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap h K args)) =
        (Action.ofMap
          (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K)).compose
        (Action.ofMap
          (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap h K args)) := rfl
    _ = (Action.dropArguments h K).compose (Action.arguments h args) := by
      rw [dropped, arguments]
    _ = Action.identity h :=
      Action.dropOpen h args
    _ = Action.ofMap (WorldMap.identity h) := rfl

theorem WorldMap.liftArguments_dropArguments_argumentMap_identity
    {P G} {h : History S N P G} (K : List (Ty S.arity))
    (args : Substitution S K G) (J : List (Ty S.arity)) :
    (((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K).liftArguments J).compose
      ((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap h K args).liftArguments J)).SameSubstitution
        (WorldMap.identity (History.arguments J h)) := by
  have base := WorldMap.dropArguments_argumentMap_identity (h := h) K args
  have lifted := WorldMap.SameSubstitution.liftArguments base J
  have composed := WorldMap.liftArguments_compose_same
    (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K)
    (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap h K args) J
  have identity := WorldMap.liftArguments_identity_same (h := h) J
  exact composed.trans (lifted.trans identity)

theorem WorldMap.dropArguments_liftArguments_same
    {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (K : List (Ty S.arity)) :
    ((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K).compose
      (m.liftArguments K)).SameSubstitution
        (m.compose
          (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K)) := by
  apply WorldMap.sameSubstitution_of_action
  have dropped : Action.ofMap
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K) =
      Action.dropArguments h K := by
    apply Action.ext
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsTerms h K
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsPredicates h K
  have dropped' : Action.ofMap
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K) =
      Action.dropArguments k K := by
    apply Action.ext
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsTerms k K
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsPredicates k K
  calc
    Action.ofMap ((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K).compose
        (m.liftArguments K)) =
      (Action.ofMap
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap h K)).compose
        (Action.ofMap (m.liftArguments K)) := rfl
    _ = (Action.dropArguments h K).compose
        ((Action.ofMap m).liftArguments K) := by
      rw [dropped, Action.ofMap_liftArguments]
    _ = (Action.ofMap m).compose (Action.dropArguments k K) :=
      Action.dropLift (Action.ofMap m)
    _ = Action.ofMap (m.compose
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K)) := by
      change _ = (Action.ofMap m).compose
        (Action.ofMap
          (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K))
      rw [dropped']

theorem appendSplit {G H K} (sigma : Substitution S (K ++ G) H) :
    @Eq (Substitution S (K ++ G) H) sigma
      (appendSubstitution
        (composeSubstitution (formalArguments K G) sigma)
        (composeSubstitution (captureArguments K G) sigma)) := by
  have composed := appendComposition (formalArguments K G)
    (captureArguments K G) sigma
  rw [appendReconstruct K G] at composed
  have identityCompose : @Eq (Substitution S (K ++ G) H)
      (composeSubstitution
        (Logic.HigherOrder.Quantified.identitySubstitution (S := S) (K ++ G)) sigma)
      sigma := by
    funext A v
    rfl
  rw [identityCompose] at composed
  exact composed

theorem composeFormalUnder {G H K} (sigma : Substitution S G H) :
    @Eq (Substitution S K (K ++ H))
      (composeSubstitution (formalArguments K G) (underArguments K sigma))
      (formalArguments K H) := by
  funext A v
  exact underFormal sigma v

theorem Action.liftDropComposeArguments
    {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (m : Action (History.arguments K h) k) :
    (Action.liftArguments K ((Action.dropArguments h K).compose m)).compose
        (Action.arguments k
          (composeSubstitution (formalArguments K G) m.terms)) = m := by
  let droppedAction : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Action h k :=
    (Action.dropArguments h K).compose m
  apply Action.ext
  . change @Eq (Substitution S (K ++ G) H)
      (composeSubstitution
        (underArguments K
          (composeSubstitution (captureArguments K G) m.terms))
        (appendSubstitution
          (composeSubstitution (formalArguments K G) m.terms)
          (Logic.HigherOrder.Quantified.identitySubstitution H)))
      m.terms
    rw [underAppend, Logic.HigherOrder.Nominal.Inductive.Positive.argsIdentity]
    exact (appendSplit (K := K) m.terms).symm
  . change @Eq (Replacement S N P Q H)
      (Replacement.compose
        (Replacement.mapTerms
          droppedAction.predicates
          (captureArguments K H))
        (appendSubstitution
          (composeSubstitution (formalArguments K G) m.terms)
          (Logic.HigherOrder.Quantified.identitySubstitution H))
        (Replacement.identity Q H))
      m.predicates
    have dropped : @Eq (Replacement S N P Q H) droppedAction.predicates
        m.predicates := by
      dsimp only [droppedAction, Action.compose, Action.dropArguments]
      rw [Replacement.composeBind, Replacement.identityMapTerms,
        Replacement.bindLeftIdentity]
    rw [dropped, Replacement.composeBind, Replacement.bindRightIdentity,
      Replacement.mapTermsComposition, captureOpen,
      Replacement.mapTermsIdentity]

theorem WorldMap.drop_lift_lift_argument_same
    {Q H K R J} {k : History S N Q H} {l : History S N R J}
    (m : WorldMap (History.arguments K k) l) :
    (((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap
        k K).liftArguments K).compose
      ((m.liftArguments K).compose
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
          l K (composeSubstitution (formalArguments K H) m.terms)))).SameSubstitution m := by
  let drop := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K
  let args : Substitution S K J :=
    composeSubstitution (formalArguments K H) m.terms
  let arg := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
    l K args
  have dropped : Action.ofMap drop = Action.dropArguments k K := by
    apply Action.ext
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsTerms k K
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsPredicates k K
  have argument : Action.ofMap arg = Action.arguments l args := by
    apply Action.ext
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms
        l K args
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapPredicates
        l K args
  apply WorldMap.sameSubstitution_of_action
  calc
    Action.ofMap ((drop.liftArguments K).compose
        ((m.liftArguments K).compose arg)) =
        (Action.ofMap (drop.liftArguments K)).compose
          ((Action.ofMap (m.liftArguments K)).compose (Action.ofMap arg)) := rfl
    _ = (((Action.ofMap drop).liftArguments K)).compose
          (((Action.ofMap m).liftArguments K).compose (Action.ofMap arg)) := by
      rw [Action.ofMap_liftArguments (m := drop) K,
        Action.ofMap_liftArguments (m := m) K]
    _ = ((Action.dropArguments k K).liftArguments K).compose
          (((Action.ofMap m).liftArguments K).compose
            (Action.arguments l args)) := by
      rw [dropped, argument]
    _ = (((Action.dropArguments k K).liftArguments K).compose
          ((Action.ofMap m).liftArguments K)).compose
            (Action.arguments l args) := by
      exact (Action.associative _ _ _).symm
    _ = ((Action.liftArguments K (Action.dropArguments k K)).compose
          (Action.liftArguments K (Action.ofMap m))).compose
            (Action.arguments l args) := rfl
    _ = (Action.liftArguments K
          ((Action.dropArguments k K).compose (Action.ofMap m))).compose
            (Action.arguments l args) := by
      rw [Action.liftArgumentsComposition]
    _ = Action.ofMap m := by
      exact Action.liftDropComposeArguments (m := Action.ofMap m)

theorem Parameter.transport_transport_same
    {P Q G H} {h : History S N P G} {k : History S N Q H}
    {K : List (Ty S.arity)} (p : Parameter h K)
    (m : WorldMap h k) (n : WorldMap k h)
    (same : ((m.liftArguments K).compose (n.liftArguments K)).SameSubstitution
      (WorldMap.identity (History.arguments K h))) :
    ((p.transport m).transport n).Same p := by
  let mK := m.liftArguments K
  let nK := n.liftArguments K
  let composed := mK.compose nK
  have composedAt : composed.apply p.label = p.label :=
    (same.apply p.label).trans (WorldMap.applyIdentityFormula p.label)
  let labels : ((p.transport m).transport n).label = p.label :=
    (WorldMap.applyComposition mK nK p.label).trans composedAt
  refine { labels := labels, candidates := ?_ }
  intro R J l q
  let intermediate := p.transport m
  let final := intermediate.transport n
  let shifted := nK.compose q
  let combined := mK.compose shifted
  let mapAssoc := WorldMap.composeAssociative mK nK q
  have sameComposed : composed.SameSubstitution
      (WorldMap.identity (History.arguments K h)) := same
  have sameShift : (composed.compose q).SameSubstitution
      ((WorldMap.identity (History.arguments K h)).compose q) :=
    WorldMap.SameSubstitution.compose sameComposed
      (WorldMap.SameSubstitution.refl q)
  have sameLeft : ((WorldMap.identity (History.arguments K h)).compose q).SameSubstitution q :=
    WorldMap.composeLeftIdentity q
  have combinedSame : combined.SameSubstitution q :=
    mapAssoc.symm.trans (sameShift.trans sameLeft)
  let firstCast : shifted.apply intermediate.label = combined.apply p.label :=
    WorldMap.applyComposition mK shifted p.label
  let secondCast : q.apply final.label = shifted.apply intermediate.label :=
    WorldMap.applyComposition nK q intermediate.label
  let outerCast := congrArg (fun a => q.apply a) labels
  change Saturated.retype outerCast
      (Saturated.retype secondCast.symm
        (Saturated.retype firstCast.symm (p.candidateAt l combined))) =
    p.candidateAt l q
  calc
    Saturated.retype outerCast
        (Saturated.retype secondCast.symm
          (Saturated.retype firstCast.symm (p.candidateAt l combined))) =
        Saturated.retype
          ((firstCast.symm.trans secondCast.symm).trans outerCast)
          (p.candidateAt l combined) := by
      rw [Saturated.retype_trans firstCast.symm secondCast.symm]
      rw [Saturated.retype_trans
        (firstCast.symm.trans secondCast.symm) outerCast]
    _ = Saturated.retype (combinedSame.apply p.label) (p.candidateAt l combined) :=
      Saturated.retype_proofIrrel _ _ _
    _ = p.candidateAt l q := p.same combinedSame

theorem Parameter.transport_transport_compare
    {P Q G H} {h : History S N P G} {k : History S N Q H}
    {R Rp J J'} {k' : History S N Rp J'} {l : History S N R J}
    {K : List (Ty S.arity)} {p q : Parameter h K} (parameterSame : p.Same q)
    (m : WorldMap h k) (n : WorldMap k l)
    (m' : WorldMap h k') (n' : WorldMap k' l)
    (same : ((m.liftArguments K).compose (n.liftArguments K)).SameSubstitution
      ((m'.liftArguments K).compose (n'.liftArguments K))) :
    ((p.transport m).transport n).Same ((q.transport m').transport n') := by
  let mK := m.liftArguments K
  let nK := n.liftArguments K
  let m'K := m'.liftArguments K
  let n'K := n'.liftArguments K
  let leftComposite := mK.compose nK
  let rightComposite := m'K.compose n'K
  have compositeLabels : leftComposite.apply p.label =
      rightComposite.apply q.label := by
    calc
      leftComposite.apply p.label = rightComposite.apply p.label := same.apply p.label
      _ = rightComposite.apply q.label :=
        congrArg (fun label => rightComposite.apply label) parameterSame.labels
  let labels : ((p.transport m).transport n).label =
      ((q.transport m').transport n').label :=
    (WorldMap.applyComposition mK nK p.label).trans
      (compositeLabels.trans
        (WorldMap.applyComposition m'K n'K q.label).symm)
  refine { labels := labels, candidates := ?_ }
  intro T L target qmap
  let intermediate := p.transport m
  let final := intermediate.transport n
  let intermediate' := q.transport m'
  let final' := intermediate'.transport n'
  let shifted := nK.compose qmap
  let shifted' := n'K.compose qmap
  let combined := mK.compose shifted
  let combined' := m'K.compose shifted'
  have sameCombined : combined.SameSubstitution combined' := by
    have shiftedSame : (leftComposite.compose qmap).SameSubstitution
        (rightComposite.compose qmap) :=
      WorldMap.SameSubstitution.compose same
        (WorldMap.SameSubstitution.refl qmap)
    exact (WorldMap.composeAssociative mK nK qmap).symm.trans
      (shiftedSame.trans (WorldMap.composeAssociative m'K n'K qmap))
  let leftFinalLabel := nK.apply (mK.apply p.label)
  let rightFinalLabel := n'K.apply (m'K.apply q.label)
  have finalLabels : leftFinalLabel = rightFinalLabel :=
    (WorldMap.applyComposition mK nK p.label).trans
      (compositeLabels.trans
        (WorldMap.applyComposition m'K n'K q.label).symm)
  let common := qmap.apply rightFinalLabel
  have firstLeft : combined.apply p.label = common :=
    ((WorldMap.applyComposition mK shifted p.label).symm.trans
      (WorldMap.applyComposition nK qmap (mK.apply p.label)).symm).trans
        (congrArg (fun label => qmap.apply label) finalLabels)
  have firstRight : combined'.apply q.label = common :=
    (WorldMap.applyComposition m'K shifted' q.label).symm.trans
      (WorldMap.applyComposition n'K qmap (m'K.apply q.label)).symm
  let firstCast : shifted.apply intermediate.label = combined.apply p.label :=
    WorldMap.applyComposition mK shifted p.label
  let secondCast : qmap.apply final.label =
      shifted.apply intermediate.label :=
    WorldMap.applyComposition nK qmap intermediate.label
  let firstCast' : shifted'.apply intermediate'.label = combined'.apply q.label :=
    WorldMap.applyComposition m'K shifted' q.label
  let secondCast' : qmap.apply final'.label =
      shifted'.apply intermediate'.label :=
    WorldMap.applyComposition n'K qmap intermediate'.label
  let outerCast := congrArg (fun a => qmap.apply a) labels
  change Saturated.retype outerCast
      (Saturated.retype secondCast.symm
        (Saturated.retype firstCast.symm (p.candidateAt target combined))) =
    Saturated.retype secondCast'.symm
      (Saturated.retype firstCast'.symm (q.candidateAt target combined'))
  have firstStep : Saturated.retype outerCast
        (Saturated.retype secondCast.symm
          (Saturated.retype firstCast.symm (p.candidateAt target combined))) =
      Saturated.retype
        ((firstCast.symm.trans secondCast.symm).trans outerCast)
        (p.candidateAt target combined) := by
    rw [Saturated.retype_trans firstCast.symm secondCast.symm]
    rw [Saturated.retype_trans
      (firstCast.symm.trans secondCast.symm) outerCast]
  have secondStep :
      Saturated.retype
        ((firstCast.symm.trans secondCast.symm).trans outerCast)
        (p.candidateAt target combined) =
      Saturated.retype firstLeft (p.candidateAt target combined) :=
    Saturated.retype_proofIrrel _ _ _
  have thirdStep :
      Saturated.retype firstLeft (p.candidateAt target combined) =
        Saturated.retype firstRight (q.candidateAt target combined') :=
    parameterSame.candidateAcross sameCombined firstLeft firstRight
  have fourthStep :
      Saturated.retype firstRight (q.candidateAt target combined') =
        Saturated.retype (firstCast'.symm.trans secondCast'.symm)
          (q.candidateAt target combined') :=
    Saturated.retype_proofIrrel _ _ _
  have fifthStep :
      Saturated.retype (firstCast'.symm.trans secondCast'.symm)
          (q.candidateAt target combined') =
        Saturated.retype secondCast'.symm
          (Saturated.retype firstCast'.symm (q.candidateAt target combined')) :=
    (Saturated.retype_trans firstCast'.symm secondCast'.symm _).symm
  exact firstStep.trans (secondStep.trans (thirdStep.trans
    (fourthStep.trans fifthStep)))

theorem Parameter.transport_drop_transport_candidate
    {Q H K R J} {k : History S N Q H} {l : History S N R J}
    (p : Parameter k K)
    (m : WorldMap (History.arguments K k) l)
    (q : WorldMap (History.arguments K l) l)
    (same :
      (((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap
        k K).liftArguments K).compose
          ((m.liftArguments K).compose q)).SameSubstitution m) :
    let p1 := p.transport
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K)
    let p2 := p1.transport m
    let shifted := (m.liftArguments K).compose q
    let labelCast : q.apply p2.label = m.apply p.label :=
      (WorldMap.applyComposition (m.liftArguments K) q p1.label).trans
        ((WorldMap.applyComposition
          ((Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K).liftArguments K)
          shifted p.label).trans (same.apply p.label))
    p2.candidateAt l q = Saturated.retype labelCast.symm (p.candidateAt l m) := by
  let drop := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K
  let p1 := p.transport drop
  let p2 := p1.transport m
  let shifted := (m.liftArguments K).compose q
  let combined := (drop.liftArguments K).compose shifted
  let first : combined.apply p.label = m.apply p.label := same.apply p.label
  let qCast : q.apply p2.label = shifted.apply p1.label :=
    WorldMap.applyComposition (m.liftArguments K) q p1.label
  let middleCast : shifted.apply p1.label = combined.apply p.label :=
    WorldMap.applyComposition (drop.liftArguments K) shifted p.label
  let labelCast : q.apply p2.label = m.apply p.label :=
    qCast.trans (middleCast.trans first)
  let leftToCombined : combined.apply p.label = q.apply p2.label :=
    middleCast.symm.trans qCast.symm
  change p2.candidateAt l q = Saturated.retype labelCast.symm (p.candidateAt l m)
  calc
    p2.candidateAt l q =
        Saturated.retype leftToCombined (p.candidateAt l combined) := by
      change Saturated.retype qCast.symm
          (Saturated.retype middleCast.symm (p.candidateAt l combined)) =
        Saturated.retype (middleCast.symm.trans qCast.symm)
          (p.candidateAt l combined)
      exact Saturated.retype_trans middleCast.symm qCast.symm _
    _ = Saturated.retype labelCast.symm
          (Saturated.retype first (p.candidateAt l combined)) := by
      rw [Saturated.retype_trans first labelCast.symm]
    _ = Saturated.retype labelCast.symm (p.candidateAt l m) := by
      rw [p.same same]

theorem Assignment.argumentsTransport
    {P Q G H R J} {k : History S N Q H} {l : History S N R J}
    (m : WorldMap k l) (e : Assignment k P G) (K : List (Ty S.arity)) :
    ((e.transport m).arguments K).Same ((e.arguments K).transport (m.liftArguments K)) := by
  refine { terms := ?_, values := ?_ }
  . dsimp only [Assignment.arguments, Assignment.transport]
    rw [WorldMap.liftArgumentsTerms]
    change @Eq (Substitution S (K ++ G) (K ++ J))
      (underArguments K (composeSubstitution e.terms m.terms))
      (composeSubstitution (underArguments K e.terms) (underArguments K m.terms))
    exact (Logic.HigherOrder.Nominal.PredicateWorld.Binding.underComposition
      K e.terms m.terms).symm
  . intro L j
    dsimp only [Assignment.arguments, Assignment.transport]
    let p := e.values j
    let leftMap := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap l K
    let rightMap := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K
    let transportedMap : WorldMap (History.arguments K k) (History.arguments K l) :=
      m.liftArguments K
    have composed := WorldMap.dropArguments_liftArguments_same m K
    have lifted := WorldMap.SameSubstitution.liftArguments composed L
    have maps : ((m.liftArguments L).compose (leftMap.liftArguments L)).SameSubstitution
        ((rightMap.liftArguments L).compose (transportedMap.liftArguments L)) :=
      (WorldMap.liftArguments_compose_same m leftMap L).trans
        (lifted.symm.trans
          (WorldMap.liftArguments_compose_same rightMap transportedMap L).symm)
    exact Parameter.transport_transport_compare (Parameter.Same.refl p)
      m leftMap rightMap transportedMap maps

theorem Parameter.transport_identity_same
    {P G} {h : History S N P G} {K : List (Ty S.arity)}
    (p : Parameter h K) :
    (p.transport (WorldMap.identity h)).Same p := by
  let identityMap := (WorldMap.identity h).liftArguments K
  have sameIdentity : identityMap.SameSubstitution
      (WorldMap.identity (History.arguments K h)) :=
    WorldMap.liftArguments_identity_same (h := h) K
  have labelAt : identityMap.apply p.label = p.label :=
    (sameIdentity.apply p.label).trans (WorldMap.applyIdentityFormula p.label)
  refine { labels := labelAt, candidates := ?_ }
  intro R J target qmap
  let combined := identityMap.compose qmap
  have sameCombined : combined.SameSubstitution qmap :=
    (WorldMap.SameSubstitution.compose sameIdentity
      (WorldMap.SameSubstitution.refl qmap)).trans
        (WorldMap.composeLeftIdentity qmap)
  let cast := WorldMap.applyComposition identityMap qmap p.label
  let outer := congrArg (fun a => qmap.apply a) labelAt
  change Saturated.retype outer
      (Saturated.retype cast.symm (p.candidateAt target combined)) =
    p.candidateAt target qmap
  have step : Saturated.retype outer
      (Saturated.retype cast.symm (p.candidateAt target combined)) =
      Saturated.retype (cast.symm.trans outer) (p.candidateAt target combined) :=
    Saturated.retype_trans cast.symm outer _
  exact step.trans
    ((Saturated.retype_proofIrrel _ _ _).trans (p.same sameCombined))

theorem Assignment.transport_transport_same
    {P Q G H R J T L} {k : History S N Q H} {l : History S N R J}
    {u : History S N T L} (e : Assignment k P G)
    (m : WorldMap k l) (n : WorldMap l u) :
    ((e.transport m).transport n).Same (e.transport (m.compose n)) := by
  refine { terms := ?_, values := ?_ }
  . change @Eq (Substitution S G L)
      (composeSubstitution (composeSubstitution e.terms m.terms) n.terms)
      (composeSubstitution e.terms (composeSubstitution m.terms n.terms))
    exact Logic.HigherOrder.Nominal.Inductive.Positive.argsComposition
      e.terms m.terms n.terms
  . intro K i
    dsimp only [Assignment.transport]
    let p := e.values i
    let identityMap : WorldMap u u := WorldMap.identity u
    have liftCompose := WorldMap.liftArguments_compose_same m n K
    let mapped := (m.compose n).liftArguments K
    have mappedIdentity : mapped.SameSubstitution
        (mapped.compose (identityMap.liftArguments K)) :=
      (WorldMap.composeRightIdentity mapped).symm.trans
        ((WorldMap.SameSubstitution.refl mapped).compose
          (WorldMap.liftArguments_identity_same (h := u) K).symm)
    have maps : ((m.liftArguments K).compose (n.liftArguments K)).SameSubstitution
        ((mapped).compose (identityMap.liftArguments K)) :=
      liftCompose.trans mappedIdentity
    exact (Parameter.transport_transport_compare (Parameter.Same.refl p)
      m n (m.compose n) identityMap maps).trans
        (Parameter.transport_identity_same (p.transport (m.compose n)))

theorem Assignment.sameSymm {P G Q H} {k : History S N Q H}
    {e f : Assignment k P G} (same : e.Same f) : f.Same e where
  terms := same.terms.symm
  values i := (same.values i).symm

theorem Assignment.sameTrans {P G Q H} {k : History S N Q H}
    {e f g : Assignment k P G}
    (first : e.Same f) (second : f.Same g) : e.Same g where
  terms := first.terms.trans second.terms
  values i := (first.values i).trans (second.values i)

theorem Assignment.restrictTermsArguments
    {T Q H G} {k : History S N Q H} (e : Assignment k T G)
    (K : List (Ty S.arity)) (args : Substitution S K G) :
    (e.restrictTerms (appendSubstitution args
      (Logic.HigherOrder.Quantified.identitySubstitution (S := S) G))).Same
      ((e.arguments K).transport
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
          k K (composeSubstitution args e.terms))) := by
  let sigma : Substitution S (K ++ G) G :=
    appendSubstitution args
      (Logic.HigherOrder.Quantified.identitySubstitution (S := S) G)
  let m : WorldMap (History.arguments K k) k :=
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
      k K (composeSubstitution args e.terms)
  refine { terms := ?_, values := ?_ }
  . change @Eq (Substitution S (K ++ G) H)
      (composeSubstitution sigma e.terms)
      (composeSubstitution (underArguments K e.terms) m.terms)
    rw [Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms]
    rw [underAppend]
    rw [Logic.HigherOrder.Nominal.Inductive.Positive.argsIdentity]
    rw [appendComposition args
      (Logic.HigherOrder.Quantified.identitySubstitution (S := S) G) e.terms]
    rfl
  . intro J j
    dsimp only [Assignment.restrictTerms, Assignment.arguments, Assignment.transport]
    exact (Parameter.transport_transport_same (e.values j)
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K)
      m (WorldMap.liftArguments_dropArguments_argumentMap_identity
        (h := k) K (composeSubstitution args e.terms) J)).symm

theorem Saturated.cutFree_eq_retype {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b) :
    cutFreeCandidate h a =
      Saturated.retype eq.symm (cutFreeCandidate h b) := by
  rw [<- Saturated.retype_cutFree eq]
  cases eq
  rfl

theorem interpretation_same {P G Q H} {k : History S N Q H}
    {e f : Assignment k P G} (same : e.Same f)
    (a : Formula S N P G) :
    interpretation a e =
      Saturated.retype (same.apply a).symm (interpretation a f) := by
  induction a generalizing Q H with
  | fixed positive =>
    rw [interpretation_fixed, interpretation_fixed]
    unfold fixedInterpretation
    cases positive with
    | one => rfl
    | atom _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | equal t u =>
      let fLeft : Equational.Fact S N H :=
        .equal (subst e.terms t) (subst e.terms u)
      let fRight : Equational.Fact S N H :=
        .equal (subst f.terms t) (subst f.terms u)
      change Candidates.factCandidate (h := k) (f := fLeft) =
        Saturated.retype (same.apply (.fixed (.equal t u))).symm
          (Candidates.factCandidate (h := k) (f := fRight))
      have factEq : Formula.fact (P := Q) fLeft = Formula.fact (P := Q) fRight := by
        simp only [fLeft, fRight, Formula.fact, same.terms]
      have castEq : same.apply (.fixed (.equal t u)) = factEq := Subsingleton.elim _ _
      rw [castEq]
      exact (Saturated.retype_factCandidate factEq.symm).symm
    | fresh s allowed name value =>
      let fLeft : Equational.Fact S N H :=
        .fresh allowed (subst e.terms name) (subst e.terms value)
      let fRight : Equational.Fact S N H :=
        .fresh allowed (subst f.terms name) (subst f.terms value)
      change Candidates.factCandidate (h := k) (f := fLeft) =
        Saturated.retype (same.apply (.fixed (.fresh s allowed name value))).symm
          (Candidates.factCandidate (h := k) (f := fRight))
      have factEq : Formula.fact (P := Q) fLeft = Formula.fact (P := Q) fRight := by
        simp only [fLeft, fRight, Formula.fact, same.terms]
      have castEq : same.apply (.fixed (.fresh s allowed name value)) = factEq :=
        Subsingleton.elim _ _
      rw [castEq]
      exact (Saturated.retype_factCandidate factEq.symm).symm
    | tensor _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | lolli _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | conj _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | plus _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | top => rfl
    | zero => rfl
    | bang _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | all _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | ex _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | nabla _ _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
    | mu _ _ _ => exact Saturated.cutFree_eq_retype (same.apply _)
  | pred i args =>
    rename_i P0 G0 K
    rw [interpretation_pred, interpretation_pred]
    let m := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
      (S := S) (N := N) k K (composeSubstitution args e.terms)
    let n := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
      (S := S) (N := N) k K (composeSubstitution args f.terms)
    have maps : m.SameSubstitution n := by
      constructor
      . change @Eq (Substitution S (K ++ H) H) m.terms n.terms
        rw [Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms,
          Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms]
        have composedEq : @Eq (Substitution S K H)
            (composeSubstitution args e.terms)
            (composeSubstitution args f.terms) := by
          funext A v
          exact congrArg
            (fun (rho : Substitution S G0 H) => subst rho (args v)) same.terms
        let addIdentity : Substitution S K H -> Substitution S (K ++ H) H :=
          fun rho => appendSubstitution rho
            (Logic.HigherOrder.Quantified.identitySubstitution (S := S) H)
        exact congrArg addIdentity composedEq
      . change @Eq (Replacement S N Q Q H) m.predicates n.predicates
        rw [Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapPredicates,
          Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapPredicates]
    let one := argumentMapApply (h := k)
      (args := composeSubstitution args e.terms) (a := (e.values i).label)
    let two := argumentMapApply (h := k)
      (args := composeSubstitution args f.terms) (a := (f.values i).label)
    have oneType : m.apply (e.values i).label = e.apply (.pred i args) :=
      one
    have twoType : n.apply (f.values i).label = f.apply (.pred i args) :=
      two
    let outer : f.apply (.pred i args) = e.apply (.pred i args) :=
      (same.apply (.pred i args)).symm
    have candidate := (same.values i).candidateAcross maps oneType
      (twoType.trans outer)
    calc
      interpretation (.pred i args) e =
          Saturated.retype oneType ((e.values i).candidateAt k m) :=
        interpretation_pred i args e
      _ = Saturated.retype (twoType.trans outer)
            ((f.values i).candidateAt k n) := candidate
      _ = Saturated.retype outer
            (Saturated.retype twoType ((f.values i).candidateAt k n)) :=
        (Saturated.retype_trans twoType outer _).symm
      _ = Saturated.retype outer (interpretation (.pred i args) f) :=
        congrArg (Saturated.retype outer)
          (Saturated.retype_proofIrrel twoType two _).symm
  | tensor a b iha ihb =>
    rw [interpretation_tensor, interpretation_tensor]
    let one := (same.apply a).symm
    let two := (same.apply b).symm
    change Candidates.tensor (interpretation a e) (interpretation b e) =
      Saturated.retype (pairCongr Formula.tensor one two)
        (Candidates.tensor (interpretation a f) (interpretation b f))
    rw [Saturated.retype_tensor]
    rw [iha same, ihb same]
  | lolli a b iha ihb =>
    rw [interpretation_lolli, interpretation_lolli]
    let one := (same.apply a).symm
    let two := (same.apply b).symm
    change Candidates.implication (interpretation a e) (interpretation b e) =
      Saturated.retype (pairCongr Formula.lolli one two)
        (Candidates.implication (interpretation a f) (interpretation b f))
    rw [Saturated.retype_lolli]
    rw [iha same, ihb same]
  | conj a b iha ihb =>
    rw [interpretation_conj, interpretation_conj]
    let one := (same.apply a).symm
    let two := (same.apply b).symm
    change Candidates.conjunction (interpretation a e) (interpretation b e) =
      Saturated.retype (pairCongr Formula.conj one two)
        (Candidates.conjunction (interpretation a f) (interpretation b f))
    rw [Saturated.retype_conj]
    rw [iha same, ihb same]
  | plus a b iha ihb =>
    rw [interpretation_plus, interpretation_plus]
    let one := (same.apply a).symm
    let two := (same.apply b).symm
    change Candidates.disjunction (interpretation a e) (interpretation b e) =
      Saturated.retype (pairCongr Formula.plus one two)
        (Candidates.disjunction (interpretation a f) (interpretation b f))
    rw [Saturated.retype_plus]
    rw [iha same, ihb same]
  | bang a iha =>
    rw [interpretation_bang, interpretation_bang]
    let inner := (same.apply a).symm
    change Candidates.exponential (interpretation a e) =
      Saturated.retype (congrArg Formula.bang inner)
        (Candidates.exponential (interpretation a f))
    rw [Saturated.retype_bang]
    rw [iha same]
  | all s a iha =>
    rw [interpretation_all, interpretation_all]
    have outer : Formula.all s (e.termBody a) =
        Formula.all s (f.termBody a) := same.apply (.all s a)
    let bodyRev := allEqualInjective outer.symm
    change Candidates.universal
        (Saturated.retype (e.applyEigenTerm (s := s) a)
          (interpretation a (e.eigenTerm s))) =
      Saturated.retype outer.symm
        (Candidates.universal
          (Saturated.retype (f.applyEigenTerm (s := s) a)
            (interpretation a (f.eigenTerm s))))
    rw [Saturated.retype_universal outer.symm]
    apply congrArg Candidates.universal
    rw [show allEqualInjective outer.symm = bodyRev from rfl]
    let castSub := ((Assignment.Same.eigenTerm same).apply a).symm
    let castLeft := e.applyEigenTerm (s := s) a
    let castRight := f.applyEigenTerm (s := s) a
    have recursive := iha (Assignment.Same.eigenTerm same)
    calc
      Saturated.retype castLeft
          (interpretation a (e.eigenTerm s)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a (f.eigenTerm s))) := by rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a (f.eigenTerm s)) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castRight.trans bodyRev)
            (interpretation a (f.eigenTerm s)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype bodyRev
            (Saturated.retype castRight
              (interpretation a (f.eigenTerm s))) :=
          (Saturated.retype_trans castRight bodyRev _).symm
  | ex s a iha =>
    rw [interpretation_ex, interpretation_ex]
    have outer : Formula.ex s (e.termBody a) =
        Formula.ex s (f.termBody a) := same.apply (.ex s a)
    let bodyRev := exEqualInjective outer.symm
    change Candidates.existential (fun t =>
        Saturated.retype (e.applyTerm (s := s) a t)
          (interpretation a (e.term t))) =
      Saturated.retype outer.symm
        (Candidates.existential fun t =>
          Saturated.retype (f.applyTerm (s := s) a t)
            (interpretation a (f.term t)))
    rw [Saturated.retype_existential outer.symm]
    apply congrArg Candidates.existential
    funext t
    let castSub := ((Assignment.Same.term same t).apply a).symm
    let castLeft := e.applyTerm (s := s) a t
    let castRight := f.applyTerm (s := s) a t
    have recursive := iha (Assignment.Same.term same t)
    calc
      Saturated.retype castLeft
          (interpretation a (e.term t)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a (f.term t))) := by rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a (f.term t)) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castRight.trans
            (instantiateTermEqual bodyRev t))
            (interpretation a (f.term t)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype (instantiateTermEqual bodyRev t)
            (Saturated.retype castRight
              (interpretation a (f.term t))) :=
          (Saturated.retype_trans castRight
            (instantiateTermEqual bodyRev t) _).symm
  | nabla s allowed a iha =>
    rw [interpretation_nabla, interpretation_nabla]
    let outer := same.apply (.nabla s allowed a)
    let outerLeft := e.applyNabla (s := s) allowed a
    let outerRight := f.applyNabla (s := s) allowed a
    let freshSame := Assignment.Same.fresh same allowed
    let childRev := (freshSame.apply a).symm
    let innerEq := congrArg (Formula.nabla s allowed) childRev
    let rhsCast := outerRight.symm.trans outer.symm
    change Saturated.retype outerLeft.symm
        (Candidates.block
          (interpretation a (e.fresh s allowed))) =
      Saturated.retype outer.symm
        (Saturated.retype outerRight.symm
          (Candidates.block
            (interpretation a (f.fresh s allowed))))
    rw [Saturated.retype_trans outerRight.symm outer.symm]
    calc
      Saturated.retype outerLeft.symm
          (Candidates.block
            (interpretation a (e.fresh s allowed))) =
          Saturated.retype outerLeft.symm
            (Candidates.block
              (Saturated.retype childRev
                (interpretation a (f.fresh s allowed)))) := by
            exact congrArg
              (Saturated.retype outerLeft.symm)
              (congrArg Candidates.block (iha freshSame))
      _ = Saturated.retype outerLeft.symm
            (Saturated.retype innerEq
              (Candidates.block
                (interpretation a (f.fresh s allowed)))) := by
            rw [Saturated.retype_nabla childRev]
      _ = Saturated.retype (innerEq.trans outerLeft.symm)
            (Candidates.block
              (interpretation a (f.fresh s allowed))) :=
          Saturated.retype_trans innerEq outerLeft.symm _
      _ = Saturated.retype rhsCast
            (Candidates.block
              (interpretation a (f.fresh s allowed))) :=
          Saturated.retype_proofIrrel _ _ _
  | allPred K a iha =>
    rw [interpretation_allPred, interpretation_allPred]
    have outer : Formula.allPred K (e.predicateBody a) =
        Formula.allPred K (f.predicateBody a) := same.apply (.allPred K a)
    let bodyRev := allPredEqualInjective outer.symm
    change Candidates.universalPredicate
        (Saturated.retype (e.formalApply K a)
          (interpretation a (e.formal K))) =
      Saturated.retype outer.symm
        (Candidates.universalPredicate
          (Saturated.retype (f.formalApply K a)
            (interpretation a (f.formal K))))
    rw [Saturated.retype_universalPredicate outer.symm]
    apply congrArg Candidates.universalPredicate
    rw [show allPredEqualInjective outer.symm = bodyRev from rfl]
    let castSub := ((Assignment.Same.formal same K).apply a).symm
    let castLeft := e.formalApply K a
    let castRight := f.formalApply K a
    have recursive := iha (Assignment.Same.formal same K)
    calc
      Saturated.retype castLeft
          (interpretation a (e.formal K)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a (f.formal K))) := by rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a (f.formal K)) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castRight.trans bodyRev)
            (interpretation a (f.formal K)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype bodyRev
            (Saturated.retype castRight
              (interpretation a (f.formal K))) :=
          (Saturated.retype_trans castRight bodyRev _).symm
  | exPred K a iha =>
    rw [interpretation_exPred, interpretation_exPred]
    have outer : Formula.exPred K (e.predicateBody a) =
        Formula.exPred K (f.predicateBody a) := same.apply (.exPred K a)
    let bodyRev := exPredEqualInjective outer.symm
    change Candidates.existentialPredicate (fun p : Parameter k K => p.label)
        (fun p => Saturated.retype (e.applyPredicate a p)
          (interpretation a (e.predicate p))) =
      Saturated.retype outer.symm
        (Candidates.existentialPredicate (fun p : Parameter k K => p.label)
          (fun p => Saturated.retype (f.applyPredicate a p)
            (interpretation a (f.predicate p))))
    rw [Saturated.retype_existentialPredicate outer.symm]
    apply congrArg (Candidates.existentialPredicate
      (fun p : Parameter k K => p.label))
    funext p
    let castSub := ((Assignment.Same.predicate same p).apply a).symm
    let castLeft := e.applyPredicate a p
    let castRight := f.applyPredicate a p
    have recursive := iha (Assignment.Same.predicate same p)
    calc
      Saturated.retype castLeft
          (interpretation a (e.predicate p)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a (f.predicate p))) := by rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a (f.predicate p)) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castRight.trans
            (instantiatePredicateEqual bodyRev p.label))
            (interpretation a (f.predicate p)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype (instantiatePredicateEqual bodyRev p.label)
            (Saturated.retype castRight
              (interpretation a (f.predicate p))) :=
          (Saturated.retype_trans castRight
            (instantiatePredicateEqual bodyRev p.label) _).symm

def Assignment.replacementParameter {T Q H G} {k : History S N Q H}
    (e : Assignment k T G) {K : List (Ty S.arity)}
    (value : Formula S N T (K ++ G)) : Parameter k K where
  label := (e.arguments K).apply value
  candidateAt l m :=
    Saturated.retype (Assignment.applyTransport m (e.arguments K) value).symm
      (interpretation value ((e.arguments K).transport m))
  same {R J l m n} equal := by
    let base := e.arguments K
    let baseM := base.transport m
    let baseN := base.transport n
    let mapped : baseM.Same baseN :=
      Assignment.sameTransport (Assignment.Same.refl base) equal
    let recursiveCast := (mapped.apply value).symm
    let leftCast := (Assignment.applyTransport m base value).symm
    let rightCast := (Assignment.applyTransport n base value).symm
    have recursive := interpretation_same mapped value
    calc
      Saturated.retype (equal.apply (base.apply value))
          (Saturated.retype leftCast
            (interpretation value baseM)) =
          Saturated.retype (leftCast.trans (equal.apply (base.apply value)))
            (interpretation value baseM) :=
        Saturated.retype_trans leftCast (equal.apply (base.apply value)) _
      _ = Saturated.retype (leftCast.trans (equal.apply (base.apply value)))
            (Saturated.retype recursiveCast
              (interpretation value baseN)) := by rw [recursive]
      _ = Saturated.retype
            (recursiveCast.trans
              (leftCast.trans (equal.apply (base.apply value))))
            (interpretation value baseN) :=
        Saturated.retype_trans recursiveCast
          (leftCast.trans (equal.apply (base.apply value))) _
      _ = Saturated.retype rightCast (interpretation value baseN) :=
        Saturated.retype_proofIrrel _ _ _

theorem Assignment.argumentsTerm
    {T Q H G} {k : History S N Q H} (e : Assignment k T G)
    {s : Ty S.arity} (t : Term S H s) (K : List (Ty S.arity)) :
    ((e.term t).arguments K).restrictTerms
        (underArguments K (weakeningSubstitution s)) = e.arguments K := by
  apply Assignment.ext
  . intro A v
    have assignment : @Eq (Substitution S G H)
        (composeSubstitution (weakeningSubstitution s)
          (Scoped.History.assign t e.terms)) e.terms := by
      funext B w
      rfl
    change composeSubstitution (underArguments K (weakeningSubstitution s))
        (underArguments K (Scoped.History.assign t e.terms)) v =
      underArguments K e.terms v
    have full : @Eq (Substitution S (K ++ G) (K ++ H))
        (composeSubstitution (underArguments K (weakeningSubstitution s))
          (underArguments K (Scoped.History.assign t e.terms)))
        (underArguments K e.terms) :=
      (underComposition K (weakeningSubstitution s)
        (Scoped.History.assign t e.terms)).trans
        (congrArg (underArguments K) assignment)
    exact congrArg (fun substitution
      : Substitution S (K ++ G) (K ++ H) => substitution v) full
  . intro J i
    rfl

/-- Substituting a replacement body and then restricting its assignment
    agrees with applying the unsubstituted body to the original assignment. -/
theorem Assignment.replacementParameter_substitute
    {T Q H G D} {k : History S N Q H} {K : List (Ty S.arity)}
    (e : Assignment k T D) (f : Assignment k T G)
    (sigma : Substitution S D G)
    (arguments : (f.arguments K).restrictTerms
      (underArguments K sigma) = e.arguments K)
    (value : Formula S N T (K ++ D)) :
    (f.replacementParameter (value.substitute (underArguments K sigma))).Same
      (e.replacementParameter value) := by
  let baseF := f.arguments K
  let baseE := e.arguments K
  have labels : baseF.apply (value.substitute (underArguments K sigma)) =
      baseE.apply value := by
    rw [Assignment.applyRestrictTerms, arguments]
  refine { labels := labels, candidates := ?_ }
  intro R J l m
  let baseFM := baseF.transport m
  let baseEM := baseE.transport m
  let transportedRestriction : baseFM.restrictTerms
      (underArguments K sigma) = baseEM := by
    calc
      baseFM.restrictTerms (underArguments K sigma) =
          (baseF.restrictTerms (underArguments K sigma)).transport m :=
        Assignment.restrictTermsTransport (underArguments K sigma) baseF m
      _ = (e.arguments K).transport m := by rw [arguments]
  let leftTransport : m.apply (baseF.apply
      (value.substitute (underArguments K sigma))) =
      baseFM.apply (value.substitute (underArguments K sigma)) :=
    Assignment.applyTransport m baseF (value.substitute (underArguments K sigma))
  let rightTransport : m.apply (baseE.apply value) = baseEM.apply value :=
    Assignment.applyTransport m baseE value
  let substituted := interpretation_substitute value (underArguments K sigma) baseFM
  let restrictionCast : baseEM.apply value =
      (baseFM.restrictTerms (underArguments K sigma)).apply value :=
    congrArg (fun assignment => assignment.apply value) transportedRestriction.symm
  change Saturated.retype (congrArg (fun a => m.apply a) labels)
      (Saturated.retype leftTransport.symm
        (interpretation (value.substitute (underArguments K sigma)) baseFM)) =
    Saturated.retype rightTransport.symm (interpretation value baseEM)
  calc
    Saturated.retype (congrArg (fun a => m.apply a) labels)
        (Saturated.retype leftTransport.symm
          (interpretation (value.substitute (underArguments K sigma)) baseFM)) =
        Saturated.retype
          (leftTransport.symm.trans
            (congrArg (fun a => m.apply a) labels))
          (interpretation (value.substitute (underArguments K sigma)) baseFM) :=
      Saturated.retype_trans leftTransport.symm _ _
    _ = Saturated.retype
          (leftTransport.symm.trans
            (congrArg (fun a => m.apply a) labels))
          (Saturated.retype
            (Assignment.applyRestrictTerms (underArguments K sigma)
              baseFM value).symm
            (interpretation value (baseFM.restrictTerms
              (underArguments K sigma)))) := by
      exact congrArg _ substituted
    _ = Saturated.retype
          ((Assignment.applyRestrictTerms (underArguments K sigma)
              baseFM value).symm.trans
            (leftTransport.symm.trans
              (congrArg (fun a => m.apply a) labels)))
          (interpretation value
            (baseFM.restrictTerms (underArguments K sigma))) :=
      Saturated.retype_trans _ _ _
    _ = Saturated.retype
          ((Assignment.applyRestrictTerms (underArguments K sigma)
              baseFM value).symm.trans
            (leftTransport.symm.trans
              (congrArg (fun a => m.apply a) labels)))
          (Saturated.retype restrictionCast
            (interpretation value baseEM)) :=
      congrArg _ (interpretation_congr transportedRestriction value)
    _ = Saturated.retype
          (restrictionCast.trans
            ((Assignment.applyRestrictTerms (underArguments K sigma)
              baseFM value).symm.trans
            (leftTransport.symm.trans
              (congrArg (fun a => m.apply a) labels))))
          (interpretation value baseEM) :=
      Saturated.retype_trans _ _ _
    _ = Saturated.retype rightTransport.symm
          (interpretation value baseEM) := by
      apply Saturated.retype_proofIrrel

theorem Assignment.replacementParameter_renamePredicates
    {T Q H G K} {k : History S N Q H} {J : List (Ty S.arity)}
    (e : Assignment k T G) (f : Assignment k (K :: T) G)
    (arguments : (f.arguments J).restrictPredicates
      (fun i => .there i) = e.arguments J)
    (value : Formula S N T (J ++ G)) :
    (f.replacementParameter (value.rename (fun i => .there i))).Same
      (e.replacementParameter value) := by
  let baseF := f.arguments J
  let baseE := e.arguments J
  have labels : baseF.apply (value.rename (fun i => .there i)) =
      baseE.apply value := by
    rw [Assignment.applyRestrictPredicates, arguments]
  refine { labels := labels, candidates := ?_ }
  intro R L l m
  let baseFM := baseF.transport m
  let baseEM := baseE.transport m
  have transportRestriction : baseFM.restrictPredicates (fun i => .there i) =
      (baseF.restrictPredicates (fun i => .there i)).transport m := by
    apply Assignment.ext
    . intro A v
      rfl
    . intro K1 i
      rfl
  let transportedRestriction : baseFM.restrictPredicates
      (fun i => .there i) = baseEM := by
    calc
      baseFM.restrictPredicates (fun i => .there i) =
          (baseF.restrictPredicates (fun i => .there i)).transport m :=
        transportRestriction
      _ = (e.arguments J).transport m := by rw [arguments]
  let leftTransport : m.apply (baseF.apply
      (value.rename (fun i => .there i))) =
      baseFM.apply (value.rename (fun i => .there i)) :=
    Assignment.applyTransport m baseF (value.rename (fun i => .there i))
  let rightTransport : m.apply (baseE.apply value) = baseEM.apply value :=
    Assignment.applyTransport m baseE value
  let renamed := interpretation_rename value (fun i => .there i) baseFM
  let restrictionCast : baseEM.apply value =
      (baseFM.restrictPredicates (fun i => .there i)).apply value :=
    congrArg (fun assignment => assignment.apply value) transportedRestriction.symm
  change Saturated.retype (congrArg (fun a => m.apply a) labels)
      (Saturated.retype leftTransport.symm
        (interpretation (value.rename (fun i => .there i)) baseFM)) =
    Saturated.retype rightTransport.symm (interpretation value baseEM)
  calc
    Saturated.retype (congrArg (fun a => m.apply a) labels)
        (Saturated.retype leftTransport.symm
          (interpretation (value.rename (fun i => .there i)) baseFM)) =
        Saturated.retype
          (leftTransport.symm.trans
            (congrArg (fun a => m.apply a) labels))
          (interpretation (value.rename (fun i => .there i)) baseFM) :=
      Saturated.retype_trans leftTransport.symm _ _
    _ = Saturated.retype
          (leftTransport.symm.trans
            (congrArg (fun a => m.apply a) labels))
          (Saturated.retype
            (Assignment.applyRestrictPredicates (fun i => .there i)
              baseFM value).symm
            (interpretation value (baseFM.restrictPredicates
              (fun i => .there i)))) := by
      exact congrArg _ renamed
    _ = Saturated.retype
          ((Assignment.applyRestrictPredicates (fun i => .there i)
              baseFM value).symm.trans
            (leftTransport.symm.trans
              (congrArg (fun a => m.apply a) labels)))
          (interpretation value
            (baseFM.restrictPredicates (fun i => .there i))) :=
      Saturated.retype_trans _ _ _
    _ = Saturated.retype
          ((Assignment.applyRestrictPredicates (fun i => .there i)
              baseFM value).symm.trans
            (leftTransport.symm.trans
              (congrArg (fun a => m.apply a) labels)))
          (Saturated.retype restrictionCast
            (interpretation value baseEM)) :=
      congrArg _ (interpretation_congr transportedRestriction value)
    _ = Saturated.retype
          (restrictionCast.trans
            ((Assignment.applyRestrictPredicates (fun i => .there i)
              baseFM value).symm.trans
            (leftTransport.symm.trans
              (congrArg (fun a => m.apply a) labels))))
          (interpretation value baseEM) :=
      Saturated.retype_trans _ _ _
    _ = Saturated.retype rightTransport.symm
          (interpretation value baseEM) := by
      apply Saturated.retype_proofIrrel

theorem Assignment.replacementParameter_transport
    {T Q H G R J} {k : History S N Q H} {l : History S N R J}
    {K : List (Ty S.arity)} (e : Assignment k T G)
    (value : Formula S N T (K ++ G)) (m : WorldMap k l) :
    ((e.replacementParameter value).transport m).Same
      ((e.transport m).replacementParameter value) := by
  let original := e.replacementParameter value
  let transported := original.transport m
  let rightParameter := (e.transport m).replacementParameter value
  let base := e.arguments K
  let mapped := m.liftArguments K
  let transportedBase := (e.transport m).arguments K
  have argumentsSame : transportedBase.Same (base.transport mapped) :=
    Assignment.argumentsTransport m e K
  have labelPath : mapped.apply (base.apply value) =
      (base.transport mapped).apply value :=
    Assignment.applyTransport mapped base value
  let labels : transported.label = rightParameter.label :=
    labelPath.trans (argumentsSame.apply value).symm
  refine { labels := labels, candidates := ?_ }
  intro T0 L target qmap
  let r := mapped.compose qmap
  let leftAssignment := base.transport r
  let rightAssignment := transportedBase.transport qmap
  let middleAssignment := (base.transport mapped).transport qmap
  have leftD : middleAssignment.Same leftAssignment :=
    Assignment.transport_transport_same base mapped qmap
  have rightD : rightAssignment.Same middleAssignment :=
    Assignment.sameTransport argumentsSame
      (WorldMap.SameSubstitution.refl qmap)
  have sameAssignments : leftAssignment.Same rightAssignment :=
    Assignment.sameSymm (Assignment.sameTrans rightD leftD)
  have interpreted := interpretation_same sameAssignments value
  let leftOuter : qmap.apply transported.label =
      r.apply original.label :=
    WorldMap.applyComposition mapped qmap original.label
  let leftTransport : r.apply original.label =
      leftAssignment.apply value :=
    Assignment.applyTransport r base value
  let rightTransport : qmap.apply rightParameter.label =
      rightAssignment.apply value :=
    Assignment.applyTransport qmap transportedBase value
  let outerCast := congrArg (fun a => qmap.apply a) labels
  change Saturated.retype outerCast
      (Saturated.retype leftOuter.symm
        (Saturated.retype leftTransport.symm
          (interpretation value leftAssignment))) =
    Saturated.retype rightTransport.symm
      (interpretation value rightAssignment)
  rw [interpreted]
  let combine := (((sameAssignments.apply value).symm.trans
    leftTransport.symm).trans leftOuter.symm).trans outerCast
  have collapsed : Saturated.retype outerCast
      (Saturated.retype leftOuter.symm
        (Saturated.retype leftTransport.symm
          (Saturated.retype (sameAssignments.apply value).symm
            (interpretation value rightAssignment)))) =
      Saturated.retype combine (interpretation value rightAssignment) := by
    rw [Saturated.retype_trans (sameAssignments.apply value).symm leftTransport.symm]
    rw [Saturated.retype_trans
      ((sameAssignments.apply value).symm.trans leftTransport.symm) leftOuter.symm]
    rw [Saturated.retype_trans
      (((sameAssignments.apply value).symm.trans leftTransport.symm).trans leftOuter.symm)
      outerCast]
  rw [collapsed]

theorem Assignment.argumentsRestrictTerms
    {P Q H D G} {k : History S N Q H}
    (e : Assignment k P G) (sigma : Substitution S D G)
    (K : List (Ty S.arity)) :
    (e.arguments K).restrictTerms (underArguments K sigma) =
      (e.restrictTerms sigma).arguments K := by
  apply Assignment.ext
  . intro A v
    have terms := underComposition K sigma e.terms
    exact congrArg (fun substitution
      : Substitution S (K ++ D) (K ++ H) => substitution v) terms
  . intro J i
    rfl

theorem Assignment.freshWeaken
    {P Q H G} {k : History S N Q H} (e : Assignment k P G)
    {s : Ty S.arity} (allowed : List.Mem s N) :
    (e.fresh s allowed).restrictTerms (weakeningSubstitution s) =
      e.transport (WorldMap.dropFresh k s allowed) := by
  apply Assignment.ext
  . intro A v
    exact congrArg (fun substitution
      : Substitution S G (s :: H) => substitution v)
        (weakenLift s e.terms)
  . intro K i
    rfl

theorem Assignment.argumentsFresh
    {P Q H G} {k : History S N Q H} (e : Assignment k P G)
    {s : Ty S.arity} (allowed : List.Mem s N)
    (K : List (Ty S.arity)) :
    ((e.fresh s allowed).arguments K).restrictTerms
        (underArguments K (weakeningSubstitution s)) =
      (e.transport (WorldMap.dropFresh k s allowed)).arguments K := by
  rw [Assignment.argumentsRestrictTerms]
  exact congrArg (fun assignment : Assignment (History.fresh s allowed k) P G =>
    assignment.arguments K) (Assignment.freshWeaken e allowed)

theorem Assignment.argumentsPredicate
    {P Q H G} {k : History S N Q H} {K : List (Ty S.arity)}
    (e : Assignment k P G) (p : Parameter k K)
    (J : List (Ty S.arity)) :
    ((e.predicate p).arguments J).restrictPredicates (fun i => .there i) =
      e.arguments J := by
  apply Assignment.ext
  . intro A v
    rfl
  . intro L i
    rfl

theorem Parameter.transport_drop_open
    {Q H} {k : History S N Q H} {K : List (Ty S.arity)}
    (p : Parameter k K) :
    (p.transport
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap
        k K)).label.openArguments (formalArguments K H) = p.label := by
  let h0 := History.arguments K k
  let drop := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap
    k K
  let arg := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
    (S := S) (N := N) h0 K (formalArguments K H)
  let dropped : Action.ofMap drop =
      Action.dropArguments k K := by
    apply Action.ext
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsTerms k K
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsPredicates k K
  let arguments : Action.ofMap arg =
      Action.arguments h0 (formalArguments K H) := by
    apply Action.ext
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms
        h0 K (formalArguments K H)
    . exact Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapPredicates
        h0 K (formalArguments K H)
  have maps : ((drop.liftArguments K).compose arg).SameSubstitution
      (WorldMap.identity h0) := by
    apply WorldMap.sameSubstitution_of_action
    calc
      Action.ofMap ((drop.liftArguments K).compose arg) =
          (Action.ofMap (drop.liftArguments K)).compose (Action.ofMap arg) := rfl
      _ = ((Action.ofMap drop).liftArguments K).compose (Action.ofMap arg) :=
        congrArg (fun action => action.compose (Action.ofMap arg))
          (Action.ofMap_liftArguments drop K)
      _ = ((Action.dropArguments k K).liftArguments K).compose
            (Action.arguments h0 (formalArguments K H)) := by
        rw [dropped, arguments]
      _ = Action.identity h0 := Action.liftDropOpen (h := k) (K := K)
      _ = Action.ofMap (WorldMap.identity h0) := rfl
  have sameLabel : ((drop.liftArguments K).compose arg).apply p.label =
      p.label :=
    (maps.apply p.label).trans (WorldMap.applyIdentityFormula p.label)
  change (((drop.liftArguments K).apply p.label).openArguments
    (formalArguments K H)) = p.label
  calc
    ((drop.liftArguments K).apply p.label).openArguments
        (formalArguments K H) =
        arg.apply ((drop.liftArguments K).apply p.label) := by
      exact (argumentMapApply (h := h0) (K := K)
        (args := formalArguments K H)
        (a := (drop.liftArguments K).apply p.label)).symm
    _ = ((drop.liftArguments K).compose arg).apply p.label :=
      WorldMap.applyComposition (drop.liftArguments K) arg p.label
    _ = p.label := sameLabel

def Assignment.replacement {P T Q H G} {k : History S N Q H}
    (e : Assignment k T G) (r : Replacement S N P T G) : Assignment k P G where
  terms := e.terms
  values i := e.replacementParameter (r i)

theorem Assignment.replacementTerm
    {P T Q H G} {k : History S N Q H} {s : Ty S.arity}
    (r : Replacement S N P T G) (e : Assignment k T G)
    (t : Term S H s) :
    ((e.term t).replacement (r.mapTerms (weakeningSubstitution s))).Same
      ((e.replacement r).term t) where
  terms := rfl
  values i := by
    exact Assignment.replacementParameter_substitute e (e.term t)
      (weakeningSubstitution s) (Assignment.argumentsTerm e t _) (r i)

theorem Assignment.replacementFresh
    {P T Q H G} {k : History S N Q H} {s : Ty S.arity}
    (allowed : List.Mem s N) (r : Replacement S N P T G)
    (e : Assignment k T G) :
    ((e.fresh s allowed).replacement
      (r.mapTerms (weakeningSubstitution s))).Same
      ((e.replacement r).fresh s allowed) where
  terms := rfl
  values i := by
    let transformed := e.transport (WorldMap.dropFresh k s allowed)
    let direct := transformed.replacementParameter (r i)
    let localParameter := (e.fresh s allowed).replacementParameter
      ((r i).substitute (underArguments _ (weakeningSubstitution s)))
    have localSame : localParameter.Same direct :=
      Assignment.replacementParameter_substitute transformed
        (e.fresh s allowed) (weakeningSubstitution s)
        (Assignment.argumentsFresh e allowed _) (r i)
    have transported := Assignment.replacementParameter_transport e (r i)
      (WorldMap.dropFresh k s allowed)
    exact localSame.trans transported.symm

theorem Assignment.applyReplacement {P T Q H G} {k : History S N Q H}
    (r : Replacement S N P T G) (e : Assignment k T G) (a : Formula S N P G) :
    e.apply (a.replace r) = (e.replacement r).apply a := by
  unfold Assignment.apply Assignment.replacement
  rw [Formula.replaceSubstitute, Formula.replaceComposition]
  change (a.substitute e.terms).replace
      (Replacement.bind (r.mapTerms e.terms) e.predicates) =
    (a.substitute e.terms).replace (e.replacement r).predicates
  let combine : Replacement S N P Q H -> Formula S N Q H :=
    fun replacement => (a.substitute e.terms).replace replacement
  have replacements : @Eq (Replacement S N P Q H)
      (Replacement.bind (r.mapTerms e.terms) e.predicates)
      (e.replacement r).predicates := by
    apply Assignment.replacementExt
    intro K i
    change ((r i).substitute (underArguments K e.terms)).replace
        (Replacement.mapTerms e.predicates (captureArguments K H)) =
      ((r i).substitute (underArguments K e.terms)).replace
        (e.arguments K).predicates
    let inner : Replacement S N T Q (K ++ H) -> Formula S N Q (K ++ H) :=
      fun replacement =>
        ((r i).substitute (underArguments K e.terms)).replace replacement
    have argumentPredicates : @Eq (Replacement S N T Q (K ++ H))
        (Replacement.mapTerms e.predicates (captureArguments K H))
        (e.arguments K).predicates :=
      Assignment.replacementExt (fun J j =>
        (Assignment.predicatesArguments K e j).symm)
    exact congrArg inner argumentPredicates
  exact congrArg combine replacements

theorem Assignment.replacementParameter_formalLabel
    {T Q H G} {k : History S N Q H} {K : List (Ty S.arity)}
    (f : Assignment k (K :: T) G) :
    let value : Formula S N (K :: T) (K ++ G) :=
      .pred .here (formalArguments K G)
    (f.replacementParameter value).label = (f.values .here).label := by
  dsimp only [Assignment.replacementParameter, Assignment.arguments,
    Assignment.apply]
  rw [Formula.substitute, Formula.replace, composeFormalUnder f.terms]
  change ((f.values .here).transport
    (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap
      k K)).label.openArguments (formalArguments K H) = (f.values .here).label
  exact Parameter.transport_drop_open (f.values .here)

theorem Assignment.replacementParameter_formal
    {T Q H G} {k : History S N Q H} {K : List (Ty S.arity)}
    (f : Assignment k (K :: T) G) :
    let value : Formula S N (K :: T) (K ++ G) :=
      .pred .here (formalArguments K G)
    (f.replacementParameter value).Same (f.values .here) := by
  let value : Formula S N (K :: T) (K ++ G) :=
    .pred .here (formalArguments K G)
  let p := f.values .here
  let base := f.arguments K
  let parameter := f.replacementParameter value
  have labels : parameter.label = p.label :=
    Assignment.replacementParameter_formalLabel f
  refine { labels := labels, candidates := ?_ }
  intro R J l m
  let drop :=
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.dropArgumentsMap k K
  let p1 := p.transport drop
  let p2 := p1.transport m
  let baseM := base.transport m
  let argsExpression : Substitution S K J :=
    composeSubstitution (formalArguments K G) baseM.terms
  let arg := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
    l K argsExpression
  let expectedArgs : Substitution S K J :=
    composeSubstitution (formalArguments K H) m.terms
  have argsEq : @Eq (Substitution S K J) argsExpression expectedArgs := by
    funext A v
    dsimp only [argsExpression, expectedArgs, baseM, base, Assignment.arguments,
      Assignment.transport]
    let reassociated : @Eq (Substitution S K J)
        (composeSubstitution (formalArguments K G)
          (composeSubstitution (underArguments K f.terms) m.terms))
        (composeSubstitution
          (composeSubstitution (formalArguments K G)
            (underArguments K f.terms)) m.terms) :=
      (Logic.HigherOrder.Nominal.Inductive.Positive.argsComposition
        (formalArguments K G) (underArguments K f.terms) m.terms).symm
    have evaluated := reassociated.trans (by rw [composeFormalUnder f.terms])
    exact congrArg (fun substitution : Substitution S K J => substitution v)
      evaluated
  have mapsSame :
      ((drop.liftArguments K).compose
        ((m.liftArguments K).compose arg)).SameSubstitution m := by
    have direct := WorldMap.drop_lift_lift_argument_same (K := K) m
    change ((drop.liftArguments K).compose
      ((m.liftArguments K).compose
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
          l K expectedArgs))).SameSubstitution m at direct
    change ((drop.liftArguments K).compose
      ((m.liftArguments K).compose
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
          l K argsExpression))).SameSubstitution m
    rw [argsEq]
    exact direct
  have transported : p2.candidateAt l arg =
      Saturated.retype
        ((WorldMap.applyComposition (m.liftArguments K) arg p1.label).trans
          ((WorldMap.applyComposition (drop.liftArguments K)
            ((m.liftArguments K).compose arg) p.label).trans
              (mapsSame.apply p.label))).symm
        (p.candidateAt l m) := by
    exact Parameter.transport_drop_transport_candidate p m arg mapsSame
  let transportCast : m.apply parameter.label = baseM.apply value :=
    Assignment.applyTransport m base value
  let argumentCast : arg.apply p2.label = baseM.apply value :=
    argumentMapApply (h := l) (K := K) (args := argsExpression)
      (a := p2.label)
  have candidate : parameter.candidateAt l m =
      Saturated.retype transportCast.symm
        (Saturated.retype argumentCast
          (Saturated.retype
            ((WorldMap.applyComposition (m.liftArguments K) arg p1.label).trans
              ((WorldMap.applyComposition (drop.liftArguments K)
                ((m.liftArguments K).compose arg) p.label).trans
                  (mapsSame.apply p.label))).symm
            (p.candidateAt l m))) := by
    change Saturated.retype transportCast.symm
        (interpretation value baseM) = _
    rw [interpretation_pred]
    change Saturated.retype transportCast.symm
      (Saturated.retype argumentCast (p2.candidateAt l arg)) = _
    rw [transported]
    rfl
  let pToParameter : m.apply p.label = m.apply parameter.label := by
    let shifted := (m.liftArguments K).compose arg
    let combined := (drop.liftArguments K).compose shifted
    exact (mapsSame.apply p.label).symm.trans
      ((WorldMap.applyComposition (drop.liftArguments K) shifted p.label).symm.trans
        ((WorldMap.applyComposition (m.liftArguments K) arg p1.label).symm.trans
          (argumentCast.trans transportCast.symm)))
  have candidateCast : parameter.candidateAt l m =
      Saturated.retype pToParameter (p.candidateAt l m) := by
    rw [candidate]
    let inner := (WorldMap.applyComposition (m.liftArguments K) arg p1.label).trans
      ((WorldMap.applyComposition (drop.liftArguments K)
        ((m.liftArguments K).compose arg) p.label).trans
          (mapsSame.apply p.label))
    calc
      Saturated.retype transportCast.symm
          (Saturated.retype argumentCast
            (Saturated.retype inner.symm (p.candidateAt l m))) =
          Saturated.retype transportCast.symm
            (Saturated.retype (inner.symm.trans argumentCast)
              (p.candidateAt l m)) :=
        congrArg (Saturated.retype transportCast.symm)
          (Saturated.retype_trans inner.symm argumentCast _)
      _ = Saturated.retype
            ((inner.symm.trans argumentCast).trans transportCast.symm)
            (p.candidateAt l m) :=
        Saturated.retype_trans (inner.symm.trans argumentCast)
          transportCast.symm _
      _ = Saturated.retype pToParameter (p.candidateAt l m) := by
        rfl
  rw [candidateCast]
  let outer := congrArg (fun a => m.apply a) labels
  rw [Saturated.retype_trans pToParameter outer]
  exact (Saturated.retype_proofIrrel (pToParameter.trans outer) rfl
    (p.candidateAt l m)).trans rfl

theorem Assignment.replacementPredicate
    {P T Q H G} {k : History S N Q H} {K : List (Ty S.arity)}
    (r : Replacement S N P T G) (e : Assignment k T G)
    (p : Parameter k K) :
    ((e.predicate p).replacement (r.lift K)).Same
      ((e.replacement r).predicate p) where
  terms := rfl
  values i := by
    cases i with
    | here =>
      exact Assignment.replacementParameter_formal (e.predicate p)
    | there j =>
      exact Assignment.replacementParameter_renamePredicates
        e (e.predicate p) (Assignment.argumentsPredicate e p _) (r j)

theorem Assignment.replacementTransport
    {P T Q H G R J} {k : History S N Q H} {l : History S N R J}
    (r : Replacement S N P T G) (e : Assignment k T G)
    (m : WorldMap k l) :
    ((e.replacement r).transport m).Same ((e.transport m).replacement r) where
  terms := rfl
  values i := by
    exact Assignment.replacementParameter_transport e (r i) m

theorem Assignment.replacementEigenTerm
    {P T Q H G} {k : History S N Q H} {s : Ty S.arity}
    (r : Replacement S N P T G) (e : Assignment k T G) :
    ((e.eigenTerm s).replacement (r.mapTerms (weakeningSubstitution s))).Same
      ((e.replacement r).eigenTerm s) := by
  let dropped := e.transport (WorldMap.dropOrdinary k s)
  have term := Assignment.replacementTerm r dropped (.var .here)
  have transported : ((e.replacement r).transport
      (WorldMap.dropOrdinary k s)).Same (dropped.replacement r) :=
    Assignment.replacementTransport r e (WorldMap.dropOrdinary k s)
  have mapped := Assignment.Same.term (Assignment.sameSymm transported)
    (.var .here)
  exact Assignment.sameTrans term mapped

theorem Assignment.argumentsFormal
    {T Q H G} {k : History S N Q H} {K : List (Ty S.arity)}
    (e : Assignment k T G) (J : List (Ty S.arity)) :
    ((e.formal K).arguments J).restrictPredicates (fun i => .there i) =
      (e.transport (WorldMap.dropPredicate k K)).arguments J := by
  apply Assignment.ext
  . intro A v
    change underArguments J e.terms v =
      underArguments J (composeSubstitution e.terms
        (Logic.HigherOrder.Quantified.identitySubstitution (S := S) H)) v
    rw [Logic.HigherOrder.Nominal.Inductive.Positive.argsIdentity e.terms]
  . intro L i
    rfl

theorem Assignment.replacementFormal
    {P T Q H G} {k : History S N Q H} {K : List (Ty S.arity)}
    (r : Replacement S N P T G) (e : Assignment k T G) :
    ((e.formal K).replacement (r.lift K)).Same
      ((e.replacement r).formal K) where
  terms := rfl
  values i := by
    cases i with
    | here =>
      exact Assignment.replacementParameter_formal (e.formal K)
    | there j =>
      let transformed := e.transport (WorldMap.dropPredicate k K)
      have renamed := Assignment.replacementParameter_renamePredicates
        transformed (e.formal K) (Assignment.argumentsFormal e _) (r j)
      have transported := Assignment.replacementParameter_transport e (r j)
        (WorldMap.dropPredicate k K)
      exact renamed.trans transported.symm

theorem fixedInterpretation_replacement
    {P G T Q H} {k : History S N Q H}
    (f : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G)
    (r : Replacement S N P T G) (e : Assignment k T G) :
    fixedInterpretation e f =
      Saturated.retype
        (Assignment.applyReplacement r e (.fixed f)).symm
        (fixedInterpretation (e.replacement r) f) := by
  let eq := Assignment.applyReplacement r e (.fixed f)
  cases f with
  | one | top | zero =>
    dsimp only [fixedInterpretation]
    exact (Saturated.retype_proofIrrel eq.symm rfl _).trans (by cases rfl; rfl)
  | equal t u =>
    dsimp only [fixedInterpretation]
    let fLeft : Equational.Fact S N H := .equal (subst e.terms t) (subst e.terms u)
    let fRight : Equational.Fact S N H :=
      .equal (subst (e.replacement r).terms t) (subst (e.replacement r).terms u)
    change Candidates.factCandidate (h := k) (f := fLeft) =
      Saturated.retype eq.symm (Candidates.factCandidate (h := k) (f := fRight))
    have factEq : Formula.fact (P := Q) fLeft = Formula.fact (P := Q) fRight := rfl
    have castEq : eq = factEq := Subsingleton.elim _ _
    rw [castEq]
    exact (Saturated.retype_factCandidate factEq.symm).symm
  | fresh s allowed name value =>
    dsimp only [fixedInterpretation]
    let fLeft : Equational.Fact S N H :=
      .fresh allowed (subst e.terms name) (subst e.terms value)
    let fRight : Equational.Fact S N H :=
      .fresh allowed (subst (e.replacement r).terms name)
        (subst (e.replacement r).terms value)
    change Candidates.factCandidate (h := k) (f := fLeft) =
      Saturated.retype eq.symm (Candidates.factCandidate (h := k) (f := fRight))
    have factEq : Formula.fact (P := Q) fLeft = Formula.fact (P := Q) fRight := rfl
    have castEq : eq = factEq := Subsingleton.elim _ _
    rw [castEq]
    exact (Saturated.retype_factCandidate factEq.symm).symm
  | _ =>
    exact Saturated.cutFree_eq_retype eq

theorem interpretation_replace
    {P G T Q H} {k : History S N Q H}
    (a : Formula S N P G) (r : Replacement S N P T G)
    (e : Assignment k T G) :
    interpretation (a.replace r) e =
      Saturated.retype (Assignment.applyReplacement r e a).symm
        (interpretation a (e.replacement r)) := by
  induction a generalizing T Q H with
  | fixed f =>
    simp only [Formula.replace, interpretation_fixed]
    exact fixedInterpretation_replacement f r e
  | pred i args =>
    rename_i P0 G0 Kp
    simp only [Formula.replace]
    let sigma : Substitution S (Kp ++ G0) G0 := appendSubstitution args
      (Logic.HigherOrder.Quantified.identitySubstitution (S := S) G0)
    let restricted := e.restrictTerms sigma
    let m := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
      (S := S) (N := N) k Kp (composeSubstitution args e.terms)
    let base := e.arguments Kp
    let baseM := base.transport m
    let p := e.replacementParameter (r i)
    let restrictCast := Assignment.applyRestrictTerms sigma e (r i)
    let assignmentSame := Assignment.restrictTermsArguments e Kp args
    let transportCast := Assignment.applyTransport m base (r i)
    let argumentCast : m.apply p.label =
        (e.replacement r).apply (.pred i args) :=
      argumentMapApply (h := k) (K := Kp)
        (args := composeSubstitution args e.terms) (a := p.label)
    let replacementCast := Assignment.applyReplacement r e (.pred i args)
    let labelMove : m.apply p.label = m.apply (base.apply (r i)) := rfl
    let candidateBase := Saturated.retype labelMove (p.candidateAt k m)
    have candidateBaseDefinition : candidateBase =
        Saturated.retype transportCast.symm
          (interpretation (r i) baseM) := rfl
    have candidateCast : interpretation (r i) baseM =
        Saturated.retype transportCast candidateBase := by
      rw [candidateBaseDefinition]
      exact (Saturated.retype_apply_symm transportCast
        (interpretation (r i) baseM)).symm
    have direct : interpretation ((r i).openArguments args) e =
        Saturated.retype replacementCast.symm
          (Saturated.retype argumentCast (p.candidateAt k m)) := by
      refine (interpretation_substitute (r i) sigma e).trans ?_
      rw [interpretation_same assignmentSame (r i)]
      rw [Saturated.retype_trans (assignmentSame.apply (r i)).symm
        restrictCast.symm]
      rw [candidateCast]
      rw [Saturated.retype_trans transportCast
        ((assignmentSame.apply (r i)).symm.trans restrictCast.symm)]
      change Saturated.retype
          ((transportCast.trans
            ((assignmentSame.apply (r i)).symm.trans restrictCast.symm)))
          candidateBase =
        Saturated.retype replacementCast.symm
          (Saturated.retype argumentCast (p.candidateAt k m))
      change Saturated.retype
          ((transportCast.trans
            ((assignmentSame.apply (r i)).symm.trans restrictCast.symm)))
          (Saturated.retype labelMove (p.candidateAt k m)) = _
      rw [Saturated.retype_trans labelMove
        (transportCast.trans
          ((assignmentSame.apply (r i)).symm.trans restrictCast.symm))]
      have casts : labelMove.trans
            (transportCast.trans
              ((assignmentSame.apply (r i)).symm.trans restrictCast.symm)) =
          argumentCast.trans replacementCast.symm := Subsingleton.elim _ _
      rw [casts]
      rw [Saturated.retype_trans argumentCast replacementCast.symm]
      rfl
    rw [interpretation_pred i args (e.replacement r)]
    exact direct
  | tensor a b iha ihb =>
    change interpretation (.tensor (a.replace r) (b.replace r)) e =
      Saturated.retype (Assignment.applyReplacement r e (.tensor a b)).symm
        (interpretation (.tensor a b) (e.replacement r))
    rw [interpretation_tensor, interpretation_tensor]
    let one := (Assignment.applyReplacement r e a).symm
    let two := (Assignment.applyReplacement r e b).symm
    change Candidates.tensor (interpretation (a.replace r) e)
        (interpretation (b.replace r) e) =
      Saturated.retype (pairCongr Formula.tensor one two)
        (Candidates.tensor (interpretation a (e.replacement r))
          (interpretation b (e.replacement r)))
    rw [Saturated.retype_tensor, iha r e, ihb r e]
  | lolli a b iha ihb =>
    change interpretation (.lolli (a.replace r) (b.replace r)) e =
      Saturated.retype (Assignment.applyReplacement r e (.lolli a b)).symm
        (interpretation (.lolli a b) (e.replacement r))
    rw [interpretation_lolli, interpretation_lolli]
    let one := (Assignment.applyReplacement r e a).symm
    let two := (Assignment.applyReplacement r e b).symm
    change Candidates.implication (interpretation (a.replace r) e)
        (interpretation (b.replace r) e) =
      Saturated.retype (pairCongr Formula.lolli one two)
        (Candidates.implication (interpretation a (e.replacement r))
          (interpretation b (e.replacement r)))
    rw [Saturated.retype_lolli, iha r e, ihb r e]
  | conj a b iha ihb =>
    change interpretation (.conj (a.replace r) (b.replace r)) e =
      Saturated.retype (Assignment.applyReplacement r e (.conj a b)).symm
        (interpretation (.conj a b) (e.replacement r))
    rw [interpretation_conj, interpretation_conj]
    let one := (Assignment.applyReplacement r e a).symm
    let two := (Assignment.applyReplacement r e b).symm
    change Candidates.conjunction (interpretation (a.replace r) e)
        (interpretation (b.replace r) e) =
      Saturated.retype (pairCongr Formula.conj one two)
        (Candidates.conjunction (interpretation a (e.replacement r))
          (interpretation b (e.replacement r)))
    rw [Saturated.retype_conj, iha r e, ihb r e]
  | plus a b iha ihb =>
    change interpretation (.plus (a.replace r) (b.replace r)) e =
      Saturated.retype (Assignment.applyReplacement r e (.plus a b)).symm
        (interpretation (.plus a b) (e.replacement r))
    rw [interpretation_plus, interpretation_plus]
    let one := (Assignment.applyReplacement r e a).symm
    let two := (Assignment.applyReplacement r e b).symm
    change Candidates.disjunction (interpretation (a.replace r) e)
        (interpretation (b.replace r) e) =
      Saturated.retype (pairCongr Formula.plus one two)
        (Candidates.disjunction (interpretation a (e.replacement r))
          (interpretation b (e.replacement r)))
    rw [Saturated.retype_plus, iha r e, ihb r e]
  | bang a iha =>
    change interpretation (.bang (a.replace r)) e =
      Saturated.retype (Assignment.applyReplacement r e (.bang a)).symm
        (interpretation (.bang a) (e.replacement r))
    rw [interpretation_bang, interpretation_bang]
    let one := (Assignment.applyReplacement r e a).symm
    change Candidates.exponential (interpretation (a.replace r) e) =
      Saturated.retype (congrArg Formula.bang one)
        (Candidates.exponential (interpretation a (e.replacement r)))
    rw [Saturated.retype_bang, iha r e]
  | all s a iha =>
    rename_i P0 G0
    let mapped : Replacement S N P0 T (s :: G0) :=
      r.mapTerms (weakeningSubstitution s)
    let left := e.eigenTerm s
    let right := (e.replacement r).eigenTerm s
    let outer := Assignment.applyReplacement r e (.all s a)
    change interpretation (.all s (a.replace mapped)) e =
      Saturated.retype outer.symm
        (interpretation (.all s a) (e.replacement r))
    rw [interpretation_all, interpretation_all]
    let rightAssignment := e.replacement r
    let replaceApply : e.apply (Formula.replace r (.all s a)) =
        e.apply (.all s (a.replace mapped)) := rfl
    let leftWhole := Assignment.applyAllTerm (s := s) e (a.replace mapped)
    let rightWhole := Assignment.applyAllTerm (s := s) rightAssignment a
    let castLeft := e.applyEigenTerm (s := s) (a.replace mapped)
    let castRight := rightAssignment.applyEigenTerm (s := s) a
    let directCast := rightWhole.symm.trans
      (outer.symm.trans replaceApply)
    change Saturated.retype leftWhole.symm
        (Candidates.universal
          (Saturated.retype castLeft
            (interpretation (a.replace mapped) left))) =
      Saturated.retype directCast
        (Candidates.universal
          (Saturated.retype castRight (interpretation a right)))
    let wholeOuter := rightWhole.symm.trans
      (outer.symm.trans (replaceApply.trans leftWhole))
    dsimp only [Assignment.termBody] at castLeft castRight
    have bodyEquality : Candidates.universal
          (Saturated.retype castLeft
            (interpretation (a.replace mapped) left)) =
        Saturated.retype wholeOuter
          (Candidates.universal
            (Saturated.retype castRight (interpretation a right))) := by
      rw [Saturated.retype_universal wholeOuter]
      apply congrArg Candidates.universal
      let bodyRev := allEqualInjective wholeOuter
      dsimp only [Assignment.termBody] at bodyRev
      let binderSame := Assignment.replacementEigenTerm r e (s := s)
      let replCast := Assignment.applyReplacement mapped left a
      let recordCast := (binderSame.apply a).symm.trans replCast.symm
      have recursive : interpretation (a.replace mapped) left =
          Saturated.retype recordCast (interpretation a right) := by
        calc
          interpretation (a.replace mapped) left =
              Saturated.retype replCast.symm
                (interpretation a (left.replacement mapped)) :=
            iha mapped left
          _ = Saturated.retype replCast.symm
                (Saturated.retype (binderSame.apply a).symm
                  (interpretation a right)) := by
            rw [interpretation_same binderSame a]
          _ = Saturated.retype recordCast (interpretation a right) :=
            Saturated.retype_trans (binderSame.apply a).symm
              replCast.symm _
      rw [recursive]
      rw [Saturated.retype_trans recordCast castLeft]
      calc
        Saturated.retype (recordCast.trans castLeft)
            (interpretation a right) =
            Saturated.retype (castRight.trans bodyRev)
              (interpretation a right) :=
          Saturated.retype_proofIrrel _ _ _
        _ = Saturated.retype bodyRev
              (Saturated.retype castRight
                (interpretation a right)) :=
          (Saturated.retype_trans castRight bodyRev _).symm
    calc
      Saturated.retype leftWhole.symm
          (Candidates.universal
            (Saturated.retype castLeft
              (interpretation (a.replace mapped) left))) =
          Saturated.retype leftWhole.symm
            (Saturated.retype wholeOuter
              (Candidates.universal
                (Saturated.retype castRight
                  (interpretation a right)))) :=
        congrArg (Saturated.retype leftWhole.symm) bodyEquality
      _ = Saturated.retype (wholeOuter.trans leftWhole.symm)
            (Candidates.universal
              (Saturated.retype castRight (interpretation a right))) :=
        Saturated.retype_trans wholeOuter leftWhole.symm _
      _ = Saturated.retype directCast
            (Candidates.universal
              (Saturated.retype castRight (interpretation a right))) :=
        Saturated.retype_proofIrrel _ _ _
  | ex s a iha =>
    rename_i P0 G0
    let mapped : Replacement S N P0 T (s :: G0) :=
      r.mapTerms (weakeningSubstitution s)
    let rightAssignment := e.replacement r
    let outer := Assignment.applyReplacement r e (.ex s a)
    change interpretation (.ex s (a.replace mapped)) e =
      Saturated.retype outer.symm
        (interpretation (.ex s a) rightAssignment)
    rw [interpretation_ex, interpretation_ex]
    let replaceApply : e.apply (Formula.replace r (.ex s a)) =
        e.apply (.ex s (a.replace mapped)) := rfl
    let leftWhole := Assignment.applyExistsTerm (s := s) e (a.replace mapped)
    let rightWhole := Assignment.applyExistsTerm (s := s) rightAssignment a
    let castLeft : (t : Term S H s) ->
        (e.term t).apply (a.replace mapped) =
          (e.termBody (a.replace mapped)).instantiateTerm t :=
      fun t => e.applyTerm (s := s) (a.replace mapped) t
    let castRight : (t : Term S H s) ->
        (rightAssignment.term t).apply a =
          (rightAssignment.termBody a).instantiateTerm t :=
      fun t => rightAssignment.applyTerm (s := s) a t
    let directCast := rightWhole.symm.trans
      (outer.symm.trans replaceApply)
    change Saturated.retype leftWhole.symm
        (Candidates.existential fun t =>
          Saturated.retype (castLeft t)
            (interpretation (a.replace mapped) (e.term t))) =
      Saturated.retype directCast
        (Candidates.existential fun t =>
          Saturated.retype (castRight t)
            (interpretation a (rightAssignment.term t)))
    let wholeOuter := rightWhole.symm.trans
      (outer.symm.trans (replaceApply.trans leftWhole))
    dsimp only [Assignment.termBody] at castLeft castRight
    have bodyEquality : Candidates.existential (fun t =>
          Saturated.retype (castLeft t)
            (interpretation (a.replace mapped) (e.term t))) =
        Saturated.retype wholeOuter
          (Candidates.existential fun t =>
            Saturated.retype (castRight t)
              (interpretation a (rightAssignment.term t))) := by
      rw [Saturated.retype_existential wholeOuter]
      apply congrArg Candidates.existential
      funext t
      let bodyRev := exEqualInjective wholeOuter
      dsimp only [Assignment.termBody] at bodyRev
      let binderSame := Assignment.replacementTerm r e t
      let replCast := Assignment.applyReplacement mapped (e.term t) a
      let recordCast := (binderSame.apply a).symm.trans replCast.symm
      have recursive : interpretation (a.replace mapped) (e.term t) =
          Saturated.retype recordCast
            (interpretation a (rightAssignment.term t)) := by
        calc
          interpretation (a.replace mapped) (e.term t) =
              Saturated.retype replCast.symm
                (interpretation a
                  ((e.term t).replacement mapped)) :=
            iha mapped (e.term t)
          _ = Saturated.retype replCast.symm
                (Saturated.retype (binderSame.apply a).symm
                  (interpretation a (rightAssignment.term t))) := by
            rw [interpretation_same binderSame a]
          _ = Saturated.retype recordCast
                (interpretation a (rightAssignment.term t)) :=
            Saturated.retype_trans (binderSame.apply a).symm
              replCast.symm _
      rw [recursive]
      rw [Saturated.retype_trans recordCast (castLeft t)]
      calc
        Saturated.retype (recordCast.trans (castLeft t))
            (interpretation a (rightAssignment.term t)) =
            Saturated.retype
              ((castRight t).trans (instantiateTermEqual bodyRev t))
              (interpretation a (rightAssignment.term t)) :=
          Saturated.retype_proofIrrel _ _ _
        _ = Saturated.retype (instantiateTermEqual bodyRev t)
              (Saturated.retype (castRight t)
                (interpretation a (rightAssignment.term t))) :=
          (Saturated.retype_trans (castRight t)
            (instantiateTermEqual bodyRev t) _).symm
    calc
      Saturated.retype leftWhole.symm
          (Candidates.existential fun t =>
            Saturated.retype (castLeft t)
              (interpretation (a.replace mapped) (e.term t))) =
          Saturated.retype leftWhole.symm
            (Saturated.retype wholeOuter
              (Candidates.existential fun t =>
                Saturated.retype (castRight t)
                  (interpretation a (rightAssignment.term t)))) :=
        congrArg (Saturated.retype leftWhole.symm) bodyEquality
      _ = Saturated.retype (wholeOuter.trans leftWhole.symm)
            (Candidates.existential fun t =>
              Saturated.retype (castRight t)
                (interpretation a (rightAssignment.term t))) :=
        Saturated.retype_trans wholeOuter leftWhole.symm _
      _ = Saturated.retype directCast
            (Candidates.existential fun t =>
              Saturated.retype (castRight t)
                (interpretation a (rightAssignment.term t))) :=
        Saturated.retype_proofIrrel _ _ _
  | nabla s allowed a iha =>
    rename_i P0 G0
    let mapped : Replacement S N P0 T (s :: G0) :=
      r.mapTerms (weakeningSubstitution s)
    let rightAssignment := e.replacement r
    let outer := Assignment.applyReplacement r e (.nabla s allowed a)
    let replaceApply : e.apply (Formula.replace r (.nabla s allowed a)) =
        e.apply (.nabla s allowed (a.replace mapped)) := rfl
    change interpretation (.nabla s allowed (a.replace mapped)) e =
      Saturated.retype outer.symm
        (interpretation (.nabla s allowed a) rightAssignment)
    rw [interpretation_nabla, interpretation_nabla]
    let outerLeft := e.applyNabla (s := s) allowed (a.replace mapped)
    let outerRight := rightAssignment.applyNabla (s := s) allowed a
    change Saturated.retype outerLeft.symm
        (Candidates.block
          (interpretation (a.replace mapped) (e.fresh s allowed))) =
      Saturated.retype replaceApply
        (Saturated.retype outer.symm
          (Saturated.retype outerRight.symm
            (Candidates.block
              (interpretation a (rightAssignment.fresh s allowed)))))
    rw [Saturated.retype_trans outerRight.symm outer.symm]
    rw [Saturated.retype_trans
      (outerRight.symm.trans outer.symm) replaceApply]
    let freshSame := Assignment.replacementFresh allowed r e
    let replCast := Assignment.applyReplacement mapped (e.fresh s allowed) a
    let combinedCast := (freshSame.apply a).symm.trans replCast.symm
    have recursive :
        interpretation (a.replace mapped) (e.fresh s allowed) =
          Saturated.retype combinedCast
            (interpretation a (rightAssignment.fresh s allowed)) := by
      calc
        interpretation (a.replace mapped) (e.fresh s allowed) =
            Saturated.retype replCast.symm
              (interpretation a
                ((e.fresh s allowed).replacement mapped)) :=
          iha mapped (e.fresh s allowed)
        _ = Saturated.retype replCast.symm
              (Saturated.retype (freshSame.apply a).symm
                (interpretation a
                  (rightAssignment.fresh s allowed))) := by
          rw [interpretation_same freshSame a]
        _ = Saturated.retype combinedCast
              (interpretation a
                (rightAssignment.fresh s allowed)) :=
          Saturated.retype_trans (freshSame.apply a).symm replCast.symm _
    let innerEq := congrArg (Formula.nabla s allowed) combinedCast
    calc
      Saturated.retype outerLeft.symm
          (Candidates.block
            (interpretation (a.replace mapped) (e.fresh s allowed))) =
          Saturated.retype outerLeft.symm
            (Candidates.block
              (Saturated.retype combinedCast
                (interpretation a
                  (rightAssignment.fresh s allowed)))) :=
        congrArg (Saturated.retype outerLeft.symm)
          (congrArg Candidates.block recursive)
      _ = Saturated.retype outerLeft.symm
            (Saturated.retype innerEq
              (Candidates.block
                (interpretation a
                  (rightAssignment.fresh s allowed)))) := by
        rw [<- Saturated.retype_nabla combinedCast]
      _ = Saturated.retype (innerEq.trans outerLeft.symm)
            (Candidates.block
              (interpretation a
                (rightAssignment.fresh s allowed))) :=
        Saturated.retype_trans innerEq outerLeft.symm _
      _ = Saturated.retype
            ((outerRight.symm.trans outer.symm).trans replaceApply)
            (Candidates.block
              (interpretation a
                (rightAssignment.fresh s allowed))) :=
        Saturated.retype_proofIrrel _ _ _
  | allPred K a iha =>
    rename_i P0 G0
    let mapped : Replacement S N (K :: P0) (K :: T) G0 := r.lift K
    let rightAssignment := e.replacement r
    let outer := Assignment.applyReplacement r e (.allPred K a)
    change interpretation (.allPred K (a.replace mapped)) e =
      Saturated.retype outer.symm
        (interpretation (.allPred K a) rightAssignment)
    rw [interpretation_allPred, interpretation_allPred]
    let replaceApply : e.apply (Formula.replace r (.allPred K a)) =
        e.apply (.allPred K (a.replace mapped)) := rfl
    let leftWhole := Assignment.applyAllPredicate e (a.replace mapped)
    let rightWhole := Assignment.applyAllPredicate rightAssignment a
    let left := e.formal K
    let right := rightAssignment.formal K
    let castLeft := e.formalApply K (a.replace mapped)
    let castRight := rightAssignment.formalApply K a
    let directCast := rightWhole.symm.trans
      (outer.symm.trans replaceApply)
    change Saturated.retype leftWhole.symm
        (Candidates.universalPredicate
          (Saturated.retype castLeft
            (interpretation (a.replace mapped) left))) =
      Saturated.retype directCast
        (Candidates.universalPredicate
          (Saturated.retype castRight
            (interpretation a right)))
    let wholeOuter := rightWhole.symm.trans
      (outer.symm.trans (replaceApply.trans leftWhole))
    dsimp only [Assignment.predicateBody] at castLeft castRight
    have bodyEquality : Candidates.universalPredicate
          (Saturated.retype castLeft
            (interpretation (a.replace mapped) left)) =
        Saturated.retype wholeOuter
          (Candidates.universalPredicate
            (Saturated.retype castRight
              (interpretation a right))) := by
      rw [Saturated.retype_universalPredicate wholeOuter]
      apply congrArg Candidates.universalPredicate
      let bodyRev := allPredEqualInjective wholeOuter
      dsimp only [Assignment.predicateBody] at bodyRev
      let binderSame := Assignment.replacementFormal r e (K := K)
      let replCast := Assignment.applyReplacement mapped left a
      let recordCast := (binderSame.apply a).symm.trans replCast.symm
      have recursive : interpretation (a.replace mapped) left =
          Saturated.retype recordCast (interpretation a right) := by
        calc
          interpretation (a.replace mapped) left =
              Saturated.retype replCast.symm
                (interpretation a (left.replacement mapped)) :=
            iha mapped left
          _ = Saturated.retype replCast.symm
                (Saturated.retype (binderSame.apply a).symm
                  (interpretation a right)) := by
            rw [interpretation_same binderSame a]
          _ = Saturated.retype recordCast (interpretation a right) :=
            Saturated.retype_trans (binderSame.apply a).symm
              replCast.symm _
      rw [recursive]
      rw [Saturated.retype_trans recordCast castLeft]
      calc
        Saturated.retype (recordCast.trans castLeft)
            (interpretation a right) =
            Saturated.retype (castRight.trans bodyRev)
              (interpretation a right) :=
          Saturated.retype_proofIrrel _ _ _
        _ = Saturated.retype bodyRev
              (Saturated.retype castRight
                (interpretation a right)) :=
          (Saturated.retype_trans castRight bodyRev _).symm
    calc
      Saturated.retype leftWhole.symm
          (Candidates.universalPredicate
            (Saturated.retype castLeft
              (interpretation (a.replace mapped) left))) =
          Saturated.retype leftWhole.symm
            (Saturated.retype wholeOuter
              (Candidates.universalPredicate
                (Saturated.retype castRight
                  (interpretation a right)))) :=
        congrArg (Saturated.retype leftWhole.symm) bodyEquality
      _ = Saturated.retype (wholeOuter.trans leftWhole.symm)
            (Candidates.universalPredicate
              (Saturated.retype castRight
                (interpretation a right))) :=
        Saturated.retype_trans wholeOuter leftWhole.symm _
      _ = Saturated.retype directCast
            (Candidates.universalPredicate
              (Saturated.retype castRight
                (interpretation a right))) :=
        Saturated.retype_proofIrrel _ _ _
  | exPred K a iha =>
    rename_i P0 G0
    let mapped : Replacement S N (K :: P0) (K :: T) G0 := r.lift K
    let rightAssignment := e.replacement r
    let outer := Assignment.applyReplacement r e (.exPred K a)
    change interpretation (.exPred K (a.replace mapped)) e =
      Saturated.retype outer.symm
        (interpretation (.exPred K a) rightAssignment)
    rw [interpretation_exPred, interpretation_exPred]
    let replaceApply : e.apply (Formula.replace r (.exPred K a)) =
        e.apply (.exPred K (a.replace mapped)) := rfl
    let leftWhole := Assignment.applyExistsPredicate e (a.replace mapped)
    let rightWhole := Assignment.applyExistsPredicate rightAssignment a
    let castLeft : (p : Parameter k K) ->
        (e.predicate p).apply (a.replace mapped) =
          (e.predicateBody (a.replace mapped)).instantiatePredicate p.label :=
      fun p => e.applyPredicate (a.replace mapped) p
    let castRight : (p : Parameter k K) ->
        (rightAssignment.predicate p).apply a =
          (rightAssignment.predicateBody a).instantiatePredicate p.label :=
      fun p => rightAssignment.applyPredicate a p
    let directCast := rightWhole.symm.trans
      (outer.symm.trans replaceApply)
    change Saturated.retype leftWhole.symm
        (Candidates.existentialPredicate (fun p : Parameter k K => p.label)
          (fun p => Saturated.retype (castLeft p)
            (interpretation (a.replace mapped) (e.predicate p)))) =
      Saturated.retype directCast
        (Candidates.existentialPredicate (fun p : Parameter k K => p.label)
          (fun p => Saturated.retype (castRight p)
            (interpretation a (rightAssignment.predicate p))))
    let wholeOuter := rightWhole.symm.trans
      (outer.symm.trans (replaceApply.trans leftWhole))
    dsimp only [Assignment.predicateBody] at castLeft castRight
    have bodyEquality : Candidates.existentialPredicate
          (fun p : Parameter k K => p.label)
          (fun p => Saturated.retype (castLeft p)
            (interpretation (a.replace mapped) (e.predicate p))) =
        Saturated.retype wholeOuter
          (Candidates.existentialPredicate (fun p : Parameter k K => p.label)
            (fun p => Saturated.retype (castRight p)
              (interpretation a (rightAssignment.predicate p)))) := by
      rw [Saturated.retype_existentialPredicate wholeOuter]
      apply congrArg
        (Candidates.existentialPredicate (fun p : Parameter k K => p.label))
      funext p
      let bodyRev := exPredEqualInjective wholeOuter
      dsimp only [Assignment.predicateBody] at bodyRev
      let binderSame := Assignment.replacementPredicate r e p
      let replCast := Assignment.applyReplacement mapped (e.predicate p) a
      let recordCast := (binderSame.apply a).symm.trans replCast.symm
      have recursive : interpretation (a.replace mapped) (e.predicate p) =
          Saturated.retype recordCast
            (interpretation a (rightAssignment.predicate p)) := by
        calc
          interpretation (a.replace mapped) (e.predicate p) =
              Saturated.retype replCast.symm
                (interpretation a
                  ((e.predicate p).replacement mapped)) :=
            iha mapped (e.predicate p)
          _ = Saturated.retype replCast.symm
                (Saturated.retype (binderSame.apply a).symm
                  (interpretation a (rightAssignment.predicate p))) := by
            rw [interpretation_same binderSame a]
          _ = Saturated.retype recordCast
                (interpretation a (rightAssignment.predicate p)) :=
            Saturated.retype_trans (binderSame.apply a).symm
              replCast.symm _
      rw [recursive]
      rw [Saturated.retype_trans recordCast (castLeft p)]
      calc
        Saturated.retype (recordCast.trans (castLeft p))
            (interpretation a (rightAssignment.predicate p)) =
            Saturated.retype
              ((castRight p).trans
                (instantiatePredicateEqual bodyRev p.label))
              (interpretation a (rightAssignment.predicate p)) :=
          Saturated.retype_proofIrrel _ _ _
        _ = Saturated.retype (instantiatePredicateEqual bodyRev p.label)
              (Saturated.retype (castRight p)
                (interpretation a (rightAssignment.predicate p))) :=
          (Saturated.retype_trans (castRight p)
            (instantiatePredicateEqual bodyRev p.label) _).symm
    calc
      Saturated.retype leftWhole.symm
          (Candidates.existentialPredicate (fun p : Parameter k K => p.label)
            (fun p => Saturated.retype (castLeft p)
              (interpretation (a.replace mapped) (e.predicate p)))) =
          Saturated.retype leftWhole.symm
            (Saturated.retype wholeOuter
              (Candidates.existentialPredicate
                (fun p : Parameter k K => p.label)
                (fun p => Saturated.retype (castRight p)
                  (interpretation a
                    (rightAssignment.predicate p))))) :=
        congrArg (Saturated.retype leftWhole.symm) bodyEquality
      _ = Saturated.retype (wholeOuter.trans leftWhole.symm)
            (Candidates.existentialPredicate
              (fun p : Parameter k K => p.label)
              (fun p => Saturated.retype (castRight p)
                (interpretation a
                  (rightAssignment.predicate p)))) :=
        Saturated.retype_trans wholeOuter leftWhole.symm _
      _ = Saturated.retype directCast
            (Candidates.existentialPredicate
              (fun p : Parameter k K => p.label)
              (fun p => Saturated.retype (castRight p)
                (interpretation a
                  (rightAssignment.predicate p)))) :=
        Saturated.retype_proofIrrel _ _ _

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation
