import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Generic
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.GenericShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.QuantifierCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateReduction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IndexCast
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportLaws

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

open Logic.HigherOrder.Quantified (weakeningSubstitution)

private def Tree.isIdentity {m P G h g a} :
    Tree (S := S) (N := N) m (P := P) (G := G) h g a -> Bool
  | .id => true
  | _ => false

/-- The generic left cut when the selected resource is the first opened body.
    The consumer premise has the exact shape expected by a candidate test. -/
def blockLeftHeadResult {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    Tree .full h ((bodies.map (.nabla s allowed) ++ g) ++
      (rest.map (.nabla s allowed) ++ d)) c :=
  ((Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body).genericLeftCut
    q .head).tree

def blockRouted {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (inner : Tree .full (.fresh s allowed h)
      ((bodies ++ weakenTerm s g) ++ (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    Tree .full (.fresh s allowed h)
      ((bodies ++ rest) ++ (weakenTerm s g ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s)) :=
  .exchange (Permutation.interleave bodies (weakenTerm s g) rest (weakenTerm s d)) inner

def blockAdjusted {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (routed : Tree .full (.fresh s allowed h)
      ((bodies ++ rest) ++ (weakenTerm s g ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    Tree .full (.fresh s allowed h) ((bodies ++ rest) ++ weakenTerm s (g ++ d))
      (c.substitute (weakeningSubstitution s)) :=
  routed.retype (by simp only [weakenTerm, List.map_append]) rfl

def blockClosed {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (adjusted : Tree .full (.fresh s allowed h) ((bodies ++ rest) ++ weakenTerm s (g ++ d))
      (c.substitute (weakeningSubstitution s))) :
    Tree .full h ((bodies ++ rest).map (.nabla s allowed) ++ (g ++ d)) c :=
  .blockL (allowed := allowed) (bodies := bodies ++ rest) (g := g ++ d) adjusted

def blockSplit {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (closed : Tree .full h ((bodies ++ rest).map (.nabla s allowed) ++ (g ++ d)) c) :
    Tree .full h ((bodies.map (.nabla s allowed) ++ rest.map (.nabla s allowed)) ++ (g ++ d)) c :=
  closed.retype (by rw [List.map_append]) rfl

def blockFinished {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (split : Tree .full h
      ((bodies.map (.nabla s allowed) ++ rest.map (.nabla s allowed)) ++ (g ++ d)) c) :
    Tree .full h ((bodies.map (.nabla s allowed) ++ g) ++
      (rest.map (.nabla s allowed) ++ d)) c :=
  .exchange (Permutation.interleave (bodies.map (.nabla s allowed))
    (rest.map (.nabla s allowed)) g d) split

private theorem Tree.shape_retype_local {m P G} {h : History S N P G}
    {g g' : Context S N P G} {c c' : Formula S N P G}
    (eqg : g = g') (eqc : c = c') (p : Tree (S := S) (N := N) m h g c) :
    (p.retype eqg eqc).shape = p.shape := by
  cases eqg
  cases eqc
  rfl

private theorem blockRouted_shape {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h)
      ((bodies ++ weakenTerm s g) ++ (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    (blockRouted (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p).shape =
      Skeleton.exchange
        (Route.under bodies.length (Route.swapBlocks g.length rest.length)) p.shape := by
  simp only [blockRouted, Tree.shape, Permutation.route_interleave, weakenTerm,
    List.length_map]

private theorem blockAdjusted_shape {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h)
      ((bodies ++ rest) ++ (weakenTerm s g ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    (blockAdjusted (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p).shape =
      p.shape := by
  unfold blockAdjusted
  exact Tree.shape_retype_local _ _ p

private theorem blockClosed_shape {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h) ((bodies ++ rest) ++ weakenTerm s (g ++ d))
      (c.substitute (weakeningSubstitution s))) :
    (blockClosed (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p).shape =
      Skeleton.blockL (bodies ++ rest).length p.shape := by
  rfl

private theorem blockSplit_shape {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full h ((bodies ++ rest).map (.nabla s allowed) ++ (g ++ d)) c) :
    (blockSplit (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p).shape =
      p.shape := by
  unfold blockSplit
  exact Tree.shape_retype_local _ _ p

private theorem blockFinished_shape {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full h ((bodies.map (.nabla s allowed) ++
      rest.map (.nabla s allowed)) ++ (g ++ d)) c) :
    (blockFinished (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p).shape =
      Skeleton.exchange
        (Route.under (List.map (Formula.nabla s allowed) bodies).length
          (Route.swapBlocks (List.map (Formula.nabla s allowed) rest).length g.length)) p.shape := by
  simp only [blockFinished, Tree.shape, Permutation.route_interleave, List.length_map]

private theorem blockRouted_check {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h)
      ((bodies ++ weakenTerm s g) ++ (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    (blockRouted (bodies := bodies) (rest := rest) (g := g) (d := d) p).check =
      p.check := rfl

private theorem blockAdjusted_check {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h)
      ((bodies ++ rest) ++ (weakenTerm s g ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    (blockAdjusted (bodies := bodies) (rest := rest) (g := g) (d := d) p).check =
      p.check := by
  unfold blockAdjusted
  exact Tree.retype_check _ _ p

private theorem blockClosed_check {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h) ((bodies ++ rest) ++ weakenTerm s (g ++ d))
      (c.substitute (weakeningSubstitution s))) :
    (blockClosed (bodies := bodies) (rest := rest) (g := g) (d := d) p).check =
      p.check := rfl

private theorem blockSplit_check {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full h ((bodies ++ rest).map (.nabla s allowed) ++ (g ++ d)) c) :
    (blockSplit (bodies := bodies) (rest := rest) (g := g) (d := d) p).check =
      p.check := by
  unfold blockSplit
  exact Tree.retype_check _ _ p

private theorem blockFinished_check {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full h ((bodies.map (.nabla s allowed) ++
      rest.map (.nabla s allowed)) ++ (g ++ d)) c) :
    (blockFinished (bodies := bodies) (rest := rest) (g := g) (d := d) p).check =
      p.check := rfl

/-- The same generic-block result written as an explicit unary wrapper around
    the selected open cut. This separates termination from the dependent match
    that constructs the executable result. -/
def blockLeftHeadManual {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    Tree .full h ((bodies.map (.nabla s allowed) ++ g) ++
      (rest.map (.nabla s allowed) ++ d)) c := by
  let inner : Tree .full (.fresh s allowed h)
      (((bodies ++ weakenTerm s g) ++ (rest ++ weakenTerm s d)))
      (c.substitute (weakeningSubstitution s)) :=
    .cut body (.exchange (Focus.head.appendRight (weakenTerm s d)).front q)
  exact blockFinished (bodies := bodies) (rest := rest) (g := g) (d := d)
    (blockSplit (bodies := bodies) (rest := rest) (g := g) (d := d)
      (blockClosed (bodies := bodies) (rest := rest) (g := g) (d := d)
        (blockAdjusted (bodies := bodies) (rest := rest) (g := g) (d := d)
          (blockRouted (bodies := bodies) (rest := rest) (g := g) (d := d) inner))))

private theorem blockLeftHeadManual_shape {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    (blockLeftHeadManual body q).shape =
      Skeleton.generic .blockL
        (.blockR bodies.length body.shape) q.shape (rest.length + 1) 0 := by
  unfold blockLeftHeadManual
  dsimp only
  rw [blockFinished_shape, blockSplit_shape, blockClosed_shape,
    blockAdjusted_shape, blockRouted_shape]
  have hwidth : body.shape.width = bodies.length + g.length := by
    simpa only [weakenTerm, List.length_append, List.length_map] using
      Tree.shape_width body
  simp only [Skeleton.generic, Tree.shape, List.length_map, List.length_append,
    Focus.route_front, Focus.index, Focus.appendRight, Route.front]
  rw [hwidth]
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]

private theorem exchangeTerminates_iff {P G} {h : History S N P G} {g d a}
    (e : Permutation g d)
    (p : Tree .full h g a) : Terminates (.exchange e p) <-> Terminates p :=
  (UnarySweep.exchange e).terminates_iff p

private theorem exchange_sweepCutFree {P G} {h : History S N P G} {g d a}
    (r : Permutation g d) (q : Tree .full h g a) (hq : q.hasCut = false) :
    (Tree.exchange r q).sweep.val = Tree.exchange r q := by
  rw [Tree.sweep]
  exact congrArg (Tree.exchange r) (q.sweepCutFree hq)

private theorem consumerCut_exchange_reflexive_head {P G}
    {h : History S N P G} {g ds a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: ds) c) :
    (p.consumerCut (Tree.exchange (Permutation.reflexive (a :: ds)) q) .head).tree =
      Tree.exchange ((Permutation.reflexive ds).appendLeft g)
        (p.consumerCut q .head).tree := by
  rfl

private theorem blockRouted_terminates_iff {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h)
      ((bodies ++ weakenTerm s g) ++ (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    Terminates (blockRouted (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p) <->
      Terminates p := by
  unfold blockRouted
  exact exchangeTerminates_iff _ p

private theorem blockAdjusted_terminates_iff {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h)
      ((bodies ++ rest) ++ (weakenTerm s g ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    Terminates (blockAdjusted (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p) <->
      Terminates p := by
  unfold blockAdjusted
  exact Tree.retype_terminates_iff _ _ p

private theorem blockClosed_terminates_iff {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full (.fresh s allowed h) ((bodies ++ rest) ++ weakenTerm s (g ++ d))
      (c.substitute (weakeningSubstitution s))) :
    Terminates (blockClosed (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p) <->
      Terminates p := by
  let u : UnarySweep (.fresh s allowed h) h
      ((bodies ++ rest) ++ weakenTerm s (g ++ d))
      ((bodies ++ rest).map (.nabla s allowed) ++ (g ++ d))
      (c.substitute (weakeningSubstitution s)) c :=
    UnarySweep.blockL (h := h) (g := g ++ d) (s := s)
      (bodies := bodies ++ rest) (c := c) allowed
  exact u.terminates_iff p

private theorem blockSplit_terminates_iff {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full h ((bodies ++ rest).map (.nabla s allowed) ++ (g ++ d)) c) :
    Terminates (blockSplit (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p) <->
      Terminates p := by
  unfold blockSplit
  exact Tree.retype_terminates_iff _ _ p

private theorem blockFinished_terminates_iff {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} {bodies rest : Context S N P (s :: G)}
    (p : Tree .full h ((bodies.map (.nabla s allowed) ++
      rest.map (.nabla s allowed)) ++ (g ++ d)) c) :
    Terminates (blockFinished (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (c := c) (bodies := bodies) (rest := rest) p) <->
      Terminates p := by
  unfold blockFinished
  exact exchangeTerminates_iff _ p

theorem blockLeftHeadManual_terminates_iff {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s))) :
    Terminates (blockLeftHeadManual body q) <->
      Terminates (.cut body (Tree.exchange
        (Focus.head.appendRight (weakenTerm s d)).front q)) := by
  unfold blockLeftHeadManual
  dsimp only
  rw [blockFinished_terminates_iff, blockSplit_terminates_iff,
    blockClosed_terminates_iff, blockAdjusted_terminates_iff,
    blockRouted_terminates_iff]

private theorem cutExchangeReflexive_sweep_noCut {P G}
    {h : History S N P G} {g ds a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: ds) c)
    (hp : p.hasCut = false) (hq : q.hasCut = false)
    (hid : p.isIdentity = false) :
    (Tree.cut p (Tree.exchange (Permutation.reflexive (a :: ds)) q)).sweep.val =
      Tree.exchange ((Permutation.reflexive ds).appendLeft g)
        (Tree.cut p q).sweep.val := by
  have hwrap : (Tree.exchange (Permutation.reflexive (a :: ds)) q).hasCut = false := by
    simpa only [Tree.hasCut] using hq
  rw [Tree.sweep, Tree.sweep]
  simp only [hp, hwrap, hq, Bool.false_eq_true, dite_false]
  cases p <;> simp_all [Tree.isIdentity, consumerCut_exchange_reflexive_head]

private theorem cutExchangeReflexive_output_iff {P G}
    {h : History S N P G} {g ds a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: ds) c) (fuel : Nat) :
    ((Tree.cut p (Tree.exchange (Permutation.reflexive (a :: ds)) q)).reduce fuel).val.hasCut = false <->
      ((Tree.cut p q).reduce fuel).val.hasCut = false := by
  induction fuel generalizing p q with
  | zero => rfl
  | succ fuel ih =>
    rw [Tree.reduceSuccessor, Tree.reduceSuccessor]
    cases hp : p.hasCut with
    | true =>
      rw [<- (p.cutLeftStep (Tree.exchange
        (Permutation.reflexive (a :: ds)) q) hp).2]
      rw [<- (p.cutLeftStep q hp).2]
      exact ih p.sweep q
    | false =>
      cases hq : q.hasCut with
      | true =>
        have wrappedActive : (Tree.exchange
            (Permutation.reflexive (a :: ds)) q).hasCut = true := by
          simpa only [Tree.hasCut] using hq
        rw [<- (p.cutRightStep (Tree.exchange
          (Permutation.reflexive (a :: ds)) q) hp wrappedActive).2]
        rw [<- (p.cutRightStep q hp hq).2]
        have wrappedSweep : (Tree.exchange
            (Permutation.reflexive (a :: ds)) q).sweep.val =
            Tree.exchange (Permutation.reflexive (a :: ds)) q.sweep.val :=
          (UnarySweep.exchange (Permutation.reflexive (a :: ds))).sweep q
        rw [wrappedSweep]
        exact ih p q.sweep
      | false =>
        cases hid : p.isIdentity with
        | true =>
          cases p <;> simp [Tree.isIdentity] at hid
          have hqFree : (Tree.exchange
              (Permutation.reflexive (a :: ds)) q).hasCut = false := by
            simpa only [Tree.hasCut] using hq
          rw [Tree.sweepCutLeftIdentity _ hqFree, Tree.sweepCutLeftIdentity _ hq]
          let u : UnarySweep h h (a :: ds) (a :: ds) c c :=
            UnarySweep.exchange (Permutation.reflexive (a :: ds))
          change (((u.apply q).reduce fuel).val.hasCut = false) <->
            ((q.reduce fuel).val.hasCut = false)
          rw [u.reduce, u.hasCut]
        | false =>
          rw [cutExchangeReflexive_sweep_noCut p q hp hq hid]
          let u : UnarySweep h h (g ++ ds) (g ++ ds) c c :=
            UnarySweep.exchange
            ((Permutation.reflexive ds).appendLeft g)
          change (((u.apply (Tree.cut p q).sweep.val).reduce fuel).val.hasCut = false) <->
            (((Tree.cut p q).sweep.val.reduce fuel).val.hasCut = false)
          rw [u.reduce]
          rw [u.hasCut]

/-- Inserting a reflexive exchange into the consumer does not change finite
    runner success, even when the producer or the inner consumer contains cuts.
    The proof follows the actual sweep ordering. -/
theorem cutExchangeReflexiveTerminates_iff {P G}
    {h : History S N P G} {g ds a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: ds) c) :
    Terminates (.cut p (Tree.exchange (Permutation.reflexive (a :: ds)) q)) <->
      Terminates (.cut p q) := by
  constructor
  . intro finite
    let .intro fuel done := finite
    exact .intro fuel ((cutExchangeReflexive_output_iff p q fuel).mp done)
  . intro finite
    let .intro fuel done := finite
    exact .intro fuel ((cutExchangeReflexive_output_iff p q fuel).mpr done)

theorem blockLeftHeadTerminates {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s)))
    (hbody : body.hasCut = false)
    (hb : body.check = true) (hchecked : q.check = true) :
    Terminates (blockLeftHeadResult (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (a := a) (c := c) (bodies := bodies)
      (rest := rest) body q) <-> Terminates (.cut body q) := by
  have actualAccepted : (blockLeftHeadResult
      (P := P) (G := G) (s := s) (allowed := allowed)
      (h := h) (g := g) (d := d) (a := a) (c := c)
      (bodies := bodies) (rest := rest) body q).check = true := by
    unfold blockLeftHeadResult
    exact Tree.genericLeftCutAccepted
      (Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body)
      q .head hb hchecked
  have manualAccepted : (blockLeftHeadManual body q).check = true := by
    unfold blockLeftHeadManual
    dsimp only
    rw [blockFinished_check, blockSplit_check, blockClosed_check,
      blockAdjusted_check, blockRouted_check]
    simp [Tree.check, fullMode, hb, hchecked]
  have actualShape : (blockLeftHeadResult body q).shape =
      Skeleton.generic .blockL
        (.blockR bodies.length body.shape) q.shape (rest.length + 1) 0 := by
    have lifted := Tree.shape_genericLeftCut
      (Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body)
      q .head (by simpa only [Tree.check] using hb) hchecked
      (by simpa only [Tree.hasCut] using hbody)
    simpa only [blockLeftHeadResult, Tree.shape, List.length_cons,
      Focus.index, Nat.zero_add] using lifted
  have sameShape : Terminates
      (blockLeftHeadResult (P := P) (G := G) (s := s) (allowed := allowed)
        (h := h) (g := g) (d := d) (a := a) (c := c)
        (bodies := bodies) (rest := rest) body q) <->
      Terminates (blockLeftHeadManual body q) :=
    let manualShape : (blockLeftHeadManual body q).shape =
        Skeleton.generic .blockL
          (.blockR bodies.length body.shape) q.shape (rest.length + 1) 0 :=
      blockLeftHeadManual_shape (allowed := allowed) (h := h)
        (g := g) (d := d) (a := a) (c := c)
        (bodies := bodies) (rest := rest) body q
    Tree.sameShape_terminates_iff _ _ actualAccepted manualAccepted
      (actualShape.trans manualShape.symm)
  rw [sameShape, blockLeftHeadManual_terminates_iff]
  exact cutExchangeReflexiveTerminates_iff body q

private theorem blockPrincipal_sweep {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s)))
    (hbody : body.hasCut = false) (hq : q.hasCut = false) :
    (Tree.cut
      (Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body)
      (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q)).sweep.val =
      ((Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body).consumerCut
        (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q) .head).tree := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hbody, hq, Bool.false_eq_true, dite_false]

private theorem blockConsumerCut_shape {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s)))
    (hbody : body.hasCut = false) (hqfree : q.hasCut = false)
    (hb : body.check = true) (hchecked : q.check = true) :
    ((Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body).consumerCut
      (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q) .head).tree.shape =
      (blockLeftHeadManual body q).shape := by
  have routed := Tree.shape_consumerCut
    (Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body)
    (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q) .head
    hb hchecked (by simpa only [Tree.hasCut] using hbody)
    (by simpa only [Tree.hasCut] using hqfree)
  simp only [Tree.shape, Skeleton.consume, Skeleton.generic] at routed
  have manualShape : (blockLeftHeadManual body q).shape =
      Skeleton.generic .blockL
        (.blockR bodies.length body.shape) q.shape (rest.length + 1) 0 :=
    blockLeftHeadManual_shape (allowed := allowed) (h := h)
      (g := g) (d := d) (a := a) (c := c)
      (bodies := bodies) (rest := rest) body q
  exact routed.trans manualShape.symm

private theorem blockLeftHeadManual_accepted {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s)))
    (hb : body.check = true) (hchecked : q.check = true) :
    (blockLeftHeadManual body q).check = true := by
  unfold blockLeftHeadManual
  dsimp only
  rw [blockFinished_check, blockSplit_check, blockClosed_check,
    blockAdjusted_check, blockRouted_check]
  simp [Tree.check, fullMode, hb, hchecked]

private theorem blockPrincipalTerminates {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s)))
    (hbody : body.hasCut = false) (hqfree : q.hasCut = false)
    (hb : body.check = true) (hchecked : q.check = true)
    (reduct : Terminates (.cut body q)) :
    Terminates (.cut
      (Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body)
      (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q)) := by
  let producer := Tree.blockR (allowed := allowed)
    (bodies := bodies) (g := g) body
  let consumer := Tree.blockL (allowed := allowed)
    (bodies := a :: rest) (g := d) q
  let cut := producer.consumerCut consumer .head
  have step : Next cut.tree (Tree.cut producer consumer) := by
    refine .intro rfl ?_
    change ((Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body).consumerCut
      (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q) .head).tree =
      (Tree.cut
        (Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body)
        (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q)).sweep.val
    exact (blockPrincipal_sweep body q hbody hqfree).symm
  apply (nextTerminates_iff step).mp
  have cutAccepted : cut.tree.check = true :=
    Tree.consumerCutAccepted producer consumer .head hb hchecked
  have manualAccepted : (blockLeftHeadManual body q).check = true :=
    blockLeftHeadManual_accepted body q hb hchecked
  have shapeEq : cut.tree.shape = (blockLeftHeadManual body q).shape :=
    blockConsumerCut_shape body q hbody hqfree hb hchecked
  have same := Tree.sameShape_terminates_iff cut.tree
    (blockLeftHeadManual body q) cutAccepted manualAccepted shapeEq
  rw [same, blockLeftHeadManual_terminates_iff]
  exact (cutExchangeReflexiveTerminates_iff body q).mpr reduct

namespace Candidates

/-- A continuation tested against the instantiated body is a test against
    every saturated generic block. The proof follows the executable order:
    reduce the block premise, reduce the continuation, then apply the checked
    principal interaction. -/
theorem blockLeftTest {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {rest : Context S N P (s :: G)}
    (x : Saturated (.fresh s allowed h) a)
    (q : Tree .full (.fresh s allowed h) (a :: (rest ++ weakenTerm s d))
      (c.substitute (weakeningSubstitution s)))
    (test : Tests x.predicate q) :
    Tests (block x).predicate
      (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q) := by
  apply (testsClose_iff (blockSeedTerminates x) _).mpr
  refine .intro ?_ ?_
  case refine_1 =>
    refine .intro test.1.1 ?_
    exact (UnarySweep.blockL (allowed := allowed) (bodies := a :: rest)
      (g := d) (c := c)).terminates q test.1.2
  case refine_2 =>
    intro g producer member
    cases member with
    | intro body member =>
        rename_i bodies producerContext
        have bodyRun := x.membersTerminate body member
        let .intro n bodyDone := bodyRun.2
        let .intro m consumerDone := test.1.2
        have bodyAccepted := Tree.reduceAccepted body n bodyRun.1
        have consumerAccepted := Tree.reduceAccepted q m test.1.1
        have reducedBodyMember : x.predicate (body.reduce n).val :=
          (x.reduceMember_iff body n bodyRun.1).mpr member
        have bodyFinite : Terminates (body.reduce n).val :=
          terminatesOfCutFree (body.reduce n).val bodyDone
        have tested : Terminates (.cut (body.reduce n).val q) :=
          test.2 (body.reduce n).val reducedBodyMember
        have testedReduced : Terminates
            (.cut (body.reduce n).val (q.reduce m).val) :=
          (cutReduceRightTerminates_iff (body.reduce n).val q m bodyFinite).mpr tested
        apply (cutReduceLeftTerminates_iff
          (Tree.blockR (allowed := allowed) (bodies := bodies) (g := producerContext) body)
          (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q) n).mp
        rw [show ((Tree.blockR (allowed := allowed)
            (bodies := bodies) (g := producerContext) body).reduce n).val =
            Tree.blockR (allowed := allowed) (bodies := bodies)
              (g := producerContext) (body.reduce n).val from
          (UnarySweep.blockR (allowed := allowed)
            (bodies := bodies) (g := producerContext)).reduce body n]
        have reducedProducerDone :
            (Tree.blockR (allowed := allowed) (bodies := bodies) (g := producerContext)
              (body.reduce n).val).hasCut = false := by
          simpa only [Tree.hasCut] using bodyDone
        apply (cutReduceRightTerminates_iff
          (Tree.blockR (allowed := allowed) (bodies := bodies) (g := producerContext)
            (body.reduce n).val)
          (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q)
          m (terminatesOfCutFree _ reducedProducerDone)).mp
        rw [show ((Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q).reduce m).val =
            Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) (q.reduce m).val from
          (UnarySweep.blockL (allowed := allowed) (bodies := a :: rest)
            (g := d) (c := c)).reduce q m]
        exact blockPrincipalTerminates (g := producerContext) (d := d) (a := a) (c := c)
          (rest := rest) (bodies := bodies) (body.reduce n).val (q.reduce m).val
          bodyDone consumerDone bodyAccepted consumerAccepted testedReduced

end Candidates

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
