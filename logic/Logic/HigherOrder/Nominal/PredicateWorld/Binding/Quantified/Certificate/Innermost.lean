import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessRun

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Count occurrences in the certificate tree. In particular, each branch
    of withR and plusL contributes separately even with shared assumptions. -/
def Tree.cutCount {m P G} {h : History S N P G} {g c} : Tree m h g c -> Nat
  | .id | .oneR | .topR | .zeroL | .facts _ | .absurdFacts _ => 0
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .derelict p | .weaken p | .contract p | .promote p
  | .allR p | .allL _ p | .exR _ p | .exL p | .allPredR p | .allPredL _ p
  | .exPredR _ p | .exPredL p | .blockR p | .blockL p
  | .factL _ p | .contractFact _ p | .factR _ p | .rewrite _ p => p.cutCount
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => p.cutCount + q.cutCount
  | .cut p q => p.cutCount + q.cutCount + 1

theorem Tree.cutCount_zero_iff {m P G} {h : History S N P G} {g c} (p : Tree m h g c) :
    p.cutCount = 0 <-> p.hasCut = false := by
  induction p <;> simp [cutCount, hasCut, *]

theorem Tree.reclassify_back {m P G} {h : History S N P G} {g c} (p : Tree m h g c)
    (next : Mode) : (p.reclassify next).reclassify m = p := by
  induction p <;> simp only [reclassify, *]

namespace Innermost
open Witness (CutFreeTree full join Ready)

/-- Successor first, as for Acc. A single root step runs the whole
    single-cut operation on checked cut-free operands. All other clauses
    select exactly one premise, retaining the other premises and evidence.
    In particular, either child of a cut can step independently. -/
inductive Step (ready : Ready S N) :
    {P : List (List (Ty S.arity))} -> {G : List (Ty S.arity)} ->
    {h : History S N P G} -> {g : Context S N P G} -> {c : Formula S N P G} ->
    Tree .full h g c -> Tree .full h g c -> Prop where
  | root {P G} {h : History S N P G} {g d a c}
      (p : CutFreeTree h g a) (q : CutFreeTree h (a :: d) c) :
      Step ready (full (join ready p q)).val (.cut (full p).val (full q).val)
  | exchange {P G} {h : History S N P G} {g d : Context S N P G} {C : Formula S N P G}
      {e : Permutation g d}
      {before after : Tree .full h g C} :
      Step ready after before -> Step ready (.exchange e after) (.exchange e before)
  | oneL {P G} {h : History S N P G} {g : Context S N P G} {C : Formula S N P G}
      {before after : Tree .full h g C} :
      Step ready after before -> Step ready (.oneL after) (.oneL before)
  | tensorRLeft {P G} {h : History S N P G} {g d : Context S N P G} {A B : Formula S N P G}
      {before after : Tree .full h g A}
      {other : Tree .full h d B} :
      Step ready after before -> Step ready (.tensorR after other) (.tensorR before other)
  | tensorRRight {P G} {h : History S N P G} {g d : Context S N P G} {A B : Formula S N P G}
      {other : Tree .full h g A}
      {before after : Tree .full h d B} :
      Step ready after before -> Step ready (.tensorR other after) (.tensorR other before)
  | tensorL {P G} {h : History S N P G} {g : Context S N P G} {A B C : Formula S N P G}
      {before after : Tree .full h (A :: B :: g) C} :
      Step ready after before -> Step ready (.tensorL after) (.tensorL before)
  | lolliR {P G} {h : History S N P G} {g : Context S N P G} {A B : Formula S N P G}
      {before after : Tree .full h (A :: g) B} :
      Step ready after before -> Step ready (.lolliR after) (.lolliR before)
  | lolliLLeft {P G} {h : History S N P G} {g d : Context S N P G} {A B C : Formula S N P G}
      {before after : Tree .full h g A}
      {other : Tree .full h (B :: d) C} :
      Step ready after before -> Step ready (.lolliL after other) (.lolliL before other)
  | lolliLRight {P G} {h : History S N P G} {g d : Context S N P G} {A B C : Formula S N P G}
      {other : Tree .full h g A}
      {before after : Tree .full h (B :: d) C} :
      Step ready after before -> Step ready (.lolliL other after) (.lolliL other before)
  | withRLeft {P G} {h : History S N P G} {g : Context S N P G} {A B : Formula S N P G}
      {before after : Tree .full h g A}
      {other : Tree .full h g B} :
      Step ready after before -> Step ready (.withR after other) (.withR before other)
  | withRRight {P G} {h : History S N P G} {g : Context S N P G} {A B : Formula S N P G}
      {other : Tree .full h g A}
      {before after : Tree .full h g B} :
      Step ready after before -> Step ready (.withR other after) (.withR other before)
  | withL1 {P G} {h : History S N P G} {g : Context S N P G} {A B C : Formula S N P G}
      {before after : Tree .full h (A :: g) C} :
      Step ready after before -> Step ready (.withL1 (B := B) after) (.withL1 (B := B) before)
  | withL2 {P G} {h : History S N P G} {g : Context S N P G} {A B C : Formula S N P G}
      {before after : Tree .full h (B :: g) C} :
      Step ready after before -> Step ready (.withL2 (A := A) after) (.withL2 (A := A) before)
  | plusR1 {P G} {h : History S N P G} {g : Context S N P G} {A B : Formula S N P G}
      {before after : Tree .full h g A} :
      Step ready after before -> Step ready (.plusR1 (B := B) after) (.plusR1 (B := B) before)
  | plusR2 {P G} {h : History S N P G} {g : Context S N P G} {A B : Formula S N P G}
      {before after : Tree .full h g B} :
      Step ready after before -> Step ready (.plusR2 (A := A) after) (.plusR2 (A := A) before)
  | plusLLeft {P G} {h : History S N P G} {g : Context S N P G} {A B C : Formula S N P G}
      {before after : Tree .full h (A :: g) C}
      {other : Tree .full h (B :: g) C} :
      Step ready after before -> Step ready (.plusL after other) (.plusL before other)
  | plusLRight {P G} {h : History S N P G} {g : Context S N P G} {A B C : Formula S N P G}
      {other : Tree .full h (A :: g) C}
      {before after : Tree .full h (B :: g) C} :
      Step ready after before -> Step ready (.plusL other after) (.plusL other before)
  | promote {P G} {h : History S N P G} {g : Context S N P G} {A : Formula S N P G}
      {before after : Tree .full h g A} :
      Step ready after before -> Step ready (.promote after) (.promote before)
  | derelict {P G} {h : History S N P G} {g : Context S N P G} {A C : Formula S N P G}
      {before after : Tree .full h (A :: g) C} :
      Step ready after before -> Step ready (.derelict after) (.derelict before)
  | weaken {P G} {h : History S N P G} {g : Context S N P G} {A C : Formula S N P G}
      {before after : Tree .full h g C} :
      Step ready after before -> Step ready (.weaken (A := A) after) (.weaken (A := A) before)
  | contract {P G} {h : History S N P G} {g : Context S N P G} {A C : Formula S N P G}
      {before after : Tree .full h (Formula.bang A :: Formula.bang A :: g) C} :
      Step ready after before -> Step ready (.contract after) (.contract before)
  | allR {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
      {before after : Tree .full (.ordinary s h) (weakenTerm s g) a} :
      Step ready after before -> Step ready (.allR (g := g) after) (.allR (g := g) before)
  | allL {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
      {c : Formula S N P G} {t : Term S G s}
      {before after : Tree .full h (a.instantiateTerm t :: g) c} :
      Step ready after before -> Step ready (.allL (a := a) t after) (.allL (a := a) t before)
  | exR {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
      {t : Term S G s}
      {before after : Tree .full h g (a.instantiateTerm t)} :
      Step ready after before -> Step ready (.exR (a := a) t after) (.exR (a := a) t before)
  | exL {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
      {c : Formula S N P G}
      {before after : Tree .full (.ordinary s h) (a :: weakenTerm s g) (c.substitute (weakeningSubstitution s))} :
      Step ready after before -> Step ready (.exL (g := g) (c := c) after) (.exL (g := g) (c := c) before)
  | allPredR {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
      {before after : Tree .full (.predicate K h) (weakenPredicate K g) a} :
      Step ready after before -> Step ready (.allPredR (g := g) after) (.allPredR (g := g) before)
  | allPredL {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
      {c : Formula S N P G} {value : Formula S N P (K ++ G)}
      {before after : Tree .full h (a.instantiatePredicate value :: g) c} :
      Step ready after before -> Step ready (.allPredL (a := a) value after) (.allPredL (a := a) value before)
  | exPredR {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
      {value : Formula S N P (K ++ G)}
      {before after : Tree .full h g (a.instantiatePredicate value)} :
      Step ready after before -> Step ready (.exPredR (a := a) value after) (.exPredR (a := a) value before)
  | exPredL {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
      {c : Formula S N P G}
      {before after : Tree .full (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i))} :
      Step ready after before -> Step ready (.exPredL (g := g) (c := c) after) (.exPredL (g := g) (c := c) before)
  | blockR {P G s} {allowed : List.Mem s N} {h : History S N P G}
      {bodies : Context S N P (s :: G)} {g : Context S N P G} {b : Formula S N P (s :: G)}
      {before after : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) b} :
      Step ready after before -> Step ready (.blockR (bodies := bodies) (g := g) after) (.blockR (bodies := bodies) (g := g) before)
  | blockL {P G s} {allowed : List.Mem s N} {h : History S N P G}
      {bodies : Context S N P (s :: G)} {g : Context S N P G} {c : Formula S N P G}
      {before after : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) (c.substitute (weakeningSubstitution s))} :
      Step ready after before -> Step ready
        (.blockL (bodies := bodies) (g := g) (c := c) after)
        (.blockL (bodies := bodies) (g := g) (c := c) before)
  | cutLeft {P G} {h : History S N P G} {g d : Context S N P G} {a c : Formula S N P G}
      {before after : Tree .full h g a}
      {other : Tree .full h (a :: d) c} :
      Step ready after before -> Step ready (.cut after other) (.cut before other)
  | cutRight {P G} {h : History S N P G} {g d : Context S N P G} {a c : Formula S N P G}
      {other : Tree .full h g a}
      {before after : Tree .full h (a :: d) c} :
      Step ready after before -> Step ready (.cut other after) (.cut other before)
  | factR {P G} {h : History S N P G} {g : Context S N P G} {f : Equational.Fact S N G}
      {e : FactTree h.terms [] f}
      {before after : Tree .full h g (.fixed .one)} :
      Step ready after before -> Step ready (.factR e after) (.factR e before)
  | factL {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G}
      {f : Equational.Fact S N G}
      {before after : Tree .full h g c} :
      Step ready after before -> Step ready (.factL f after) (.factL f before)
  | contractFact {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G}
      {f : Equational.Fact S N G}
      {before after : Tree .full h (.fact f :: .fact f :: g) c} :
      Step ready after before -> Step ready (.contractFact f after) (.contractFact f before)
  | rewrite {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
      {g : Context S N P G} {a b : Formula S N P G} {e : InstanceTree h fs a b}
      {before after : Tree .full h g a} :
      Step ready after before -> Step ready (.rewrite e after) (.rewrite e before)

variable {ready : Ready S N} {P G} {h : History S N P G} {g c}
  {p q : Tree .full h g c}

theorem full_count (p : CutFreeTree h g c) : (full p).val.cutCount = 0 :=
  Tree.cutCount_zero_iff _ |>.mpr ((p.val.reclassifyHasCut .full).trans p.property.2)

theorem Step.count (step : Step ready q p) : p.cutCount = q.cutCount + 1 := by
  induction step <;> simp only [Tree.cutCount, full_count, Nat.add_zero, *] <;> omega

theorem Step.check (step : Step ready q p) : q.check = p.check := by
  induction step with
  | root x y =>
    rw [(full _).property, Tree.check, (full x).property, (full y).property]
    rfl
  | _ => intros; simp only [Tree.check, *]

/-- Any scheduling of innermost cuts terminates, even if other branches
    contain rejected evidence. Acceptance is needed for progress. -/
theorem accessible (ready : Ready S N) (p : Tree .full h g c) : Acc (Step ready) p := by
  induction n : p.cutCount generalizing p with
  | zero =>
    apply Acc.intro
    intro q step
    have := step.count
    omega
  | succ n ih =>
    apply Acc.intro
    intro q step
    exact ih q (by have := step.count; omega)

theorem wellFounded (ready : Ready S N) :
    WellFounded (fun q p : Tree .full h g c => Step ready q p) :=
  .intro (accessible ready)

end Innermost

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
