import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Facts

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

def Member.map {X Y : Type} {a : X} {xs} (f : X -> Y) : Member a xs -> Member (f a) (xs.map f)
  | .head => .head
  | .tail p => .tail (p.map f)

def Permutation.map {X Y : Type} {xs ys : List X} (f : X -> Y) :
    Permutation xs ys -> Permutation (xs.map f) (ys.map f)
  | .nil => .nil
  | .cons a p => .cons (f a) (p.map f)
  | .swap a b xs => .swap (f a) (f b) (xs.map f)
  | .trans p q => .trans (p.map f) (q.map f)

/-- Executable substitution of finite fact evidence. The implication, rather
    than equality of check results, is intentional: substitution can make a
    previously false conversion claim true. -/
def FactTree.substitute {G H} {g : Scoped.History S N G} {h : Scoped.History S N H}
    {fs f} (p : FactTree g fs f) (m : Scoped.History.Map g h) :
    {q : FactTree h (fs.map (Equational.Fact.substitute m.terms)) (f.substitute m.terms) //
      p.check = true -> q.check = true} := by
  match p with
  | .hyp pos => exact .mk (.hyp (pos.map _)) (fun _ => rfl)
  | .convert t u =>
    refine .mk (.convert (subst m.terms t) (subst m.terms u)) ?_
    intro ok
    exact (checkBetaEta_iff _ _).mpr ((checkBetaEtaSound ok).substitution m.terms)
  | .symm q =>
    let ih := q.substitute m
    exact .mk (.symm ih.val) ih.property
  | .trans p q =>
    let ih := p.substitute m
    let jh := q.substitute m
    refine .mk (.trans ih.val jh.val) ?_
    intro ok
    simp only [check, Bool.and_eq_true] at ok |-
    exact .intro (ih.property ok.1) (jh.property ok.2)
  | .congr body q =>
    let ih := q.substitute m
    simp only [Equational.Fact.substitute]
    rw [substInstantiate, substInstantiate]
    exact .mk (.congr (subst (Substitution.lift _ m.terms) body) ih.val) ih.property
  | .history q => exact .mk (.history (.transport m q)) (fun _ => rfl)
  | .freshCongr p q r =>
    let ih := p.substitute m
    let jh := q.substitute m
    let kh := r.substitute m
    refine .mk (.freshCongr ih.val jh.val kh.val) ?_
    intro ok
    simp only [check, Bool.and_eq_true] at ok |-
    exact .intro (.intro (ih.property ok.1.1) (jh.property ok.1.2)) (kh.property ok.2)
termination_by structural p

theorem FactTree.substituteAccepted {G H} {g : Scoped.History S N G} {h : Scoped.History S N H}
    {fs f} (p : FactTree g fs f) (m : Scoped.History.Map g h) (ok : p.check = true) :
    (p.substitute m).val.check = true := (p.substitute m).property ok

private def FactTree.castIndex {G} {hist : Scoped.History S N G} {fs fs' f f'}
    (hfs : fs' = fs) (hf : f' = f) (p : FactTree hist fs f) :
    FactTree hist fs' f' := by
  subst fs'
  subst f'
  exact p

private theorem FactTree.castIndex_check {G} {hist : Scoped.History S N G} {fs fs' f f'}
    (hfs : fs' = fs) (hf : f' = f) (p : FactTree hist fs f) :
    (p.castIndex hfs hf).check = p.check := by
  subst fs'
  subst f'
  rfl

private theorem FactTree.castIndex_heq {G} {hist : Scoped.History S N G} {fs fs' f f'}
    (hfs : fs' = fs) (hf : f' = f) (p : FactTree hist fs f) :
    HEq (p.castIndex hfs hf) p := by
  subst fs'
  subst f'
  rfl

def FactTree.world {P Q G H} {h : History S N P G} {k : History S N Q H}
    {fs f} (p : FactTree h.terms fs f) (m : WorldMap h k) :
    {q : FactTree k.terms (fs.map (Equational.Fact.substitute m.terms)) (f.substitute m.terms) //
      p.check = true -> q.check = true} := by
  let generic := by
    have result := p.substitute m.termScope
    rw [m.termScopeTerms] at result
    exact result
  cases m with
  | identity =>
    have hfs : fs.map (Equational.Fact.substitute Term.var) = fs :=
      List.map_id'' (fun fact => fact.substituteIdentity) fs
    have hmap : fs.map (Equational.Fact.substitute (WorldMap.identity h).terms) = fs := by
      simpa only [WorldMap.terms] using hfs
    have hf : f.substitute (WorldMap.identity h).terms = f := by
      simpa only [WorldMap.terms] using f.substituteIdentity
    let q := p.castIndex hmap hf
    refine .mk q ?_
    intro accepted
    rw [FactTree.castIndex_check]
    exact accepted
  | assignTerm _ _ | assignPredicate _ _ | dropOrdinary _ _ | dropFresh _ _ _
  | dropPredicate _ _ | liftOrdinary _ _ | liftFresh _ _ _ | liftPredicate _ _
  | compose _ _ =>
    exact generic

def ConflictTree.world {P Q G H} {h : History S N P G} {k : History S N Q H}
    {fs} (p : ConflictTree h.terms fs) (m : WorldMap h k) :
    {q : ConflictTree k.terms (fs.map (Equational.Fact.substitute m.terms)) //
      p.check = true -> q.check = true} :=
  .mk (.mk p.sort p.allowed (subst m.terms p.term) (p.evidence.world m).val)
    (p.evidence.world m).property

private def InstanceTree.castIndex {P G h fs fs' a a' b b'}
    (hfs : fs' = fs) (ha : a' = a) (hb : b' = b)
    (p : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b) :
    InstanceTree h fs' a' b' := by
  subst fs'
  subst a'
  subst b'
  exact p

private theorem InstanceTree.castIndex_check {P G h fs fs' a a' b b'}
    (hfs : fs' = fs) (ha : a' = a) (hb : b' = b)
    (p : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b) :
    (p.castIndex hfs ha hb).check = p.check := by
  subst fs'
  subst a'
  subst b'
  rfl

private theorem InstanceTree.castIndex_heq {P G h fs fs' a a' b b'}
    (hfs : fs' = fs) (ha : a' = a) (hb : b' = b)
    (p : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b) :
    HEq (p.castIndex hfs ha hb) p := by
  subst fs'
  subst a'
  subst b'
  rfl

private def InstanceTree.worldGeneric {P Q G H} {h : History S N P G} {k : History S N Q H}
    {fs a b} (p : InstanceTree h fs a b) (m : WorldMap h k) :
    {q : InstanceTree k (fs.map (Equational.Fact.substitute m.terms)) (m.apply a) (m.apply b) //
      p.check = true -> q.check = true} := by
  cases p with
  | substitute body sigma tau labels equal =>
    let values := fun {s} (v : Var _ s) => (equal v).world m
    let result := InstanceTree.substitute body
      (Logic.HigherOrder.Quantified.composeSubstitution sigma m.terms)
      (Logic.HigherOrder.Quantified.composeSubstitution tau m.terms)
      (Replacement.compose labels m.terms m.predicates) (fun v => (values v).val)
    have ok : (InstanceTree.substitute body sigma tau labels equal).check = true -> result.check = true := by
      intro accepted
      apply (allVars_iff _ _).mpr
      intro s v
      exact (values v).property ((allVars_iff _ _).mp accepted v)
    simp only [WorldMap.apply]
    rw [Formula.actionComposition, Formula.actionComposition]
    exact .mk result ok

/-- Instance transport computes new substitutions, captures and fact
    certificates. No proof-existence or choice operation produces the data. -/
def InstanceTree.world {P Q G H} {h : History S N P G} {k : History S N Q H}
    {fs a b} (p : InstanceTree h fs a b) (m : WorldMap h k) :
    {q : InstanceTree k (fs.map (Equational.Fact.substitute m.terms)) (m.apply a) (m.apply b) //
      p.check = true -> q.check = true} := by
  let generic := p.worldGeneric m
  cases m with
  | identity =>
    have hfs : fs.map (Equational.Fact.substitute Term.var) = fs :=
      List.map_id'' (fun fact => fact.substituteIdentity) fs
    have hmap : fs.map (Equational.Fact.substitute (WorldMap.identity h).terms) = fs := by
      simpa only [WorldMap.terms] using hfs
    have ha : (WorldMap.identity h).apply a = a := by
      change (a.substitute Term.var).replace (Replacement.identity _ _) = a
      rw [Formula.substituteIdentity, Formula.replaceIdentity]
    have hb : (WorldMap.identity h).apply b = b := by
      change (b.substitute Term.var).replace (Replacement.identity _ _) = b
      rw [Formula.substituteIdentity, Formula.replaceIdentity]
    let q := InstanceTree.castIndex hmap ha hb p
    refine .mk q ?_
    intro accepted
    rw [InstanceTree.castIndex_check]
    exact accepted
  | assignTerm _ _ | assignPredicate _ _ | dropOrdinary _ _ | dropFresh _ _ _
  | dropPredicate _ _ | liftOrdinary _ _ | liftFresh _ _ _ | liftPredicate _ _
  | compose _ _ =>
    exact generic

theorem InstanceTree.worldAccepted {P Q G H} {h : History S N P G} {k : History S N Q H}
    {fs a b} (p : InstanceTree h fs a b) (m : WorldMap h k) (ok : p.check = true) :
    (p.world m).val.check = true := (p.world m).property ok

theorem FactTree.worldIdentity {P G} {h : History S N P G} {fs f}
    (p : FactTree h.terms fs f) :
    HEq (p.world (.identity h)).val p := by
  unfold FactTree.world
  dsimp only
  exact FactTree.castIndex_heq _ _ p

theorem FactTree.worldIdentity_check {P G} {h : History S N P G} {fs f}
    (p : FactTree h.terms fs f) : (p.world (.identity h)).val.check = p.check := by
  unfold FactTree.world
  dsimp only
  exact FactTree.castIndex_check _ _ p

theorem InstanceTree.worldIdentity {P G} {h : History S N P G} {fs a b}
    (p : InstanceTree h fs a b) :
    HEq (p.world (.identity h)).val p := by
  unfold InstanceTree.world
  dsimp only
  exact InstanceTree.castIndex_heq _ _ _ p

theorem InstanceTree.worldIdentity_check {P G} {h : History S N P G} {fs a b}
    (p : InstanceTree h fs a b) : (p.world (.identity h)).val.check = p.check := by
  unfold InstanceTree.world
  dsimp only
  exact InstanceTree.castIndex_check _ _ _ p

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
