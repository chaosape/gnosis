import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.EqualityRules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFacts
variable {S : Signature} {N : List (Ty S.arity)} {P G} {w : World S N P G}
variable {mode : Mode} {g d : Context S N P G} {a b c : Formula S N P G}

/-- Bring one linear occurrence across the pure prefix, preserving multiplicity. -/
theorem expose (p : Derives mode w (a :: g) c) :
    Quantified.Derives mode w.history (a :: w.facts.map Formula.fact ++ g) c :=
  .exchange List.perm_middle p

theorem conceal (p : Quantified.Derives mode w.history (a :: w.facts.map Formula.fact ++ g) c) :
    Derives mode w (a :: g) c := .exchange List.perm_middle.symm p

theorem exchange (perm : g.Perm d) (p : Derives mode w g c) : Derives mode w d c :=
  .exchange (perm.append_left _) p

theorem mergeFacts (p : Quantified.Derives mode w.history
    ((w.facts.map Formula.fact ++ g) ++ (w.facts.map Formula.fact ++ d)) c) : Derives mode w (g ++ d) c := by
  apply Quantified.Derives.contractFacts w.facts
  apply Quantified.Derives.exchange _ p
  have middle : (g ++ w.facts.map Formula.fact).Perm (w.facts.map Formula.fact ++ g) := List.perm_append_comm
  simpa only [List.append_assoc] using (middle.append_right d).append_left (w.facts.map Formula.fact)

theorem oneRight : Derives mode w [] (.fixed .one) := Quantified.Derives.dropFacts _ .oneR

theorem oneLeft (p : Derives mode w g c) : Derives mode w (.fixed .one :: g) c := conceal (.oneL p)

theorem tensorRight (p : Derives mode w g a) (q : Derives mode w d b) :
    Derives mode w (g ++ d) (.tensor a b) := mergeFacts (.tensorR p q)

theorem tensorLeft (p : Derives mode w (a :: b :: g) c) : Derives mode w (.tensor a b :: g) c := by
  apply conceal
  apply Quantified.Derives.tensorL
  exact .exchange (List.Perm.cons a List.perm_middle) (expose p)

theorem lolliRight (p : Derives mode w (a :: g) b) : Derives mode w g (.lolli a b) := .lolliR (expose p)

theorem lolliLeft (p : Derives mode w g a) (q : Derives mode w (b :: d) c) :
    Derives mode w (.lolli a b :: g ++ d) c := by
  have result := Quantified.Derives.lolliL p (expose q)
  apply mergeFacts (g := .lolli a b :: g) (d := d)
  exact .exchange (List.perm_middle.symm.append_right _) result

theorem withLeft1 (p : Derives mode w (a :: g) c) : Derives mode w (.conj a b :: g) c := conceal (.withL1 (expose p))
theorem withLeft2 (p : Derives mode w (b :: g) c) : Derives mode w (.conj a b :: g) c := conceal (.withL2 (expose p))
theorem plusLeft (p : Derives mode w (a :: g) c) (q : Derives mode w (b :: g) c) :
    Derives mode w (.plus a b :: g) c := conceal (.plusL (expose p) (expose q))
theorem zeroLeft : Derives mode w (.fixed .zero :: g) c := conceal .zeroL

theorem promotion (r : Reusable g) (p : Derives mode w g a) : Derives mode w g (.bang a) :=
  .promote ((Reusable.facts w.facts).append r) p

theorem dereliction (p : Derives mode w (a :: g) c) : Derives mode w (.bang a :: g) c := conceal (.derelict (expose p))
theorem weakening (p : Derives mode w g c) : Derives mode w (.bang a :: g) c := conceal (.weaken p)
theorem contraction (p : Derives mode w (.bang a :: .bang a :: g) c) : Derives mode w (.bang a :: g) c := by
  apply conceal
  apply Quantified.Derives.contract
  exact .exchange (List.Perm.cons _ List.perm_middle) (expose p)

theorem allLeft {s} {a : Formula S N P (s :: G)} (t : Term S G s)
    (p : Derives mode w (a.instantiateTerm t :: g) c) : Derives mode w (.all s a :: g) c := conceal (.allL t (expose p))

theorem existsLeft {s} {a : Formula S N P (s :: G)}
    (p : Derives mode (w.ordinary s) (a :: weakenTerm s g)
      (c.substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s))) :
    Derives mode w (.ex s a :: g) c := by
  apply conceal
  apply Quantified.Derives.exL
  change Quantified.Derives mode _ (a :: weakenTerm s (w.facts.map Formula.fact ++ g)) _
  simpa only [List.cons_append, World.ordinary, weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute] using expose p

theorem blockRight {s} {allowed : List.Mem s N} {bs : Context S N P (s :: G)} {b : Formula S N P (s :: G)}
    (p : Derives mode (w.fresh s allowed) (bs ++ weakenTerm s g) b) :
    Derives mode w (bs.map (.nabla s allowed) ++ g) (.nabla s allowed b) := by
  have moved : Quantified.Derives mode (.fresh s allowed w.history)
      (bs ++ weakenTerm s (w.facts.map Formula.fact ++ g)) b := by
    apply Quantified.Derives.exchange _ p
    simp only [World.fresh, weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute]
    simpa only [List.append_assoc, weakenTerm, List.map_map, Function.comp_def, Formula.factSubstitute] using (@List.perm_append_comm _ (weakenTerm s (w.facts.map Formula.fact)) bs).append_right (weakenTerm s g)
  apply Quantified.Derives.exchange _ (Quantified.Derives.blockR moved)
  simpa only [List.append_assoc] using (@List.perm_append_comm _ (bs.map (.nabla s allowed)) (w.facts.map Formula.fact)).append_right g

theorem blockLeft {s} {allowed : List.Mem s N} {bs : Context S N P (s :: G)}
    (p : Derives mode (w.fresh s allowed) (bs ++ weakenTerm s g)
      (c.substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s))) :
    Derives mode w (bs.map (.nabla s allowed) ++ g) c := by
  have moved : Quantified.Derives mode (.fresh s allowed w.history)
      (bs ++ weakenTerm s (w.facts.map Formula.fact ++ g)) (c.substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s)) := by
    apply Quantified.Derives.exchange _ p
    simp only [World.fresh, weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute]
    simpa only [List.append_assoc, weakenTerm, List.map_map, Function.comp_def, Formula.factSubstitute] using (@List.perm_append_comm _ (weakenTerm s (w.facts.map Formula.fact)) bs).append_right (weakenTerm s g)
  apply Quantified.Derives.exchange _ (Quantified.Derives.blockL moved)
  simpa only [List.append_assoc] using (@List.perm_append_comm _ (bs.map (.nabla s allowed)) (w.facts.map Formula.fact)).append_right g

theorem factRight {f : Equational.Fact S N G} (pf : w.Proves f) (p : CutFree w g (.fixed .one)) : CutFree w g (.fact f) := by
  have result := cutAdmissible p (oneLeft (fact pf))
  simpa only [List.append_nil] using result

theorem factLeft (f : Equational.Fact S N G) (p : Derives mode w g c) : Derives mode w (.fact f :: g) c := conceal (.factL f p)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFacts
