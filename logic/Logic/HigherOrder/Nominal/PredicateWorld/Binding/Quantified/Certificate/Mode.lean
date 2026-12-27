import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tree

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Reclassify data without hiding or deleting cuts. Reclassification to free
    mode may reject; absence of cuts is a separate checked precondition. -/
def Tree.reclassify (next : Mode) {mode P G} {h : History S N P G} {g c} :
    Tree mode h g c -> Tree next h g c
  | .id => .id
  | .oneR => .oneR
  | .topR => .topR
  | .zeroL => .zeroL
  | .oneL p => .oneL (p.reclassify next)
  | .tensorL p => .tensorL (p.reclassify next)
  | .lolliR p => .lolliR (p.reclassify next)
  | .withL1 p => .withL1 (p.reclassify next)
  | .withL2 p => .withL2 (p.reclassify next)
  | .plusR1 p => .plusR1 (p.reclassify next)
  | .plusR2 p => .plusR2 (p.reclassify next)
  | .derelict p => .derelict (p.reclassify next)
  | .weaken p => .weaken (p.reclassify next)
  | .contract p => .contract (p.reclassify next)
  | .promote p => .promote (p.reclassify next)
  | .allR p => .allR (p.reclassify next)
  | .exL p => .exL (p.reclassify next)
  | .allPredR p => .allPredR (p.reclassify next)
  | .exPredL p => .exPredL (p.reclassify next)
  | .blockR p => .blockR (p.reclassify next)
  | .blockL p => .blockL (p.reclassify next)
  | .allL value p => .allL value (p.reclassify next)
  | .exR value p => .exR value (p.reclassify next)
  | .allPredL value p => .allPredL value (p.reclassify next)
  | .exPredR value p => .exPredR value (p.reclassify next)
  | .factL value p => .factL value (p.reclassify next)
  | .contractFact value p => .contractFact value (p.reclassify next)
  | .exchange value p => .exchange value (p.reclassify next)
  | .factR value p => .factR value (p.reclassify next)
  | .rewrite value p => .rewrite value (p.reclassify next)
  | .tensorR p q => .tensorR (p.reclassify next) (q.reclassify next)
  | .lolliL p q => .lolliL (p.reclassify next) (q.reclassify next)
  | .withR p q => .withR (p.reclassify next) (q.reclassify next)
  | .plusL p q => .plusL (p.reclassify next) (q.reclassify next)
  | .cut p q => .cut (p.reclassify next) (q.reclassify next)
  | .facts p => .facts p
  | .absurdFacts p => .absurdFacts p

theorem Tree.reclassifyHasCut {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) (next : Mode) : (p.reclassify next).hasCut = p.hasCut := by
  induction p <;> simp only [reclassify, hasCut, *]

theorem Tree.reclassifyCheckOfNoCut {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) (next : Mode) (no : p.hasCut = false) :
    (p.reclassify next).check = p.check := by
  induction p <;> simp_all only [reclassify, hasCut, check, Bool.or_eq_false_iff,
    Bool.true_eq_false]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
