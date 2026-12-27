import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConsumeSplit

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

variable {P G} {h : History S N P G} {ds g : Context S N P G} {a c : Formula S N P G}

theorem Tree.ready_tags (p : Tree .full h g a) (ok : p.check = true) :
    p.shape.reusableTags =
      if p.readyForPromotion && reusable g then some (flags g) else none := by
  cases p <;> try rfl
  case promote =>
    have legal := (Bool.and_eq_true_iff.mp ok).1
    simp only [Tree.shape, Skeleton.reusableTags, Tree.readyForPromotion, legal, Bool.and_self, ite_true]
  case facts =>
    simp only [Tree.shape, Skeleton.reusableTags, Tree.readyForPromotion, factContextReusable,
      Bool.and_self, ite_true, flags_facts]

theorem Routes.promote (q : Tree .full h ds c) (ih : Routes q) : Routes (.promote q) := by
  intro g a rest p f hp hq fp fq
  have pair := Bool.and_eq_true_iff.mp hq
  change (p.routePromotion q f (p.consumerCut q f)).tree.shape = _
  rw [Tree.shape]
  conv => rhs; rw [Skeleton.consume.eq_def]
  rw [Tree.routePromotion.eq_def, p.ready_tags hp]
  by_cases ready : (p.readyForPromotion && reusable g) = true
  . erw [dite_eq_left ready, ite_eq_left ready]
    simp only [Tree.shape, flags_append, f.erase_flags, ih p f hp pair.2 fp fq]
  . erw [dite_eq_right ready, ite_eq_right ready]
    simp only
    rw [Tree.shape_producerCut p (.exchange f.front (.promote q)) hp hq fp (.exchange _ _), f.demand_flags pair.1,
      Tree.shape, Focus.route_front, Tree.shape]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
