import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.OperationShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IdentityExpansion
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportShape

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- What a principal consumer can demand through a chain of rewrites.
    The three nullary heads share a rewrite plan but expand differently. -/
structure Demand where
  plan : HeadPlan
  expansion : Skeleton

def demand {P G} : Formula S N P G -> Demand
  | .fixed .one => .mk .same (.oneL .oneR)
  | .fixed .top => .mk .same (.topR 1)
  | .fixed .zero => .mk .same (.zeroL 0)
  | .fixed (.equal _ _) | .fixed (.fresh _ _ _ _) => .mk .fact .id
  | .tensor _ _ => .mk .tensor (.tensorL (.tensorR .id .id))
  | .lolli _ _ => .mk .lolli (.lolliR (.exchange .swap (.lolliL .id .id)))
  | .conj _ _ => .mk .conj (.withR (.withL1 .id) (.withL2 .id))
  | .plus _ _ => .mk .plus (.plusL (.plusR1 .id) (.plusR2 .id))
  | .bang _ => .mk .bang (.promote [true] (.derelict .id))
  | .all _ _ => .mk .all (.allR (.allL .id))
  | .allPred _ _ => .mk .allPred (.allPredR (.allPredL .id))
  | .ex _ _ => .mk .ex (.exL (.exR .id))
  | .exPred _ _ => .mk .exPred (.exPredL (.exPredR .id))
  | .nabla _ _ _ => .mk .nabla (.blockR 1 .id)
  | _ => .mk .other .id

theorem demand_fact {P G} (f : Equational.Fact S N G) :
    demand (P := P) (.fact f) = .mk .fact .id := by cases f <;> rfl

theorem demand_plan {P G} (a : Formula S N P G) :
    (demand a).plan = formulaHeadPlan a := by
  cases a <;> try rfl
  case fixed b => cases b <;> rfl

theorem demand_substitute {P G H} (a : Formula S N P G) (sigma : Substitution S G H) :
    demand (a.substitute sigma) = demand a := by
  cases a <;> try rfl
  case fixed b => cases b <;> rfl

theorem InstanceTree.demand_eq {P G h fs a b} (e : InstanceTree (S := S) (N := N)
    (P := P) (G := G) h fs a b) : demand a = demand b := by
  cases e with
  | substitute body sigma tau labels equal =>
    cases body <;> try rfl
    case fixed x => cases x <;> rfl
    case pred i args =>
      change demand ((labels i).openArguments _) = demand ((labels i).openArguments _)
      simp only [Formula.openArguments, demand_substitute]

theorem Tree.shape_expand {P G} (h : History S N P G) (a : Formula S N P G) :
    (Tree.expandIdentity h a).tree.shape = (demand a).expansion := by
  cases a <;> try rfl
  case fixed b => cases b <;> rfl
  all_goals
    simp only [Tree.expandIdentity, TransportResult.allR, TransportResult.allPredR,
      TransportResult.exL, TransportResult.exPredL, Tree.shape, demand]
    apply congrArg
    exact (TransportResult.shape_reindex _ _ _ _ _).trans rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
