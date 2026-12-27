import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Consumer

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

private theorem contextCastHEq {P G} {h : History S N P G} {g d a}
    (p : Tree .full h g a) (eq : g = d) :
    HEq (Eq.ndrec (motive := fun ctx => Tree .full h ctx a) p eq) p := by
  cases eq
  rfl

private theorem transportCastHEq {P Q G H} {h : History S N P G} {k : History S N Q H}
    {g d a} (p : Tree .full h g a) (eq : g = d) (m : WorldMap h k) :
    HEq ((Eq.ndrec (motive := fun ctx => Tree .full h ctx a) p eq).transport m).tree
      (p.transport m).tree := by
  cases eq
  rfl

/-- Recursive consumer identity routing commutes with every legal world map,
    including captured predicate replacement. Heterogeneous equality accounts
    only for the two context append casts; the certificate data agrees. -/
theorem Tree.consumerIdentityTransport {P Q G H} {h : History S N P G} {k : History S N Q H}
    {g a} (p : Tree .full h g a) (m : WorldMap h k) :
    HEq ((p.consumerCut .id .head).tree.transport m).tree
      ((p.transport m).tree.consumerCut .id .head).tree := by
  have left := congrArg (fun q : Tree .full h (g ++ []) a => (q.transport m).tree)
    p.consumerIdentity
  exact (heq_of_eq left).trans ((transportCastHEq p (List.append_nil g).symm m).trans
    ((contextCastHEq (p.transport m).tree (List.append_nil _).symm).symm.trans
      (heq_of_eq (p.transport m).tree.consumerIdentity.symm)))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
