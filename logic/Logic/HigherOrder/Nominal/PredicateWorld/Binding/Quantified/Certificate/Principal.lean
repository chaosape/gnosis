import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Instances
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Exchange
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Reusable

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Isolate the checked exponential cases so their equations do not require
    expanding every branch of the dependent principal-cut matcher. -/
def Tree.reducePromotion {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (.bang a :: d) c) :
    {target : Tree .full h (g ++ d) c //
      (Tree.cut (.promote p) q).check = true -> target.check = true} := by
  match q with
  | .derelict q =>
    exact .mk (.cut p q) (by
      simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
      exact fun ok => .intro ok.1.2 ok.2)
  | .weaken q =>
    if legal : reusable g = true then
      let result := Tree.weakenReusable g legal q
      exact .mk result.tree (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => result.acceptance ok.2)
    else exact .mk (.cut (.promote p) (.weaken q)) (fun ok => ok)
  | .contract q =>
    if legal : reusable g = true then
      let first := Tree.cut (.promote p) q
      let second := Tree.cut (.promote p) (Tree.exchange (Permutation.pullFront _ g d) first)
      let result := Tree.contractReusable g legal second
      exact .mk result.tree (by
        intro ok
        apply result.acceptance
        simp only [second, first, Tree.check, fullMode, Bool.true_and, legal, Bool.and_eq_true] at ok |-
        exact .intro ok.1 (.intro ok.1 ok.2))
    else exact .mk (.cut (.promote p) (.contract q)) (fun ok => ok)
  | other => exact .mk (.cut (.promote p) other) (fun ok => ok)

/-- One local cut reduction, returning the original tree for an unsupported
    shape. This is a total computational step, not a normalization theorem.
    Predicate witnesses may themselves contain arbitrary predicate binders. -/
def Tree.reduceRoot {P G} {h : History S N P G} {g c} (source : Tree .full h g c) :
    {target : Tree .full h g c // source.check = true -> target.check = true} := by
  match source with
  | .cut p q =>
    match p, q with
    | .id, q =>
      exact .mk q (by intro ok; simpa only [Tree.check, fullMode, Bool.true_and] using ok)
    | p, .id =>
      have result : {out : Tree .full _ _ _ // p.check = true -> out.check = true} :=
        .mk p (fun ok => ok)
      simp only [Tree.check, fullMode, Bool.true_and, Bool.and_true]
      exact Eq.ndrec (motive := fun ctx =>
        {out : Tree .full h ctx _ // p.check = true -> out.check = true})
        result (List.append_nil _).symm
    | .oneR, .oneL q =>
      exact .mk q (by intro ok; simpa only [Tree.check, fullMode, Bool.true_and] using ok)
    | .tensorR (Gamma := g) (Delta := d) p q, .tensorL (Gamma := e) r =>
      let inner := Tree.cut q (Tree.exchange (Permutation.swap _ _ e) r)
      let outer := Tree.cut p (Tree.exchange (Permutation.pullFront _ d e) inner)
      have result : {out : Tree .full _ (g ++ (d ++ e)) _ //
          ((p.check && q.check) && r.check) = true -> out.check = true} :=
        .mk outer (by
          simp only [outer, inner, Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
          exact fun ok => .intro ok.1.1 (.intro ok.1.2 ok.2))
      simp only [Tree.check, fullMode, Bool.true_and]
      exact Eq.ndrec (motive := fun ctx =>
        {out : Tree .full h ctx _ // ((p.check && q.check) && r.check) = true -> out.check = true})
        result (List.append_assoc g d e).symm
    | .lolliR (Gamma := g) p, .lolliL (Gamma := d) (Delta := e) q r =>
      let out := Tree.exchange ((Permutation.appendComm d g).appendRight e)
        (Tree.cut (Tree.cut q p) r)
      have result : {target : Tree .full _ ((g ++ d) ++ e) _ //
          (p.check && (q.check && r.check)) = true -> target.check = true} :=
        .mk out (by
          simp only [out, Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
          exact fun ok => .intro (.intro ok.2.1 ok.1) ok.2.2)
      simp only [Tree.check, fullMode, Bool.true_and]
      exact Eq.ndrec (motive := fun ctx =>
        {out : Tree .full h ctx _ // (p.check && (q.check && r.check)) = true -> out.check = true})
        result (List.append_assoc g d e)
    | .withR p _, .withL1 q =>
      exact .mk (.cut p q) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1.1 ok.2)
    | .withR _ p, .withL2 q =>
      exact .mk (.cut p q) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1.2 ok.2)
    | .plusR1 p, .plusL q _ =>
      exact .mk (.cut p q) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1 ok.2.1)
    | .plusR2 p, .plusL _ q =>
      exact .mk (.cut p q) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1 ok.2.2)
    | .promote p, q => exact p.reducePromotion q
    | .allR p, .allL t q =>
      exact .mk (.cut (p.universalTermInstance t).tree q) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ((p.universalTermInstance t).acceptance ok.1) ok.2)
    | .exR t p, .exL q =>
      exact .mk (.cut p (q.existentialTermInstance t).tree) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1 ((q.existentialTermInstance t).acceptance ok.2))
    | .allPredR p, .allPredL v q =>
      exact .mk (.cut (p.universalPredicateInstance v).tree q) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ((p.universalPredicateInstance v).acceptance ok.1) ok.2)
    | .exPredR v p, .exPredL q =>
      exact .mk (.cut p (q.existentialPredicateInstance v).tree) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1 ((q.existentialPredicateInstance v).acceptance ok.2))
    | p, q => exact .mk (.cut p q) (fun ok => ok)
  | other => exact .mk other (fun ok => ok)

theorem Tree.reduceRootAccepted {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (ok : p.check = true) :
    p.reduceRoot.val.check = true := p.reduceRoot.property ok

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
