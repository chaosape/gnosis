import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Producer

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- A principal generic cut opens both blocks in the same fresh history.
    Only the selected body is cut; every other generic and linear resource
    is reassembled through explicit exchange. -/
def Tree.genericRightCut {P G s} {allowed : List.Mem s N} {h : History S N P G}
    {g d : Context S N P G} {a c : Formula S N P (s :: G)}
    {bodies rest : Context S N P (s :: G)}
    (p : Tree .full h g (.nabla s allowed a))
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d) c)
    (focus : Focus a bodies rest) :
    ReductionResult h (g ++ (rest.map (.nabla s allowed) ++ d)) (.nabla s allowed c)
      (p.check && q.check) := by
  match p with
  | .blockR (bodies := source) (g := side) p =>
    let inner := Tree.cut p (.exchange (focus.appendRight (weakenTerm s d)).front q)
    have routed : ReductionResult (.fresh s allowed h)
        ((source ++ rest) ++ (weakenTerm s side ++ weakenTerm s d)) c (p.check && q.check) :=
      .mk (.exchange (Permutation.interleave source (weakenTerm s side) rest (weakenTerm s d)) inner) (by
        simp only [inner, Tree.check, fullMode, Bool.true_and]
        exact fun ok => ok)
    let adjusted := routed.castContext (show
        (source ++ rest) ++ (weakenTerm s side ++ weakenTerm s d) =
          (source ++ rest) ++ weakenTerm s (side ++ d) from by
      simp only [weakenTerm, List.map_append])
    have closed : ReductionResult h ((source ++ rest).map (.nabla s allowed) ++ (side ++ d))
        (.nabla s allowed c) (p.check && q.check) :=
      .mk (.blockR (bodies := source ++ rest) (g := side ++ d) adjusted.tree) adjusted.acceptance
    let split := closed.castContext (by rw [List.map_append])
    exact split.exchange (Permutation.interleave (source.map (.nabla s allowed))
      (rest.map (.nabla s allowed)) side d)
  | other =>
    let selected := (focus.map (Formula.nabla s allowed)).appendRight d
    exact other.producerCut (.exchange selected.front (.blockR (bodies := bodies) (g := d) q))

def Tree.genericLeftCut {P G s} {allowed : List.Mem s N} {h : History S N P G}
    {g d : Context S N P G} {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies rest : Context S N P (s :: G)}
    (p : Tree .full h g (.nabla s allowed a))
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (focus : Focus a bodies rest) :
    ReductionResult h (g ++ (rest.map (.nabla s allowed) ++ d)) c (p.check && q.check) := by
  match p with
  | .blockR (bodies := source) (g := side) p =>
    let inner := Tree.cut p (.exchange (focus.appendRight (weakenTerm s d)).front q)
    have routed : ReductionResult (.fresh s allowed h)
        ((source ++ rest) ++ (weakenTerm s side ++ weakenTerm s d)) _ (p.check && q.check) :=
      .mk (.exchange (Permutation.interleave source (weakenTerm s side) rest (weakenTerm s d)) inner) (by
        simp only [inner, Tree.check, fullMode, Bool.true_and]
        exact fun ok => ok)
    let adjusted := routed.castContext (show
        (source ++ rest) ++ (weakenTerm s side ++ weakenTerm s d) =
          (source ++ rest) ++ weakenTerm s (side ++ d) from by
      simp only [weakenTerm, List.map_append])
    have closed : ReductionResult h ((source ++ rest).map (.nabla s allowed) ++ (side ++ d))
        c (p.check && q.check) :=
      .mk (.blockL (bodies := source ++ rest) (g := side ++ d) adjusted.tree) adjusted.acceptance
    let split := closed.castContext (by rw [List.map_append])
    exact split.exchange (Permutation.interleave (source.map (.nabla s allowed))
      (rest.map (.nabla s allowed)) side d)
  | other =>
    let selected := (focus.map (Formula.nabla s allowed)).appendRight d
    exact other.producerCut (.exchange selected.front (.blockL (bodies := bodies) (g := d) q))

theorem Tree.genericRightCutAccepted {P G s} {allowed : List.Mem s N} {h : History S N P G}
    {g d} {a c : Formula S N P (s :: G)} {bodies rest}
    (p : Tree .full h g (.nabla s allowed a))
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d) c)
    (focus : Focus a bodies rest) (hp : p.check = true) (hq : q.check = true) :
    (p.genericRightCut q focus).tree.check = true :=
  (p.genericRightCut q focus).acceptance (by rw [hp, hq]; rfl)

theorem Tree.genericLeftCutAccepted {P G s} {allowed : List.Mem s N} {h : History S N P G}
    {g d} {a : Formula S N P (s :: G)} {c : Formula S N P G} {bodies rest}
    (p : Tree .full h g (.nabla s allowed a))
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (focus : Focus a bodies rest) (hp : p.check = true) (hq : q.check = true) :
    (p.genericLeftCut q focus).tree.check = true :=
  (p.genericLeftCut q focus).acceptance (by rw [hp, hq]; rfl)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
