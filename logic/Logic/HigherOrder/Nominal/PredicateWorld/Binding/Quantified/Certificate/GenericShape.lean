import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ProducerShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Generic
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FocusShape

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

def Skeleton.generic (block : Nat -> Skeleton -> Skeleton) (p q : Skeleton) (n i : Nat) : Skeleton :=
  match p with
  | .blockR k r =>
    let side := r.width - k
    let rest := n - 1
    let inner := cut r (.exchange (.front i) q)
    let result := block (k + rest) (.exchange (.under k (.swapBlocks side rest)) inner)
    .exchange (.under k (.swapBlocks rest side)) result
  | _ => produce (.mk .nabla (.blockR 1 .id)) p (.exchange (.front i) (block n q))

variable {P G s} {allowed : List.Mem s N} {h : History S N P G}
    {g d : Context S N P G} {a : Formula S N P (s :: G)} {bodies rest : Context S N P (s :: G)}

private theorem Tree.genericRightCutFallback {c : Formula S N P (s :: G)}
    (p : Tree .full h g (.nabla s allowed a))
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d)
      c)
    (i : Focus a bodies rest)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (p.producerCut (.exchange ((i.map (Formula.nabla s allowed)).appendRight d).front
      (.blockR (bodies := bodies) (g := d) q))).tree.shape =
    Skeleton.produce (.mk .nabla (.blockR 1 .id)) p.shape
      (.exchange (.front i.index) (.blockR bodies.length q.shape)) := by
  rw [Tree.shape_producerCut _ _ hp hq free (.exchange _ _)]
  rw [Tree.shape, Focus.route_front, Focus.index_right, Focus.index_map]
  rfl

private theorem Tree.genericRightCutAux {x} {c : Formula S N P (s :: G)}
    (p : Tree .full h g x) (eq : x = .nabla s allowed a)
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d)
      c)
    (i : Focus a bodies rest)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (Tree.genericRightCut (Eq.ndrec (motive := fun j => Tree .full h g j) p eq) q i).tree.shape =
      Skeleton.generic .blockR p.shape q.shape bodies.length i.index := by
  cases p
  case facts => rename_i f _; cases f <;> cases eq
  case factR => rename_i f _ _; cases f <;> cases eq
  case blockR =>
    cases eq
    rw [Tree.genericRightCut.eq_def]
    refine (ReductionResult.shape_exchange _ _).trans ?_
    simp only [ReductionResult.shape_cast,
      Tree.shape, Permutation.route_interleave, List.length_map, List.length_append,
      Skeleton.generic, weakenTerm, i.length, Nat.add_sub_cancel]
    erw [ReductionResult.shape_cast, Tree.shape_width]
    simp only [Tree.shape, Permutation.route_interleave, List.length_append, List.length_map,
      Focus.route_front, Focus.index_right, Nat.add_sub_cancel_left]
  all_goals cases eq
  all_goals exact Tree.genericRightCutFallback _ q i hp hq free

theorem Tree.shape_genericRightCut {c : Formula S N P (s :: G)}
    (p : Tree .full h g (.nabla s allowed a))
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d)
      c)
    (i : Focus a bodies rest)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (p.genericRightCut q i).tree.shape =
      Skeleton.generic .blockR p.shape q.shape bodies.length i.index :=
  Tree.genericRightCutAux p rfl q i hp hq free

private theorem Tree.genericLeftCutFallback {c : Formula S N P G}
    (p : Tree .full h g (.nabla s allowed a))
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (i : Focus a bodies rest)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (p.producerCut (.exchange ((i.map (Formula.nabla s allowed)).appendRight d).front
      (.blockL (bodies := bodies) (g := d) q))).tree.shape =
    Skeleton.produce (.mk .nabla (.blockR 1 .id)) p.shape
      (.exchange (.front i.index) (.blockL bodies.length q.shape)) := by
  rw [Tree.shape_producerCut _ _ hp hq free (.exchange _ _)]
  rw [Tree.shape, Focus.route_front, Focus.index_right, Focus.index_map]
  rfl

private theorem Tree.genericLeftCutAux {x} {c : Formula S N P G}
    (p : Tree .full h g x) (eq : x = .nabla s allowed a)
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (i : Focus a bodies rest)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (Tree.genericLeftCut (Eq.ndrec (motive := fun j => Tree .full h g j) p eq) q i).tree.shape =
      Skeleton.generic .blockL p.shape q.shape bodies.length i.index := by
  cases p
  case facts => rename_i f _; cases f <;> cases eq
  case factR => rename_i f _ _; cases f <;> cases eq
  case blockR =>
    cases eq
    rw [Tree.genericLeftCut.eq_def]
    refine (ReductionResult.shape_exchange _ _).trans ?_
    simp only [ReductionResult.shape_cast,
      Tree.shape, Permutation.route_interleave, List.length_map, List.length_append,
      Skeleton.generic, weakenTerm, i.length, Nat.add_sub_cancel]
    erw [ReductionResult.shape_cast, Tree.shape_width]
    simp only [Tree.shape, Permutation.route_interleave, List.length_append, List.length_map,
      Focus.route_front, Focus.index_right, Nat.add_sub_cancel_left]
  all_goals cases eq
  all_goals exact Tree.genericLeftCutFallback _ q i hp hq free

theorem Tree.shape_genericLeftCut {c : Formula S N P G}
    (p : Tree .full h g (.nabla s allowed a))
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (i : Focus a bodies rest)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) :
    (p.genericLeftCut q i).tree.shape =
      Skeleton.generic .blockL p.shape q.shape bodies.length i.index :=
  Tree.genericLeftCutAux p rfl q i hp hq free

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
