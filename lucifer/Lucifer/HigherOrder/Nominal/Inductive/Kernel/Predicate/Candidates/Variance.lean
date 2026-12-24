import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Relation

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

mutual
  theorem map {G} (a : Template S N P G) {v z : Valuation S N P}
      (related : a.CandidateRelated v z) :
      Included (interpret v a) (interpret z a) := by
    match a with
    | .hole i args => exact fun {_H} _ _ _ h => related _ _ _ h
    | .fixed a => exact fun {_H} _ _ _ h => h
    | .tensor a b =>
      apply closeMono
      intro H w args g h
      let .intro d (.intro e (.intro eq (.intro hd he))) := h
      exact .intro d (.intro e (.intro eq (.intro (map a related.left w args d hd) (map b related.right w args e he))))
    | .conj a b => exact fun {_H} w args g h => .intro (map a related.left w args g h.left) (map b related.right w args g h.right)
    | .plus a b =>
      apply closeMono
      intro H w args g h
      exact h.elim (fun h => .inl (map a related.left w args g h)) (fun h => .inr (map b related.right w args g h))
    | .lolli a b =>
      apply closeMono
      intro H w args g h J future sigma legal d hd
      exact map b related.right future _ _ (h future sigma legal d (map a related.left future _ d hd))
    | .bang a =>
      apply closeMono
      exact fun {_H} w args g h => .intro h.left (map a related w args g h.right)
    | .all s a =>
      apply closeMono
      intro H w args g h J future sigma legal t
      exact map a related future _ _ (h future sigma legal t)
    | .ex s a =>
      apply closeMono
      intro H w args g h
      let .intro t ht := h
      exact .intro t (map a related w _ g ht)
    | .nabla s allowed a =>
      apply closeMono
      intro H w args g h
      let .intro bodies (.intro d (.intro eq hd)) := h
      exact .intro bodies (.intro d (.intro eq (map a related _ _ _ hd)))
    | .mu b args =>
      intro H w a g input x eligible pre
      apply input x eligible
      intro J future sigma d h
      exact pre future sigma d (definitionMap b related (x := x) (y := x)
        (fun {_H} _ _ _ h => h) future sigma d h)

  theorem definitionMap {K G} (b : Definition S N P K G) {v z : Valuation S N P}
      (related : b.CandidateRelated v z)
      {x y : Phase.Predicate S N K} (xy : Included x y) :
      Included (interpretDefinition v b x) (interpretDefinition z b y) := by
    match b with
    | .recur args => exact fun {_H} _ _ _ h => xy _ _ _ h
    | .fixed a => exact fun {_H} w sigma g h => map a related w sigma g h
    | .tensor a b =>
      apply closeMono
      intro H w args g h
      let .intro d (.intro e (.intro eq (.intro hd he))) := h
      exact .intro d (.intro e (.intro eq (.intro (definitionMap a related.left xy w args d hd) (definitionMap b related.right xy w args e he))))
    | .conj a b => exact fun {_H} w args g h => .intro (definitionMap a related.left xy w args g h.left) (definitionMap b related.right xy w args g h.right)
    | .plus a b =>
      apply closeMono
      intro H w args g h
      exact h.elim (fun h => .inl (definitionMap a related.left xy w args g h)) (fun h => .inr (definitionMap b related.right xy w args g h))
    | .lolli a b =>
      apply closeMono
      intro H w args g h J future sigma legal d hd
      exact definitionMap b related.right xy future _ _ (h future sigma legal d (map a related.left future _ d hd))
    | .bang a =>
      apply closeMono
      exact fun {_H} w args g h => .intro h.left (definitionMap a related xy w args g h.right)
    | .all s a =>
      apply closeMono
      intro H w args g h J future sigma legal t
      exact definitionMap a related xy future _ _ (h future sigma legal t)
    | .ex s a =>
      apply closeMono
      intro H w args g h
      let .intro t ht := h
      exact .intro t (definitionMap a related xy w _ g ht)
    | .nabla s allowed a =>
      apply closeMono
      intro H w args g h
      let .intro bodies (.intro d (.intro eq hd)) := h
      exact .intro bodies (.intro d (.intro eq (definitionMap a related xy _ _ _ hd)))
end

theorem variance {G} (a : Template S N P G) (signs : Directions P) (ok : a.checkVariance signs true = true)
    {v z : Valuation S N P}
    (h : Directed signs v z) : Included (interpret v a) (interpret z a) :=
  fun {_H} w sigma g input => map a ((a.candidateVarianceRelated signs h).left ok) w sigma g input

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
