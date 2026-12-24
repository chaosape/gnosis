import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Equality
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Reindex

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (composeSubstitution liftSubstitution)
variable {S : Signature} {N K L G : List (Ty S.arity)}

theorem productRespectful {x y : Predicate S N K} (hx : Respectful x) (hy : Respectful y) :
    Respectful (product x y) := by
  intro G w a b related g h
  let .intro d (.intro e (.intro eq (.intro hd he))) := h
  exact .intro d (.intro e (.intro eq (.intro (hx w a b related d hd) (hy w a b related e he))))

theorem meetRespectful {x y : Predicate S N K} (hx : Respectful x) (hy : Respectful y) :
    Respectful (meet x y) := fun w a b related g h =>
      .intro (hx w a b related g h.left) (hy w a b related g h.right)

theorem unionRespectful {x y : Predicate S N K} (hx : Respectful x) (hy : Respectful y) :
    Respectful (union x y) := fun w a b related g h => h.elim
      (fun h => .inl (hx w a b related g h)) (fun h => .inr (hy w a b related g h))

theorem reusableRespectful {x : Predicate S N K} (hx : Respectful x) : Respectful (reusable x) :=
  fun w a b related g h => .intro h.left (hx w a b related g h.right)

theorem arrowRespectful {x y : Predicate S N K} (hx : Respectful x) (hy : Respectful y) :
    Respectful (arrow x y) := by
  intro G w a b related g h H v sigma legal d hd
  have rel : ArgsEqual v (composeSubstitution a sigma) (composeSubstitution b sigma) :=
    ArgsEqual.transport related sigma legal
  exact hy v _ _ rel _ (h v sigma legal d (hx v _ _ (ArgsEqual.symm rel) d hd))

theorem everyRespectful {s} {x : Predicate S N (s :: K)} (hx : Respectful x) : Respectful (every x) := by
  intro G w a b related g h H v sigma legal t
  exact hx v _ _ (ArgsEqual.extend (ArgsEqual.transport related sigma legal) t) _ (h v sigma legal t)

theorem someRespectful {s} {x : Predicate S N (s :: K)} (hx : Respectful x) : Respectful (some x) := by
  intro G w a b related g h
  let .intro t ht := h
  exact .intro t (hx w _ _ (ArgsEqual.extend related t) g ht)

theorem blockRespectful {s} (allowed : List.Mem s N) {x : Predicate S N (s :: K)}
    (hx : Respectful x) : Respectful (block allowed x) := by
  intro G w a b related g h
  let .intro bodies (.intro d (.intro eq hd)) := h
  exact .intro bodies (.intro d (.intro eq (hx (w.fresh s allowed) _ _ (related.fresh s allowed) _ hd)))

theorem reindexRespectful (sigma : Substitution S K L) {x : Predicate S N K}
    (hx : Respectful x) : Respectful (reindex sigma x) :=
  fun w _a _b related g h => hx w _ _ (related.precompose sigma) g h

namespace EqualityCandidate
variable {a b : Positive.Formula S N K} {x y : Predicate S N K}

theorem tensor (hx : EqualityCandidate a x) (hy : EqualityCandidate b y) :
    EqualityCandidate (.tensor a b) (Phase.tensor x y) :=
  .mk (hx.toCandidate.tensor hy.toCandidate) (closeRespectful (productRespectful hx.respectful hy.respectful))

theorem conj (hx : EqualityCandidate a x) (hy : EqualityCandidate b y) :
    EqualityCandidate (.conj a b) (meet x y) :=
  .mk (hx.toCandidate.conj hy.toCandidate) (meetRespectful hx.respectful hy.respectful)

theorem plus (hx : EqualityCandidate a x) (hy : EqualityCandidate b y) :
    EqualityCandidate (.plus a b) (Phase.plus x y) :=
  .mk (hx.toCandidate.plus hy.toCandidate) (closeRespectful (unionRespectful hx.respectful hy.respectful))

theorem lolli (hx : EqualityCandidate a x) (hy : EqualityCandidate b y) :
    EqualityCandidate (.lolli a b) (Phase.lolli x y) :=
  .mk (hx.toCandidate.lolli hy.toCandidate) (closeRespectful (arrowRespectful hx.respectful hy.respectful))

theorem bang (hx : EqualityCandidate a x) : EqualityCandidate (.bang a) (Phase.bang x) :=
  .mk hx.toCandidate.bang (closeRespectful (reusableRespectful hx.respectful))

theorem all {s} {a : Positive.Formula S N (s :: K)} {x : Predicate S N (s :: K)}
    (hx : EqualityCandidate a x) : EqualityCandidate (.all s a) (Phase.all x) :=
  .mk hx.toCandidate.all (closeRespectful (everyRespectful hx.respectful))

theorem ex {s} {a : Positive.Formula S N (s :: K)} {x : Predicate S N (s :: K)}
    (hx : EqualityCandidate a x) : EqualityCandidate (.ex s a) (Phase.ex x) :=
  .mk hx.toCandidate.ex (closeRespectful (someRespectful hx.respectful))

theorem nabla {s} (allowed : List.Mem s N) {a : Positive.Formula S N (s :: K)} {x : Predicate S N (s :: K)}
    (hx : EqualityCandidate a x) : EqualityCandidate (.nabla s allowed a) (Phase.nabla allowed x) :=
  .mk (hx.toCandidate.nabla allowed) (closeRespectful (blockRespectful allowed hx.respectful))

theorem reindex (hx : EqualityCandidate a x) (sigma : Substitution S K L) :
    EqualityCandidate (Positive.substituteFormula sigma a) (Phase.reindex sigma x) :=
  .mk (hx.toCandidate.reindex sigma) (reindexRespectful sigma hx.respectful)

end EqualityCandidate


end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
