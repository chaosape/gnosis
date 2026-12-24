import Lucifer.HigherOrder.Nominal.Inductive.Phase.Equality
import Lucifer.HigherOrder.Nominal.Inductive.Phase.Operator

namespace Lucifer.HigherOrder.Nominal.Inductive.Phase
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
variable {a b : Scoped.Formula S N K} {x y : Predicate S N K}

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

theorem all {s} {a : Scoped.Formula S N (s :: K)} {x : Predicate S N (s :: K)}
    (hx : EqualityCandidate a x) : EqualityCandidate (.all s a) (Phase.all x) :=
  .mk hx.toCandidate.all (closeRespectful (everyRespectful hx.respectful))

theorem ex {s} {a : Scoped.Formula S N (s :: K)} {x : Predicate S N (s :: K)}
    (hx : EqualityCandidate a x) : EqualityCandidate (.ex s a) (Phase.ex x) :=
  .mk hx.toCandidate.ex (closeRespectful (someRespectful hx.respectful))

theorem nabla {s} (allowed : List.Mem s N) {a : Scoped.Formula S N (s :: K)} {x : Predicate S N (s :: K)}
    (hx : EqualityCandidate a x) : EqualityCandidate (.nabla s allowed a) (Phase.nabla allowed x) :=
  .mk (hx.toCandidate.nabla allowed) (closeRespectful (blockRespectful allowed hx.respectful))

theorem reindex (hx : EqualityCandidate a x) (sigma : Substitution S K L) :
    EqualityCandidate (Scoped.substituteFormula sigma a) (Phase.reindex sigma x) :=
  .mk (hx.toCandidate.reindex sigma) (reindexRespectful sigma hx.respectful)

end EqualityCandidate

/-- The equality-aware operator changes the interpretations of fixed leaves.
    Their producers promise every provably equal instance in every legal
    future world. All resource connectives and binder operations are shared. -/
def equalityInterpret (x : Predicate S N K) : {G : List (Ty S.arity)} -> Body S N K G -> Predicate S N G
  | _, .recur args => reindex args x
  | _, .fixed a => equalProof a
  | _, .tensor a b => tensor (equalityInterpret x a) (equalityInterpret x b)
  | _, .conj a b => meet (equalityInterpret x a) (equalityInterpret x b)
  | _, .plus a b => plus (equalityInterpret x a) (equalityInterpret x b)
  | _, .lolli a b => lolli (equalProof a) (equalityInterpret x b)
  | _, .bang a => bang (equalityInterpret x a)
  | _, .all _ a => all (equalityInterpret x a)
  | _, .ex _ a => ex (equalityInterpret x a)
  | _, .nabla _ allowed a => nabla allowed (equalityInterpret x a)

theorem equalityFundamental (b : Body S N K G) {i : Scoped.Formula S N K} {x : Predicate S N K}
    (hx : EqualityCandidate i x) : EqualityCandidate (b.fill i) (equalityInterpret x b) := by
  induction b with
  | recur args => exact hx.reindex args
  | fixed a => exact EqualityCandidate.proof a
  | tensor a b ha hb => exact ha.tensor hb
  | conj a b ha hb => exact ha.conj hb
  | plus a b ha hb => exact ha.plus hb
  | lolli a b hb => exact (EqualityCandidate.proof a).lolli hb
  | bang a ha => exact ha.bang
  | all s a ha => exact ha.all
  | ex s a ha => exact ha.ex
  | nabla s allowed a ha => exact ha.nabla allowed

theorem equalityInterpretRespectful {x : Predicate S N K} (hx : Respectful x) (b : Body S N K G) :
    Respectful (equalityInterpret x b) := by
  induction b with
  | recur args => exact reindexRespectful args hx
  | fixed a => exact equalProofRespectful a
  | tensor a b ha hb => exact closeRespectful (productRespectful ha hb)
  | conj a b ha hb => exact meetRespectful ha hb
  | plus a b ha hb => exact closeRespectful (unionRespectful ha hb)
  | lolli a b hb => exact closeRespectful (arrowRespectful (equalProofRespectful a) hb)
  | bang a ha => exact closeRespectful (reusableRespectful ha)
  | all s a ha => exact closeRespectful (everyRespectful ha)
  | ex s a ha => exact closeRespectful (someRespectful ha)
  | nabla s allowed a ha => exact closeRespectful (blockRespectful allowed ha)

theorem equalityInterpretNatural {x : Predicate S N K} (hx : Natural x) (b : Body S N K G) :
    Natural (equalityInterpret x b) := by
  induction b with
  | recur args => exact reindexNatural args hx
  | fixed a => exact equalProofNatural a
  | conj a b ha hb => exact meetNatural ha hb
  | tensor | plus | lolli | bang | all | ex | nabla => exact closeNatural _

theorem equalityInterpretClosed {x : Predicate S N K} (hx : Closed x) (b : Body S N K G) :
    Closed (equalityInterpret x b) := by
  induction b with
  | recur args => exact reindexClosed args hx
  | fixed a => exact equalProofClosed a
  | conj a b ha hb => exact meetClosed ha hb
  | tensor | plus | lolli | bang | all | ex | nabla => exact closeClosed _

theorem equalityInterpretMonotone (b : Body S N K G) {x y : Predicate S N K} (h : Included x y) :
    Included (equalityInterpret x b) (equalityInterpret y b) := by
  induction b with
  | recur args => exact fun w a g hg => h w _ g hg
  | fixed a => exact fun _ _ _ hg => hg
  | tensor a b ha hb =>
    apply closeMono
    intro H w args g hg
    let .intro d (.intro e (.intro eq (.intro hd he))) := hg
    exact .intro d (.intro e (.intro eq (.intro (ha w args d hd) (hb w args e he))))
  | conj a b ha hb => exact fun w args g hg => .intro (ha w args g hg.left) (hb w args g hg.right)
  | plus a b ha hb => exact closeMono (fun w args g hg => hg.elim
      (fun hd => .inl (ha w args g hd)) (fun he => .inr (hb w args g he)))
  | lolli a b hb =>
    apply closeMono
    intro H w args g hg J v sigma legal d hd
    exact hb v _ _ (hg v sigma legal d hd)
  | bang a ha => exact closeMono (fun w args g hg => .intro hg.left (ha w args g hg.right))
  | all s a ha =>
    apply closeMono
    intro H w args g hg J v sigma legal t
    exact ha v _ _ (hg v sigma legal t)
  | ex s a ha =>
    apply closeMono
    intro H w args g hg
    let .intro t ht := hg
    exact .intro t (ha w _ g ht)
  | nabla s allowed a ha =>
    apply closeMono
    intro H w args g hg
    let .intro bodies (.intro d (.intro eq hd)) := hg
    exact .intro bodies (.intro d (.intro eq (ha _ _ _ hd)))


/-- Structural conversion proves that strengthening fixed leaves does not
    change the old interpretation. This compatibility result uses no cut. -/
theorem equalityInterpretEq (b : Body S N K G) (x : Predicate S N K) :
    @Eq (Predicate S N G) (equalityInterpret x b) (interpret x b) := by
  induction b with
  | recur => rfl
  | fixed a => exact (proofEqualsEqualProof a).symm
  | tensor a b ha hb | conj a b ha hb | plus a b ha hb =>
    simp only [equalityInterpret, interpret, ha, hb]
  | lolli a b hb => simp only [equalityInterpret, interpret, <- proofEqualsEqualProof, hb]
  | bang a ha | all s a ha | ex s a ha | nabla s allowed a ha =>
    simp only [equalityInterpret, interpret, ha]

theorem interpretRespectful {x : Predicate S N K} (hx : Respectful x) (b : Body S N K G) :
    Respectful (interpret x b) := by
  rw [<- equalityInterpretEq b x]
  exact equalityInterpretRespectful hx b

end Lucifer.HigherOrder.Nominal.Inductive.Phase
