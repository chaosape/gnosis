import Lucifer.HigherOrder.Nominal.Equational.Transport
import Lucifer.HigherOrder.Nominal.Equational.Congruence

namespace Lucifer.HigherOrder.Nominal.Equational
open Scoped
open Lucifer.HigherOrder.Quantified (liftSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Same-shape formula congruence justified by the shared world's term
    theory. This relation does not identify additive and multiplicative
    connectives or alter the number of resource occurrences. -/
inductive FormulaEqual : {G : List (Ty S.arity)} -> World S N G ->
    Scoped.Formula S N G -> Scoped.Formula S N G -> Prop where
  | atom {G} {w : World S N G} {p args args'} : AtomsEq w p args args' ->
      FormulaEqual w (.atom p args) (.atom p args')
  | equal {G s} {w : World S N G} {t u t' u' : Term S G s} :
      w.Proves (.equal t t') -> w.Proves (.equal u u') -> FormulaEqual w (.equal t u) (.equal t' u')
  | fresh {G s t} {w : World S N G} {allowed : List.Mem s N}
      {n n' : Term S G s} {v v' : Term S G t} :
      w.Proves (.equal n n') -> w.Proves (.equal v v') ->
      FormulaEqual w (.fresh s allowed n v) (.fresh s allowed n' v')
  | one {G} {w : World S N G} : FormulaEqual w .one .one
  | top {G} {w : World S N G} : FormulaEqual w .top .top
  | zero {G} {w : World S N G} : FormulaEqual w .zero .zero
  | tensor {G} {w : World S N G} {a b c d} : FormulaEqual w a c -> FormulaEqual w b d ->
      FormulaEqual w (.tensor a b) (.tensor c d)
  | lolli {G} {w : World S N G} {a b c d} : FormulaEqual w a c -> FormulaEqual w b d ->
      FormulaEqual w (.lolli a b) (.lolli c d)
  | conj {G} {w : World S N G} {a b c d} : FormulaEqual w a c -> FormulaEqual w b d ->
      FormulaEqual w (.conj a b) (.conj c d)
  | plus {G} {w : World S N G} {a b c d} : FormulaEqual w a c -> FormulaEqual w b d ->
      FormulaEqual w (.plus a b) (.plus c d)
  | bang {G} {w : World S N G} {a b} : FormulaEqual w a b -> FormulaEqual w (.bang a) (.bang b)
  | all {G s} {w : World S N G} {a b} : FormulaEqual (w.ordinary s) a b ->
      FormulaEqual w (.all s a) (.all s b)
  | ex {G s} {w : World S N G} {a b} : FormulaEqual (w.ordinary s) a b ->
      FormulaEqual w (.ex s a) (.ex s b)
  | nabla {G s} {w : World S N G} {allowed : List.Mem s N} {a b} :
      FormulaEqual (w.fresh s allowed) a b -> FormulaEqual w (.nabla s allowed a) (.nabla s allowed b)

namespace FormulaEqual
variable {G H : List (Ty S.arity)} {w : World S N G} {a b c : Scoped.Formula S N G}

theorem refl (w : World S N G) (a : Scoped.Formula S N G) : FormulaEqual w a a := by
  induction a with
  | atom => exact .atom (fun _ => .refl _)
  | equal => exact .equal (.refl _) (.refl _)
  | fresh => exact .fresh (.refl _) (.refl _)
  | one => exact .one
  | top => exact .top
  | zero => exact .zero
  | tensor _ _ ha hb => exact .tensor (ha w) (hb w)
  | lolli _ _ ha hb => exact .lolli (ha w) (hb w)
  | conj _ _ ha hb => exact .conj (ha w) (hb w)
  | plus _ _ ha hb => exact .plus (ha w) (hb w)
  | bang _ ha => exact .bang (ha w)
  | all _ _ ha => exact .all (ha _)
  | ex _ _ ha => exact .ex (ha _)
  | nabla _ _ _ ha => exact .nabla (ha _)

theorem symm (h : FormulaEqual w a b) : FormulaEqual w b a := by
  induction h with
  | atom h => exact .atom (fun i => .symm (h i))
  | equal h k => exact .equal (.symm h) (.symm k)
  | fresh h k => exact .fresh (.symm h) (.symm k)
  | one => exact .one
  | top => exact .top
  | zero => exact .zero
  | tensor _ _ ha hb => exact .tensor ha hb
  | lolli _ _ ha hb => exact .lolli ha hb
  | conj _ _ ha hb => exact .conj ha hb
  | plus _ _ ha hb => exact .plus ha hb
  | bang _ ha => exact .bang ha
  | all _ ha => exact .all ha
  | ex _ ha => exact .ex ha
  | nabla _ ha => exact .nabla ha

theorem trans (h : FormulaEqual w a b) (k : FormulaEqual w b c) : FormulaEqual w a c := by
  induction h with
  | atom h => cases k with | atom k => exact .atom (fun i => .trans (h i) (k i))
  | equal h h' => cases k with | equal k k' => exact .equal (.trans h k) (.trans h' k')
  | fresh h h' => cases k with | fresh k k' => exact .fresh (.trans h k) (.trans h' k')
  | one => cases k; exact .one
  | top => cases k; exact .top
  | zero => cases k; exact .zero
  | tensor _ _ ha hb => cases k with | tensor ka kb => exact .tensor (ha ka) (hb kb)
  | lolli _ _ ha hb => cases k with | lolli ka kb => exact .lolli (ha ka) (hb kb)
  | conj _ _ ha hb => cases k with | conj ka kb => exact .conj (ha ka) (hb kb)
  | plus _ _ ha hb => cases k with | plus ka kb => exact .plus (ha ka) (hb kb)
  | bang _ ha => cases k with | bang ka => exact .bang (ha ka)
  | all _ ha => cases k with | all ka => exact .all (ha ka)
  | ex _ ha => cases k with | ex ka => exact .ex (ha ka)
  | nabla _ ha => cases k with | nabla ka => exact .nabla (ha ka)

theorem transport (h : FormulaEqual w a b) {v : World S N H} (map : World.Map w v) :
    FormulaEqual v (Scoped.substituteFormula map.terms a) (Scoped.substituteFormula map.terms b) := by
  induction h generalizing H with
  | atom h => exact .atom (fun i => map.transport (h i))
  | equal h k => exact .equal (map.transport h) (map.transport k)
  | fresh h k => exact .fresh (map.transport h) (map.transport k)
  | one => exact .one
  | top => exact .top
  | zero => exact .zero
  | tensor _ _ ha hb => exact .tensor (ha map) (hb map)
  | lolli _ _ ha hb => exact .lolli (ha map) (hb map)
  | conj _ _ ha hb => exact .conj (ha map) (hb map)
  | plus _ _ ha hb => exact .plus (ha map) (hb map)
  | bang _ ha => exact .bang (ha map)
  | all _ ha => exact .all (ha (.liftOrdinary _ map))
  | ex _ ha => exact .ex (ha (.liftOrdinary _ map))
  | nabla _ ha => exact .nabla (ha (.liftFresh _ _ map))

theorem transportWith (h : FormulaEqual w a b) {v : World S N H} (sigma : Substitution S G H)
    (legal : Admissible w v sigma) :
    FormulaEqual v (Scoped.substituteFormula sigma a) (Scoped.substituteFormula sigma b) := by
  let .intro map eq := legal
  rw [<- eq]
  exact h.transport map

/-- Pointwise argument equality induces same-shape formula equality, including
    beneath lambda terms, ordinary binders and shared generic declarations. -/
theorem instances (a : Scoped.Formula S N G) {H} (w : World S N H) (sigma tau : Substitution S G H)
    (related : SubstitutionsEqual w sigma tau) :
    FormulaEqual w (Scoped.substituteFormula sigma a) (Scoped.substituteFormula tau a) := by
  induction a generalizing H with
  | atom p args => exact .atom (fun i => termCongruence related (args i))
  | equal t u => exact .equal (termCongruence related t) (termCongruence related u)
  | fresh s allowed n v => exact .fresh (termCongruence related n) (termCongruence related v)
  | one => exact .one
  | top => exact .top
  | zero => exact .zero
  | tensor _ _ ha hb => exact .tensor (ha w sigma tau related) (hb w sigma tau related)
  | lolli _ _ ha hb => exact .lolli (ha w sigma tau related) (hb w sigma tau related)
  | conj _ _ ha hb => exact .conj (ha w sigma tau related) (hb w sigma tau related)
  | plus _ _ ha hb => exact .plus (ha w sigma tau related) (hb w sigma tau related)
  | bang _ ha => exact .bang (ha w sigma tau related)
  | all s _ ha => exact .all (ha _ _ _ (liftEquality related s _ (fun _ h => (World.Map.dropOrdinary s w).transport h)))
  | ex s _ ha => exact .ex (ha _ _ _ (liftEquality related s _ (fun _ h => (World.Map.dropOrdinary s w).transport h)))
  | nabla s allowed _ ha => exact .nabla (ha _ _ _ (liftEquality related s _ (fun _ h => (World.Map.dropFresh s allowed w).transport h)))

/-- Equality conversion preserves the formula's connective tree size. -/
theorem size (h : FormulaEqual w a b) : Scoped.formulaSize a = Scoped.formulaSize b := by
  induction h with
  | atom | equal | fresh | one | top | zero => rfl
  | tensor _ _ ha hb | lolli _ _ ha hb | conj _ _ ha hb | plus _ _ ha hb =>
    simp only [Scoped.formulaSize, ha, hb]
  | bang _ ha | all _ ha | ex _ ha | nabla _ ha => simp only [Scoped.formulaSize, ha]

private theorem allProof {s} {a b : Scoped.Formula S N (s :: G)}
    (h : CutFree (w.ordinary s) [a] b) : CutFree w [.all s a] (.all s b) := by
  apply Derives.allR
  apply Derives.allL (t := freshTerm s)
  simpa only [Scoped.weakenContext, List.map_cons, List.map_nil, Scoped.weakenFormula,
    Scoped.substituteFormula, openAtVariable] using h

private theorem exProof {s} {a b : Scoped.Formula S N (s :: G)}
    (h : CutFree (w.ordinary s) [a] b) : CutFree w [.ex s a] (.ex s b) := by
  apply Derives.exL
  apply Derives.exR (t := freshTerm s)
  rw [show Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s a) = a from
    Scoped.instantiateWeakenFormula s _ _]
  simpa only [Scoped.weakenContext, List.map_nil, openAtVariable] using h

/-- Both directions are built together: implication reverses the domain.
    Neither direction uses an already-established cut theorem. -/
theorem derivesBoth (h : FormulaEqual w a b) : CutFree w [a] b /\ CutFree w [b] a := by
  induction h with
  | atom h => exact .intro (.atomEq h) (.atomEq (fun i => .symm (h i)))
  | equal h k =>
    constructor
    . exact .testL _ (.equalR (.trans (.symm (h.weaken (fun _ mem => .tail _ mem)))
        (.trans (.hyp (.head _)) (k.weaken (fun _ mem => .tail _ mem)))) .oneR)
    . exact .testL _ (.equalR (.trans (h.weaken (fun _ mem => .tail _ mem))
        (.trans (.hyp (.head _)) (.symm (k.weaken (fun _ mem => .tail _ mem))))) .oneR)
  | fresh h k =>
    constructor
    . exact .testL _ (.freshR (.freshCongr (h.weaken (fun _ mem => .tail _ mem))
        (k.weaken (fun _ mem => .tail _ mem)) (.hyp (.head _))) .oneR)
    . exact .testL _ (.freshR (.freshCongr (.symm (h.weaken (fun _ mem => .tail _ mem)))
        (.symm (k.weaken (fun _ mem => .tail _ mem))) (.hyp (.head _))) .oneR)
  | one | top | zero => exact .intro .id .id
  | tensor _ _ ha hb => exact .intro (.tensorL (.tensorR ha.left hb.left)) (.tensorL (.tensorR ha.right hb.right))
  | lolli _ _ ha hb =>
    exact .intro (.lolliR (.exchange (.swap _ _ []) (.lolliL (Delta := []) ha.right hb.left)))
      (.lolliR (.exchange (.swap _ _ []) (.lolliL (Delta := []) ha.left hb.right)))
  | conj _ _ ha hb =>
    exact .intro (.withR (.withL1 ha.left) (.withL2 hb.left))
      (.withR (.withL1 ha.right) (.withL2 hb.right))
  | plus _ _ ha hb =>
    exact .intro (.plusL (.plusR1 ha.left) (.plusR2 hb.left))
      (.plusL (.plusR1 ha.right) (.plusR2 hb.right))
  | bang _ ha =>
    have reuse {J} (a : Scoped.Formula S N J) : Scoped.Reusable [.bang a] := by
      intro b mem
      cases mem with
      | head => exact .intro _ rfl
      | tail _ no => cases no
    exact .intro (.promote (reuse _) (.derelict ha.left)) (.promote (reuse _) (.derelict ha.right))
  | all _ ha => exact .intro (allProof ha.left) (allProof ha.right)
  | ex _ ha => exact .intro (exProof ha.left) (exProof ha.right)
  | nabla _ ha => exact .intro (.generic (Gamma := []) ha.left) (.generic (Gamma := []) ha.right)

/-- Same-shape congruence is a derived cut-free entailment. -/
theorem derives (h : FormulaEqual w a b) : CutFree w [a] b := h.derivesBoth.left

end FormulaEqual
end Lucifer.HigherOrder.Nominal.Equational
