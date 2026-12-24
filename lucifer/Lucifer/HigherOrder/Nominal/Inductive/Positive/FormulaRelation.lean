import Lucifer.HigherOrder.Nominal.Inductive.Positive.Derivation
import Lucifer.HigherOrder.Nominal.Equational.Transport

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Kernel.Predicate (Slot)
open Scoped (freshTerm)
open Lucifer.HigherOrder.Quantified (liftSubstitution weakeningSubstitution composeSubstitution identitySubstitution instantiateSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Same-shape formula congruence justified by the shared world's term
    theory. This relation does not identify additive and multiplicative
    connectives or alter the number of resource occurrences. -/
inductive FormulaEqual : {G : List (Ty S.arity)} -> World S N G ->
    Formula S N G -> Formula S N G -> Prop where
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

  | mu {P G K} {w : World S N G} {b : Family S N P} {i : Slot P K} {args args' : Substitution S K G} :
      SubstitutionsEqual w args args' -> FormulaEqual w (.mu b i args) (.mu b i args')

/-- Folding at the formal parameters supplies the invariant step used to
    derive equality of inductive calls directly from induction-left. -/
theorem foldFormal {P} (b : Family S N P) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [(b i).fill (definition b)] (definition b i) := by
  apply Derives.muR
  simpa only [substituteFormulaIdentity] using
    (Derives.id : CutFree (parameterWorld K) [(b i).fill (definition b)] ((b i).fill (definition b)))

theorem muEquality {P G K} (w : World S N G) (b : Family S N P) (i : Slot P K) (args args' : Substitution S K G)
    (related : SubstitutionsEqual w args args') : CutFree w [.mu b i args] (.mu b i args') :=
  .muL (fun j => foldFormal b j) related .id

namespace FormulaEqual
variable {G H : List (Ty S.arity)} {w : World S N G} {a b c : Formula S N G}

theorem refl {G} (w : World S N G) (a : Formula S N G) : FormulaEqual w a a := by
  match a with
  | .atom _ _ => exact .atom (fun _ => .refl _)
  | .equal _ _ => exact .equal (.refl _) (.refl _)
  | .fresh _ _ _ _ => exact .fresh (.refl _) (.refl _)
  | .one => exact .one
  | .top => exact .top
  | .zero => exact .zero
  | .tensor a b => exact .tensor (refl w a) (refl w b)
  | .lolli a b => exact .lolli (refl w a) (refl w b)
  | .conj a b => exact .conj (refl w a) (refl w b)
  | .plus a b => exact .plus (refl w a) (refl w b)
  | .bang a => exact .bang (refl w a)
  | .all s a => exact .all (refl _ a)
  | .ex s a => exact .ex (refl _ a)
  | .nabla s allowed a => exact .nabla (refl _ a)
  | .mu _ _ _ => exact .mu (fun _ => .refl _)
termination_by structural a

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
  | mu h => exact .mu (fun z => .symm (h z))

theorem muCases {P K} {body : Family S N P} {i : Slot P K} {args : Substitution S K G} {c : Formula S N G}
    (h : FormulaEqual w (.mu body i args) c) :
    exists args' : Substitution S K G, c = .mu body i args' /\ SubstitutionsEqual w args args' := by
  generalize sourceEq : Formula.mu body i args = source at h
  cases h <;> try cases sourceEq
  case mu k =>
    have injective := Formula.mu.inj sourceEq
    let .intro families (.intro types (.intro bodies (.intro slots arguments))) := injective
    cases families
    cases types
    have bodies' := eq_of_heq bodies
    have slots' := eq_of_heq slots
    have arguments' := eq_of_heq arguments
    rename_i body' before after slot'
    refine .intro after (.intro ?_ ?_)
    . rw [bodies', slots']
    . rw [arguments']
      exact k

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
  | mu h =>
    let .intro args (.intro eq related) := muCases k
    subst c
    exact .mu (fun z => .trans (h z) (related z))

theorem transport (h : FormulaEqual w a b) {v : World S N H} (map : World.Map w v) :
    FormulaEqual v (substituteFormula map.terms a) (substituteFormula map.terms b) := by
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
  | mu h => exact .mu (fun z => map.transport (h z))

theorem transportWith (h : FormulaEqual w a b) {v : World S N H} (sigma : Substitution S G H)
    (legal : Admissible w v sigma) :
    FormulaEqual v (substituteFormula sigma a) (substituteFormula sigma b) := by
  let .intro map eq := legal
  rw [<- eq]
  exact h.transport map

/-- Pointwise argument equality induces same-shape formula equality, including
    beneath lambda terms, ordinary binders and shared generic declarations. -/
theorem instances {G} (a : Formula S N G) {H} (w : World S N H) (sigma tau : Substitution S G H)
    (related : SubstitutionsEqual w sigma tau) :
    FormulaEqual w (substituteFormula sigma a) (substituteFormula tau a) := by
  match a with
  | .atom p args => exact .atom (fun z => termCongruence related (args z))
  | .equal t u => exact .equal (termCongruence related t) (termCongruence related u)
  | .fresh s allowed n t => exact .fresh (termCongruence related n) (termCongruence related t)
  | .one => exact .one
  | .top => exact .top
  | .zero => exact .zero
  | .tensor a b => exact .tensor (instances a w sigma tau related) (instances b w sigma tau related)
  | .lolli a b => exact .lolli (instances a w sigma tau related) (instances b w sigma tau related)
  | .conj a b => exact .conj (instances a w sigma tau related) (instances b w sigma tau related)
  | .plus a b => exact .plus (instances a w sigma tau related) (instances b w sigma tau related)
  | .bang a => exact .bang (instances a w sigma tau related)
  | .all s a => exact .all (instances a _ _ _ (liftEquality related s _ (fun _ h => (World.Map.dropOrdinary s w).transport h)))
  | .ex s a => exact .ex (instances a _ _ _ (liftEquality related s _ (fun _ h => (World.Map.dropOrdinary s w).transport h)))
  | .nabla s allowed a => exact .nabla (instances a _ _ _ (liftEquality related s _ (fun _ h => (World.Map.dropFresh s allowed w).transport h)))
  | .mu _ _ args => exact .mu (fun z => termCongruence related (args z))
termination_by structural a

theorem openAtVariable {G} (s : (Ty S.arity)) (A : Formula S N (s :: G)) :
    instantiate s (freshTerm s)
      (substituteFormula (liftSubstitution s (weakeningSubstitution s)) A) = A := by
  unfold instantiate
  rw [substituteFormulaComposition]
  have eq : (composeSubstitution (liftSubstitution s (weakeningSubstitution s))
      (instantiateSubstitution s (freshTerm s)) : Substitution S (s :: G) (s :: G)) =
      (identitySubstitution (s :: G) : Substitution S (s :: G) (s :: G)) := by
    funext ty v
    cases v <;> rfl
  rw [eq, substituteFormulaIdentity]

private theorem allProof {s} {a b : Formula S N (s :: G)}
    (h : CutFree (w.ordinary s) [a] b) : CutFree w [.all s a] (.all s b) := by
  apply Derives.allR
  apply Derives.allL (t := freshTerm s)
  simpa only [weakenContext, List.map_cons, List.map_nil, weakenFormula,
    substituteFormula, openAtVariable] using h

private theorem exProof {s} {a b : Formula S N (s :: G)}
    (h : CutFree (w.ordinary s) [a] b) : CutFree w [.ex s a] (.ex s b) := by
  apply Derives.exL
  apply Derives.exR (t := freshTerm s)
  rw [show instantiate s (freshTerm s) (weakenFormula s a) = a from
    instantiateWeakenFormula s _ _]
  simpa only [weakenContext, List.map_nil, openAtVariable] using h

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
    have reuse {J} (a : Formula S N J) : Reusable [.bang a] := by
      intro b mem
      cases mem with
      | head => exact .intro _ rfl
      | tail _ no => cases no
    exact .intro (.promote (reuse _) (.derelict ha.left)) (.promote (reuse _) (.derelict ha.right))
  | all _ ha => exact .intro (allProof ha.left) (allProof ha.right)
  | ex _ ha => exact .intro (exProof ha.left) (exProof ha.right)
  | nabla _ ha => exact .intro (.generic (Gamma := []) ha.left) (.generic (Gamma := []) ha.right)
  | mu h => exact .intro (muEquality _ _ _ _ _ h) (muEquality _ _ _ _ _ (fun z => .symm (h z)))

/-- Same-shape congruence is a derived cut-free entailment. -/
theorem derives (h : FormulaEqual w a b) : CutFree w [a] b := h.derivesBoth.left

end FormulaEqual
end Lucifer.HigherOrder.Nominal.Inductive.Positive
