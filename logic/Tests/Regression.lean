import Logic

namespace Logic.Tests
open Formula

variable (A B C D : Formula)

-- Tensor binds most tightly, then &, then +, then linear implication.
example : (A ** B -o C) = lolli (tensor A B) C := rfl
example : (A -o B -o C) = lolli A (lolli B C) := rfl
example : (A ** B ** C) = tensor A (tensor B C) := rfl
example : (A ** B & C + D -o A) = lolli (plus (conj (tensor A B) C) D) A := rfl
example : (A & B & C) = conj A (conj B C) := rfl
example : (A + B + C) = plus (plus A B) C := rfl
example : ((!A) -o B) = lolli (bang A) B := rfl

theorem swapTensor {m : Mode} : Derives m [A ** B] (B ** A) :=
  .tensorL (.exchange (.swap A B []) (.tensorR (G := [B]) (D := [A]) .id .id))

theorem application {m : Mode} : Derives m [A -o B, A] B :=
  .lolliL (G := [A]) (D := []) .id .id

example : CutFree [] (A -o A) := .lolliR .id

example : CutFree [A ** one] A := by
  apply Derives.tensorL
  exact .exchange (.swap _ _ _) (.oneL .id)

example : CutFree [A -o B, B -o C] (A -o C) := by
  apply Derives.lolliR
  apply Derives.exchange (.swap _ _ _)
  apply Derives.lolliL (G := [A]) (D := [B -o C]) .id
  exact .exchange (.swap _ _ _) (application B C)

-- Both copies must survive in distinct branches after substituting for one.
example : CutFree [A ** one, A] (A ** A) := by
  have d : CutFree [A ** one] A := .tensorL (.exchange (.swap _ _ _) (.oneL .id))
  exact cutAdmissible (D := [A]) d (.tensorR (G := [A]) (D := [A]) .id .id)

-- A principal implication cut with an empty producer context.
example : CutFree [A] A :=
  cutAdmissible (G := []) (.lolliR .id) (application A A)

-- A unit cut nested inside a tensor cut, followed by exchange.
theorem nestedCuts : Provable [B, A] (B ** A) := by
  have d : Provable [A] A := .cut (G := []) rfl .oneR (.oneL .id)
  have e : Provable [A, B] (A ** B) := .tensorR (D := [B]) d .id
  exact .exchange (.swap _ _ _) (.cut (D := []) rfl e (swapTensor A B))

example : CutFree [B, A] (B ** A) := cutElimination (nestedCuts A B)
example (M : Model) : M.Valid [B, A] (B ** A) := soundness (nestedCuts A B) M

-- Additive choice permits either use of one assumption.
example : CutFree [A] (A & A) := .withR .id .id
example : CutFree [A & B] (B & A) := .withR (.withL2 .id) (.withL1 .id)
example : CutFree [A + B] (B + A) := .plusL (.plusR2 .id) (.plusR1 .id)
example : CutFree [A, B] top := .topR
example : CutFree [zero, B] C := .zeroL
example : CutFree [A] (A & top) := .withR .id .topR
example : CutFree [A + zero] A := .plusL .id .zeroL

-- Project an injection, then cut it into a case split. Both alternatives
-- must preserve the extra C, which is consumed by the tensor rule.
theorem choiceCuts : Provable [A, C] ((B + A) ** C) := by
  have pair : Provable [A] ((A + B) & (B + A)) :=
    .withR (.plusR1 .id) (.plusR2 .id)
  have first : Provable [A] (A + B) := .cut (D := []) rfl pair (.withL1 .id)
  have casesProof : Provable [A + B, C] ((B + A) ** C) :=
    .plusL (.tensorR (G := [A]) (D := [C]) (.plusR2 .id) .id)
           (.tensorR (G := [B]) (D := [C]) (.plusR1 .id) .id)
  exact .cut (D := [C]) rfl first casesProof

example : CutFree [A, C] ((B + A) ** C) := cutElimination (choiceCuts A B C)
example (M : Model) : M.Valid [A, C] ((B + A) ** C) := soundness (choiceCuts A B C) M

-- Inversion works even with a nonempty common context.
example (h : CutFree [A + B, C] (C & D)) : CutFree [B, C] D :=
  (withRightIff.mp (plusLeftIff.mp h).right).right

-- The two alternatives cannot be spent simultaneously.
example : Not (Provable [atom 0 & atom 0] (atom 0 ** atom 0)) := by
  intro d
  exact noDuplication 0 (.cut (G := [atom 0]) (D := []) rfl (.withR .id .id) d)

-- A disjunction cannot be projected just because one branch has a proof.
example : Not (Provable [one + atom 0] one) := by
  intro d
  exact noDiscard 0 (.cut (G := [atom 0]) (D := []) rfl (.plusR2 .id) d)

example : Not (Provable [] zero) := zeroConsistency

example : Not (Provable [top] one) :=
  fun d => noDiscard 0 (.cut (G := [atom 0]) (D := []) rfl .topR d)

-- A closed identity is valid, but none of these structural principles is general.
example : Not (Provable [] (atom 0)) := consistency 0
example : Not (Provable [atom 0] (atom 0 ** atom 0)) := noDuplication 0
example : Not (Provable [atom 0] one) := noDiscard 0

example : Not (forall (G : Context) (X Y : Formula), Provable G Y -> Provable (X :: G) Y) :=
  fun weaken => noDiscard 0 (weaken [] (atom 0) one .oneR)

example : Not (forall (G : Context) (X Y : Formula),
    Provable (X :: X :: G) Y -> Provable (X :: G) Y) :=
  fun contract => noDuplication 0 (contract [] (atom 0) _
    (.tensorR (G := [atom 0]) (D := [atom 0]) .id .id))

-- Empty and all-bang contexts permit promotion.
example : CutFree [] (!(A -o A)) := .promote Reusable.nil (.lolliR .id)
example : CutFree [!A] A := .derelict .id
example : CutFree [!A] one := .weaken .oneR
example : CutFree [!A] (!!A) := .promote Reusable.nil.cons .id
example : CutFree [!A, B] B := .weaken .id

theorem twice {m : Mode} : Derives m [!A] (A ** A) :=
  .contract (.tensorR (G := [!A]) (D := [!A]) (.derelict .id) (.derelict .id))

-- Reusable additive choice and a pair of reusable assumptions imply each other.
example : CutFree [!(A & B)] ((!A) ** (!B)) :=
  .contract (.tensorR (G := [!(A & B)]) (D := [!(A & B)])
    (.promote Reusable.nil.cons (.derelict (.withL1 .id)))
    (.promote Reusable.nil.cons (.derelict (.withL2 .id))))

example : CutFree [(!A) ** (!B)] (!(A & B)) :=
  .tensorL (.promote (Reusable.cons Reusable.nil.cons)
    (.withR (.exchange (.swap _ _ _) (.weaken (.derelict .id))) (.weaken (.derelict .id))))

-- A reusable proof can be promoted from two assumptions. The consumer then
-- contracts its result across a multiplicative split.
theorem promotedTwice : Provable [!(A -o B), !A] (B ** B) := by
  have body : Provable [!(A -o B), !A] B :=
    .derelict (.lolliL (G := [!A]) (D := []) (.derelict .id) .id)
  exact .cut (D := []) rfl (.promote (Reusable.cons Reusable.nil.cons) body) (twice B)

example : CutFree [!(A -o B), !A] (B ** B) := cutElimination (promotedTwice A B)
example (M : PartialModel) : M.Valid [!(A -o B), !A] (B ** B) :=
  partialSoundness (promotedTwice A B) M

-- The cut occurrence, an equal residual occurrence and the producer's
-- assumption are syntactically identical. The output keeps both assumptions.
example : CutFree [!A, !A] (A ** A) := by
  have d : CutFree [!A] (!A) := .promote Reusable.nil.cons (.derelict .id)
  exact cutAdmissible (D := [!A]) d (.weaken (twice A))

-- Repeated use of a reusable hypothesis leaves the linear B intact.
example : CutFree [!A, B] ((A ** A) ** B) :=
  .tensorR (G := [!A]) (D := [B]) (twice A) .id

-- Promotion, weakening and contraction cannot be applied to an arbitrary atom.
example : Not (Provable [atom 0] (!(atom 0))) := noPromotion 0
example : Not (Provable [!one, atom 0] (!(atom 0))) := by
  intro d
  exact noPromotion 0 (.cut (G := []) rfl (.promote Reusable.nil .oneR) d)
example : Not (Provable [!one, atom 0] (atom 0 ** atom 0)) := by
  intro d
  exact noDuplication 0 (.cut (G := []) rfl (.promote Reusable.nil .oneR) d)
example : Not (Provable [!one, atom 0] one) := by
  intro d
  exact noDiscard 0 (.cut (G := []) rfl (.promote Reusable.nil .oneR) d)

-- In the exact subclass, non-unit resources never satisfy the exponential.
example (M : PartialModel) : M.interp (!one) M.unit := And.intro rfl rfl
example (M : Model) : M.toPartial.interp (!(A -o B)) = M.interp (!(A -o B)) :=
  M.toPartial_interp _
example (M : PartialModel) (r : M.Resource) (ne : Not (r = M.unit)) :
    Not (M.interp (!A) r) := fun h => ne (And.left h)

-- The old equivalence is specific to exact models.
example (M : PartialModel) : M.Valid [one & A] (!A) := bangFromWithValid M A
example (M : PartialModel) : M.asResource.Valid [one & A] (!A) :=
  (M.asResource_valid _ _).mpr (bangFromWithValid M A)

-- In resource models, discarding a resource does not license duplication.
example : Not (Valid [one & atom 0] (!(atom 0))) := invalidBangFromWith 0
example : Not (Valid [one & atom 0] (atom 0 ** atom 0)) := invalidDuplicationFromWith 0
example : Not (Provable [one & atom 0] (!(atom 0))) := noBangFromWith 0
example : Not (Provable [one & atom 0] (atom 0 ** atom 0)) := noDuplicationFromWith 0
example : Valid [!A] (one & A) :=
  resourceSoundness (m := .free) (.withR (.weaken .oneR) (.derelict .id))
example : Valid [!A] (A ** A) := resourceSoundness (twice (m := .free) A)
example : Valid [!(A -o B), !A] (B ** B) := resourceSoundness (promotedTwice A B)

-- The same model admits surplus disposable tokens and rejects surplus strict ones.
example : (Budget.model 0).interp (!one) ((1, 0) : Budget.Stock) :=
  (Budget.model 0).bangGreatest (Budget.model 0).discardPersistent (fun _ h => h) _ rfl
example : Not ((Budget.model 0).interp one ((0, 1) : Budget.Stock)) := Nat.one_ne_zero
example : (Budget.model 0).interp (atom 1) ((1, 1) : Budget.Stock) := rfl
example : Not ((Budget.model 0).interp (atom 0) ((1, 1) : Budget.Stock)) :=
  fun h => Nat.one_ne_zero (And.right h)

-- The same derivations work for arbitrary partial models, in both modes.
example (M : PartialModel) : M.Valid [A -o B, A] B :=
  partialSoundness (application (m := .free) A B) M

example (M : PartialModel) : M.Valid [A, C] ((B + A) ** C) :=
  partialSoundness (choiceCuts A B C) M

-- Total models retain the original meaning, including nested implications.
example (M : Model) : M.toPartial.Valid [A & B, C] (A -o B -o C) <->
    M.Valid [A & B, C] (A -o B -o C) := M.toPartial_valid _ _

example : tokens.toPartial.Compatible (1 : Nat) (1 : Nat) := .intro (2 : Nat) rfl

example : Slots.model.interp (atom 0 ** atom 1)
    (Slots.union (Slots.single 0) (Slots.single 1)) :=
  (Slots.tensor 0 1 _).mpr (.intro (by decide) rfl)

example (i : Nat) (r : Slots.Resource) : Not (Slots.model.interp (atom i ** atom i) r) :=
  fun h => ((Slots.tensor i i r).mp h).left rfl

-- An occupied slot blocks extension by that slot alone.
example : Slots.model.interp (atom 0 -o zero) (Slots.single 0) :=
  (Slots.wandZero 0 _).mpr rfl

example : Not (Slots.model.interp (atom 0 -o zero) (Slots.single 1)) :=
  fun h => Bool.false_ne_true ((Slots.wandZero 0 _).mp h)

-- Total models validate this sequent, but the slot model refutes it.
example (M : Model) : M.Valid [A & (A -o zero)] zero := totalClash M A
example : Not (Provable [atom 0 & (atom 0 -o zero)] zero) := noSelfClash 0

-- Recover proofs from order inequalities, including empty and repeated contexts.
example : CutFree [A] ((A -o B) -o B) := by
  apply algebraValid_iff_cutFree.mp
  intro M
  unfold AlgebraModel.Valid
  rw [M.singleton, AlgebraModel.interp, <- M.residual, M.comm]
  exact M.evalHom _ _

example : Provable [] (!one) := completeness (fun M => M.boxUnit)

example : CutFree [A, A] (A ** A) := by
  apply algebraValid_iff_cutFree.mp
  intro M
  unfold AlgebraModel.Valid
  rw [AlgebraModel.context, M.singleton]
  exact M.refl _

example : AlgebraValid [!(A -o B), !A] (B ** B) :=
  algebraSoundness (promotedTwice A B)
example : Not (AlgebraValid [one & atom 0] (!(atom 0))) :=
  fun v => invalidBangFromWith 0 (algebraToResource v)

-- Pointwise additives validate distributivity. Both algebras below refute it.
example : Valid [A & (B + C)] ((A & B) + (A & C)) := resourceDistribution A B C
example : Not (AlgebraValid [atom 0 & (atom 1 + atom 2)] ((atom 0 & atom 1) + (atom 0 & atom 2))) :=
  fun v => Diamond.refutesDistribution (v Diamond.model)
example : Not (Lindenbaum.model.Valid [atom 0 & (atom 1 + atom 2)]
    ((atom 0 & atom 1) + (atom 0 & atom 2))) := countermodel noDistribution

end Logic.Tests

namespace Logic.FirstOrder.CutTests

-- The promoted assumption crosses an eigenvariable binder and is used twice.
example {H : List Ty} (s : Ty) {G : Context H} {A : Formula H}
    (g : Reusable G) (d : Provable G A) :
    CutFree G (.all s (.tensor (weakenFormula s A) (weakenFormula s A))) := by
  apply cutElimination
  have uses : Provable [Formula.bang A] (.all s (.tensor (weakenFormula s A)
      (weakenFormula s A))) := by
    apply Derives.allR
    exact .contract (.tensorR (Gamma := [Formula.bang (weakenFormula s A)])
      (Delta := [Formula.bang (weakenFormula s A)]) (.derelict .id) (.derelict .id))
  simpa only [List.append_nil] using Derives.cut (Delta := []) rfl (.promote g d) uses

-- Cut a witness introduction directly against existential elimination.
example {H : List Ty} {s : Ty} {G D : Context H} {A : Formula (s :: H)} {C : Formula H}
    (t : Term H s) (p : CutFree G (instantiate s t A))
    (q : CutFree (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s D)
      (weakenFormula s C)) : CutFree (G ++ D) C :=
  cutAdmissible (A := Formula.ex s A) (.exR p) (.exL q)

end Logic.FirstOrder.CutTests

namespace Logic.FirstOrder.Lists.Tests

-- A non-identity element transformation, with the same list parameter on both sides.
example {G : List Ty} {s : Ty} (P : Formula (s :: G)) :
    Proof .free [.listOf P .param] (.listOf (.conj P .top) .param) :=
  mapList (.allR (.lolliR (.withR .id .topR)))

-- Two equal head terms still require two occurrences of the head resource.
example {G : List Ty} {s : Ty} (P : Formula (s :: G)) (t : Term G s) :
    Proof .free [.base (instantiate s t P), .base (instantiate s t P)]
      (.listOf P (.cons t (.cons t .nil))) := by
  have head : Proof (s := s) .free [.base (instantiate s t P)] (.base (instantiate s t P)) :=
    .cases (fun _ _ => .id)
  exact consRight (V := [_]) (D := [_]) head
    (consRight (V := [_]) (D := []) head (nilRight P))

example : Not (Proof .full [Countermodel.owned] (.tensor Countermodel.owned Countermodel.owned)) :=
  Countermodel.noDuplication

-- Eliminate a displayed cut with an induction derivation as its producer.
example {G : List Ty} {s : Ty} (P : Formula (s :: G)) :
    Proof .free [.listOf P .param] (.listOf P .param) := by
  have inductionProof : Proof .full [.listOf P .param] (.listOf P .param) := by
    apply Proof.inductionList
    . intro H sigma
      exact .oneR
    . intro H sigma t ts
      exact Derives.tensorR (Gamma := [_]) (Delta := [_]) .id .id
  exact cutElimination (Proof.cut (D := []) rfl inductionProof (.cases (fun _ _ => .id)))

-- Moving one occurrence past its neighbor keeps the other copy of A.
example {G : List Ty} {s : Ty} (A B C : Assertion G s) (p : Proof .free [A, B, A] C) :
    Proof .free [B, A, A] C := exchange (.swap _ _ _) p

end Logic.FirstOrder.Lists.Tests

namespace Logic.Finitary.Tests
open FirstOrder (Ty)

-- Fuse two distinct inductions on an unknown list. Neither input supplies
-- cases for individual lists, and the result is in the same finite calculus.
example {G : List Ty} {s : Ty} (P Q R : FirstOrder.Formula (s :: G))
    (pq : FirstOrder.Provable [] (.all s (.lolli P Q)))
    (qr : FirstOrder.Provable [] (.all s (.lolli Q R))) :
    Derivation [Entry.listOf P, .listOf Q, .listOf R] .free [.atom 0] (.atom 2) :=
  cutAdmissible (D := []) (mapAt 0 1 rfl rfl pq) (mapAt 1 2 rfl rfl qr)

-- Eliminate a primitive cut between two nontrivial finite induction proofs.
example {G : List Ty} {s : Ty} (P : FirstOrder.Formula (s :: G)) :
    Derivation [Entry.listOf P, .listOf (.conj P .top)] .free [.atom 0] (.atom 0) := by
  let S := [Entry.listOf P, .listOf (.conj P .top)]
  have buildPair : Derivation S .full [.atom 0] (.atom 1) :=
    mapHead 0 1 rfl rfl (.lolliR (.withR .id .topR))
  have project : Derivation S .full [.atom 1] (.atom 0) :=
    mapHead 1 0 rfl rfl (.lolliR (.withL1 .id))
  exact cutElimination (.cut (D := []) rfl buildPair project)

-- An explicit full cut and a full local branch cut both disappear.
example {G s} (S : Signature G s) (A : Formula) : Derivation S .free [A] A := by
  have localProof : Logic.Provable [A] A := .cut (D := []) rfl .id .id
  exact cutElimination (.cut (D := []) rfl (propositional localProof) (propositional localProof))

-- Keep both occurrences, even when a fixed atom and a list atom commute.
example {G s} (S : Signature G s) (A B C : Formula) (p : Derivation S .free [A,B,A] C) :
    Derivation S .free [B,A,A] C := exchange (.swap _ _ _) p

end Logic.Finitary.Tests

namespace Logic.Positive.Tests

-- The producer uses both child hypotheses at a fork. Eliminate its cut
-- against a consumer with a disjunctive conclusion in the same signature.
example {G s} (P Q : FirstOrder.Formula (s :: G)) (f : FirstOrder.Provable [] (.lolli P Q)) :
    Derivation (trees P Q) .free [.atom 0] (.plus (.atom 1) .zero) :=
  cutElimination (.cut (D := []) rfl (treeMap P Q f) (propositional (.plusR1 .id)))

example {G s} (P : FirstOrder.Formula (s :: G)) :
    Derivation (lists P (.conj P .top)) .free [.atom 0] (.atom 1) :=
  listMap _ _ (.lolliR (.withR .id .topR))

-- Exchange is on resources. It also applies to mutually recursive predicates.
example (G : List FirstOrder.Ty) (s : FirstOrder.Ty) {C}
    (p : Derivation (parity G s) .free [.atom 0, .atom 1, .atom 0] C) :
    Derivation (parity G s) .free [.atom 1, .atom 0, .atom 0] C :=
  exchange (.swap _ _ _) p

end Logic.Positive.Tests

namespace Logic.Nominal.Tests

-- x, #a, y in chronological order. The later variable may denote a.
example : Admissible [.ordinary, .fresh, .ordinary] [7, 7, 2] :=
  .ordinary _ (.fresh _ (by intro h; cases h with | tail _ h => cases h) (.ordinary _ .nil))

example (n : Name) : Not (Admissible [.fresh, .ordinary] [n, n]) := by
  intro env
  cases env with
  | fresh _ h _ => exact h (.head _)

-- Two occurrences of one name cannot be reinterpreted as two distinct names.
example {a b : Name} (h : Not (a = b)) :
    Not (Bag.model.interp (.tensor (.atom a) (.atom b)) (Bag.add (Bag.single a) (Bag.single a))) := by
  intro p
  have eq := congrArg (fun r : Bag => r.count a) ((Bag.tensorSingles a b _).mp p)
  simp [Bag.add, Bag.single, h] at eq

example (a : Name) :
    Bag.model.interp (.tensor (.atom a) (.atom a)) (Bag.add (Bag.single a) (Bag.single a)) :=
  (Bag.tensorSingles _ _ _).mpr rfl

example (n : Name) : Cofinite (fun a => Not (a = n)) :=
  .intro [n] (fun a ha => by rintro rfl; exact ha (.head _))

end Logic.Nominal.Tests

namespace Logic.FirstOrder.Tests

-- A saved implication with a primitive cut can be used twice. Its empty
-- linear context contributes no assumptions to either application.
example {H K : List Ty} (A B : Formula H) (sigma : Substitution H K) :
    CutFree [substituteFormula sigma (.conj A B), substituteFormula sigma (.conj A B)]
      (.tensor (substituteFormula sigma A) (substituteFormula sigma A)) := by
  have project : Provable [] (.lolli (.conj A B) A) :=
    .cut (Gamma := []) (Delta := []) rfl (.lolliR (.withL1 .id)) .id
  have useOnce := applyTheorem project sigma (D := [substituteFormula sigma (.conj A B)]) .id
  exact .tensorR (Gamma := [_]) (Delta := [_]) useOnce useOnce

-- An open lemma contributes its linear assumption as well as the argument.
example {H K : List Ty} (A B : Formula H) (sigma : Substitution H K) :
    CutFree [substituteFormula sigma (.lolli A B), substituteFormula sigma A]
      (substituteFormula sigma B) :=
  applyTheorem (G := [.lolli A B]) .id sigma (D := [substituteFormula sigma A]) .id

end Logic.FirstOrder.Tests

namespace Logic.Nominal.Prefix.Tests
open FirstOrder

-- A later ordinary variable can be instantiated by an earlier fresh name.
example (k : Ty) :
    History.Map (.ordinary k (.fresh (.empty : History k []))) (.fresh .empty) :=
  .assignVar (freshTerm k) (.id _)

-- Fresh for any old typed term, including applications with many inputs.
example {k G s} (g : History k G) (t : Term G s) :
    Derivation .free g [] (.nabla (.fresh (freshTerm k) (weaken k t))) :=
  .nablaR (.freshR (.newest g t) .oneR)

-- Repeated occurrences refer to one binder. A cut consuming one commutes
-- through both generic introductions before it reaches reflexivity.
example (k : Ty) : Derivation .free (.empty : History k []) []
    (.nabla (.nabla (.equal (freshTerm k) (freshTerm k)))) := by
  apply cutElimination
  apply Derivation.cut (V := []) (D := []) (A := .one) rfl .oneR
  apply Derivation.nablaR
  apply Derivation.nablaR
  apply Derivation.reflR
  exact .id

-- Open both sides together twice. The middle sequent has a double
-- generic prefix; the principal cut reduces to implication-free FO proofs.
example {k G} (g : History k G) (A B : FirstOrder.Formula (k :: k :: G)) :
    Entails .free g (.nabla (.nabla (.fo (.conj A B)))) []
      (.nabla (.nabla (.fo (.plus A B)))) := by
  apply Entails.cutElimination
  apply Entails.cut (V := []) (D := []) (B := .nabla (.nabla (.fo A))) rfl
  . exact .generic (.generic (.foL (.fo (.withL1 .id))))
  . exact .generic (.generic (.foL (.fo (.plusR1 .id))))

-- A theorem requiring an extra token and its consumer each retain one copy.
example {k G} (g : History k G) (A : FirstOrder.Formula G) :
    Derivation .free g [A, A] (.nabla (.fo (.tensor (weakenFormula k A) (weakenFormula k A)))) := by
  apply applyTheorem (V := [A]) (D := [A]) (A := .nabla (.fo (weakenFormula k A)))
  . exact .nablaR (.fo .id)
  . exact .generic (.foL (.fo (.tensorR (Gamma := [_]) (Delta := [_]) .id .id)))

end Logic.Nominal.Prefix.Tests

namespace Logic.Nominal.Prefix.Tests
open FirstOrder

-- The equality can be spent rewriting just the second of two occurrences.
-- The unchanged occurrence must still be supplied to tensor right.
example {k G s} (g : History k G) (t u : Term G s) (F : FirstOrder.Formula (s :: G)) :
    Entails .free g (.equal t u) [instantiate s t F, instantiate s t F]
      (.fo (.tensor (instantiate s t F) (instantiate s u F))) :=
  .rewriteL (.forward F) (.swap _ _ [])
    (.fo (.exchange (.swap _ _ []) (.tensorR (Gamma := [_]) (Delta := [_]) .id .id)))

-- A reflexivity introduction cut against a backward rewrite reduces to the
-- original proof, with the unit used to pay for the equality still present.
example {k G s} (g : History k G) (t : Term G s) (F : FirstOrder.Formula (s :: G)) :
    Derivation .free g [.one, instantiate s t F] (.fo (instantiate s t F)) :=
  applyTheorem (V := [.one]) (D := [instantiate s t F])
    (.reflR t .id) (.rewriteL (.backward F) (.refl _) (.fo .id))

-- Genuinely dependent input binder, absent from the output. The following
-- cut must remove the opened name while crossing the output's own binder.
example {k G s} (g : History k G) (t : Term G s) :
    Derivation .free g [] (.nabla (.fresh (freshTerm k) (weaken k t))) := by
  let C : Goal k G := .nabla (.fresh (freshTerm k) (weaken k t))
  have paid : Derivation .full (.fresh g) [.one] (C.subst (weakeningSubstitution k)) := by
    apply Derivation.nablaR
    apply Derivation.freshR
    . exact .transport (.liftFresh (.dropFresh g)) (.newest g t)
    . exact .id
  exact applyTheorem (V := []) (D := [])
    (Derivation.nablaR (.reflR (freshTerm k) .oneR))
    (.nablaL (.equalL paid))

-- A full cut in which the producer itself opens a generic assumption.
example {k G} (g : History k G) (A : FirstOrder.Formula G) :
    Entails .free g (.nabla (.fo (weakenFormula k A))) [] (.fo (.conj A A)) := by
  apply Entails.cutElimination
  exact .cut (V := []) (D := []) (B := .fo A) rfl
    (.nablaL (.foL (.fo .id))) (.foL (.fo (.withR .id .id)))

end Logic.Nominal.Prefix.Tests

namespace Logic.Mutual.Tests

-- The tree and forest computations share code, but their invariants differ.
-- Eliminate a cut between a forest induction and a second use of that rule.
example {G s} (P : FirstOrder.Formula (s :: G)) :
    Derivation (treeForest P) .free 1 [] (.atom 1) := by
  have producer := treeForestTags (m := .full) P 1
  have consumer : Derivation (treeForest P) .full 1 [.atom 1] (.atom 1) := by
    apply Derivation.inductionFamily (fun _ => .one) (fun _ => .one)
    . exact fun _ => .oneR
    . intro k
      change Fin 3 at k
      cases k using Fin.cases with
      | zero => exact .id
      | succ j =>
        cases j using Fin.cases with
        | zero => exact .oneL .id
        | succ l =>
          cases l using Fin.cases with
          | zero => exact .oneL (.oneL .id)
          | succ z => exact Fin.elim0 z
    . exact .oneL .id
  exact cutElimination (.cut (V := []) (D := []) rfl producer consumer)

example : Not (Derivation (treeForest label) .full 0 [] .zero) := consistency leaf
example : Not (Derivation (treeForest label) .full 1 [] .zero) := consistency emptyForest

end Logic.Mutual.Tests

namespace Logic.FirstOrder.Indexed.Tests

-- The quantifier adjoints and a witness retraction validate this sequent
-- for an arbitrary typed body. Reflection produces a cut-free proof.
example {G s} (A : Formula (s :: G)) (t : Term G s) :
    CutFree [.all s A] (.ex s A) := by
  apply valid_iff_cutFree.mp
  intro M
  let L := M.fiber G
  change L.le (L.mul (M.all s (M.interp A)) L.unit) (M.ex s (M.interp A))
  rw [L.comm, L.leftId]
  exact L.trans (M.allInstance s t _) (M.exInstance s t _)

-- In a nonconstant doctrine, a single named token can witness an
-- existential, while the universal ranges over names absent from the bag.
example (k : Ty) :
    let body : Formula [k] := .atom {arity := 1, domain := fun _ => k} (fun _ => freshTerm k)
    Not (Valid [.ex k body] (.all k body)) := by
  intro body v
  let M := Nominal.NameModel.model
  have h := (Resource.validAgrees M _ _).mp (v (Resource.doctrine M)) Fin.elim0 (Nominal.Bag.single 1)
  rw [interpContextSingleton M (.ex k body) Fin.elim0] at h
  have eq : Nominal.Bag.single 1 = Nominal.Bag.single 2 := h (.intro (1 : Nat) rfl) (2 : Nat)
  have counts := congrArg (fun x : Nominal.Bag => x.count 1) eq
  contradiction

end Logic.FirstOrder.Indexed.Tests

namespace Logic.Certificate.Tests
open Formula

private def p : Formula := .atom 0
private def q : Formula := .atom 1
private def ident (A : Formula) : Tree := .node (.identity A) []

-- Reusing a proof still requires two occurrences of its linear assumption.
private def reused : List Entry :=
  [.mk (.identity p) [], .mk (.tensorR [p] [p] p p) [0,0]]

example : checkReferences reused ([p,p], p ** p) = true := by cbv
example : checkReferences reused ([p], p ** p) = false := by cbv

-- Exchange checks multisets, including the count of repeated resources.
example : accepts (.node (.exchange [p] [p,p] p) [ident p]) ([p,p],p) = false := by cbv
example : accepts (.node (.exchange [p,p] [p] (p ** p))
    [.node (.tensorR [p] [p] p p) [ident p,ident p]]) ([p],p ** p) = false := by cbv

-- Premise count, order, and exact conclusion are checked.
example : (Tree.node (.identity p) [ident p]).check = false := by cbv
example : (Tree.node (.tensorR [p] [q] p q) [ident q,ident p]).check = false := by cbv
example : accepts (ident p) ([q],q) = false := by cbv
example : (Tree.node (.withR [p] p q) [ident p,ident q]).check = false := by cbv
example : (Tree.node (.promote [p] p) [ident p]).check = false := by cbv

-- A bang assumption permits duplication and promotion.
private def reusableIdentity : Tree := .node (.derelict [] p p) [ident p]
example : accepts (.node (.promote [!p] p) [reusableIdentity]) ([!p],!p) = true := by cbv
private def twice : Tree :=
  .node (.contract [] p (p ** p))
    [.node (.tensorR [!p] [!p] p p) [reusableIdentity,reusableIdentity]]
example : accepts twice ([!p],p ** p) = true := by cbv

-- A reference must designate a previous checked conclusion.
example : checkReferences [.mk (.oneL [] one) [0]] ([one],one) = false := by cbv
example : checkReferences [.mk (.oneR) [], .mk (.oneL [] one) [1]] ([one],one) = false := by cbv
example : checkReferences [] ([],one) = false := by cbv

private def useImplication : Tree := .node (.lolliL [p] [] p q q) [ident p,ident q]
example : accepts useImplication ([p -o q,p],q) = true := by cbv
example : applyTheorem (ident (p -o q)) useImplication =
    some (.node (.cut [p -o q] [p] (p -o q) q) [ident (p -o q),useImplication]) := by cbv
example : applyTheorem (ident q) useImplication = none := by cbv
example : (applyTheorem (ident q) (.node .oneR [])).isNone = true := by cbv

-- Kernel theorem use of an actual accepted certificate.
example : CutFree [!p] (p ** p) := Certificate.cutFree (t := twice) (claim := ([!p],p ** p)) (by cbv)

-- Run the executable evaluator as well as the kernel reductions.
#guard checkReferences reused ([p,p], p ** p)
#guard !(checkReferences reused ([p], p ** p))
#guard twice.check

end Logic.Certificate.Tests

namespace Logic.Certificate.Tests
open Formula

-- Soundness rejects every possible certificate for these invalid sequents.
example (t : Tree) (i : Nat) : accepts t ([atom i], atom i ** atom i) = false := by
  cases h : accepts t ([atom i], atom i ** atom i) with
  | false => rfl
  | true => exact False.elim (noDuplication i (Certificate.sound h))

example (es : List Entry) (i : Nat) : checkReferences es ([atom i],one) = false := by
  cases h : checkReferences es ([atom i],one) with
  | false => rfl
  | true => exact False.elim (noDiscard i (referencesSound h))

end Logic.Certificate.Tests

namespace Logic.FirstOrder.Certificate.Tests

private def symbol : PredicateSymbol := { arity := 1, domain := fun _ => 0 }
private def body : Formula [0] := .atom symbol (fun _ => freshTerm 0)
private def witness : Term [] 0 :=
  .apply {arity := 0, domain := Fin.elim0, result := 0} (fun i => nomatch i)

private def identity (A : Formula []) : Tree := .node (.identity A) []
private def instanceProof : Tree := identity (instantiate 0 witness body)
private def universalElimination : Tree :=
  .node (.allL [] 0 body witness (instantiate 0 witness body)) [instanceProof]
private def universalToExistential : Tree :=
  .node (.exR [.all 0 body] 0 body witness) [universalElimination]

example : accepts universalToExistential (.mk [] [.all 0 body] (.ex 0 body)) = true := by cbv
example : (universalToExistential.hasCut) = false := by cbv

-- A universal introduction raises every side assumption into the body scope.
private def dependentIdentity : Tree :=
  .node (.lolliR [] body body) [.node (.identity body) []]
private def quantifiedIdentity : Tree :=
  .node (.allR [] 0 (.lolli body body)) [dependentIdentity]
example : accepts quantifiedIdentity (.mk [] [] (.all 0 (.lolli body body))) = true := by cbv

-- A closed term proof cannot masquerade as the eigenvariable premise.
example : (Tree.node (.allR [instantiate 0 witness body] 0 body) [instanceProof]).check = false := by cbv

-- A proof in a different variable context is rejected, even for a closed formula.
example : accepts (.node (.identity (H := [1]) .one) []) (.mk [0] [.one] .one) = false := by cbv

private def existentialIdentity : Tree :=
  .node (.exL [] 0 body (.ex 0 body))
    [.node (.exR [instantiate 0 (freshTerm 0) (weakenFormula 0 body)] 0
        (substituteFormula (liftSubstitution 0 (weakeningSubstitution 0)) body) (freshTerm 0))
      [.node (.identity body) []]]
example : accepts existentialIdentity (.mk [] [.ex 0 body] (.ex 0 body)) = true := by cbv

-- Saved references can cross scopes only when the rule explicitly requires it.
private def saved : List Entry :=
  [.mk [0] (.identity body) [],
   .mk [0] (.lolliR [] body body) [0],
   .mk [] (.allR [] 0 (.lolli body body)) [0]]
example : checkReferences saved (.mk [] [] (.all 0 (.lolli body body))) = true := by cbv

example : (applyTheorem [.all 0 body] [] (.ex 0 body) (.ex 0 body)
    universalToExistential existentialIdentity).isSome = true := by cbv

-- Extensional equality checks both argument values of an application.
private def binary : FunctionSymbol := {arity := 2, domain := fun _ => 0, result := 0}
example : (Term.apply binary (fun _ => witness)) =
    Term.apply binary (Fin.cases witness (fun _ => witness)) := by decide
example : decide ((Term.var (context := [0,0]) 0 rfl) =
    Term.var (context := [0,0]) 1 rfl) = false := by cbv

example : CutFree [.all 0 body] (.ex 0 body) :=
  Certificate.cutFree (t := universalToExistential)
    (claim := .mk [] [.all 0 body] (.ex 0 body)) (by cbv)

#guard quantifiedIdentity.check
#guard existentialIdentity.check
#guard checkReferences saved (.mk [] [] (.all 0 (.lolli body body)))

end Logic.FirstOrder.Certificate.Tests

namespace Logic.Certificate.FormatTests

private def p : Formula := .atom 0
private def q : Formula := .atom 1
private def identity : Tree := .node (.identity p) []
private def document : Document := .mk 1 ([p],p) (.tree identity)

#guard checkText (write document) ([p],p)
#guard !(checkText (write document) ([q],q))
#guard !(checkText (write {document with version := 2}) ([p],p))
#guard !(checkText "{" ([p],p))
#guard !(checkText (write document ++ " false") ([p],p))
#guard !(checkText (String.singleton (Char.ofNat 955)) ([p],p))

private def saved : Document :=
  .mk 1 ([p,p],.tensor p p) (.references
    [.mk (.identity p) [], .mk (.tensorR [p] [p] p p) [0,0]])
#guard checkText (write saved) ([p,p],.tensor p p)
#guard !(checkText (write {saved with claim := ([p],.tensor p p)}) ([p],.tensor p p))
#guard !(checkText (write (.mk 1 ([p],p) (.references [.mk (.identity p) [0]]))) ([p],p))
#guard !(checkText (write (.mk 1 ([p],.bang p) (.tree (.node (.promote [p] p) [identity]))))
    ([p],.bang p))

-- Exercise every formula tag, every rule tag, and both payload formats.
private def composite : Formula :=
  .tensor (.lolli (.conj p .one) (.plus q .zero)) (.bang .top)
private def rules : List Rule :=
  [.identity composite, .exchange [p,q] [q,p] p, .oneR, .oneL [p] p,
   .tensorR [p] [q] p q, .tensorL [] p q (.tensor p q), .lolliR [p] q p,
   .lolliL [p] [] p q q, .withR [p] p q, .withL1 [] p q p, .withL2 [] p q q,
   .plusR1 [p] p q, .plusR2 [q] p q, .plusL [] p q .top,
   .topR [p], .zeroL [p] q, .promote [.bang p] p,
   .derelict [] p p, .weaken [p] q p, .contract [] p p, .cut [p] [] p p]

private def roundTrips (d : Document) : Bool :=
  (read (write d)).toOption.map write == some (write d)

#guard rules.all (fun r => roundTrips (.mk 1 r.conclusion (.tree (.node r []))))
#guard roundTrips document && roundTrips saved

-- No text can certify contraction or weakening of an arbitrary atom.
example (source : String) (i : Nat) : checkText source ([.atom i], .tensor (.atom i) (.atom i)) = false := by
  cases h : checkText source ([.atom i], .tensor (.atom i) (.atom i)) with
  | false => rfl
  | true => exact False.elim (noDuplication i (textSound h))

example (source : String) (i : Nat) : checkText source ([.atom i], .one) = false := by
  cases h : checkText source ([.atom i], .one) with
  | false => rfl
  | true => exact False.elim (noDiscard i (textSound h))

end Logic.Certificate.FormatTests

namespace Logic.Certificate.Tests

-- Export uses suffix offsets, even when sibling proofs have different sizes.
private def unequalBranches : Tree :=
  .node (.tensorR [p] [.one,q] p q) [ident p, .node (.oneL [q] q) [ident q]]
example : checkReferences unequalBranches.entries ([p,.one,q],.tensor p q) = true := by cbv
example : (unequalBranches.entries.getLast?).map Entry.premises = some [2,0] := by cbv
example : unequalBranches.entries.any (fun e => e.rule.isCut) = false := by cbv
#guard checkReferences twice.entries ([.bang p],.tensor p p)

private def cutIdentity : Tree := .node (.cut [p] [] p p) [ident p,ident p]
example : cutIdentity.entries.any (fun e => e.rule.isCut) = true := by cbv
#guard checkReferences cutIdentity.entries ([p],p)

end Logic.Certificate.Tests

namespace Logic.FirstOrder.Certificate.Tests

example : checkReferences quantifiedIdentity.entries (.mk [] [] (.all 0 (.lolli body body))) = true := by cbv
#guard checkReferences universalToExistential.entries (.mk [] [.all 0 body] (.ex 0 body))
#guard checkReferences existentialIdentity.entries (.mk [] [.ex 0 body] (.ex 0 body))

private def claim : Sequent := .mk [] [] (.all 0 (.lolli body body))
private def document : Document :=
  .mk 1 (Raw.Sequent.encode claim) (.tree (Raw.Tree.encode quantifiedIdentity))
private def referenceDocument : Document :=
  .mk 1 (Raw.Sequent.encode claim) (.references (quantifiedIdentity.entries.map Raw.Entry.encode))

#guard checkText (write document) claim
#guard checkText (write referenceDocument) claim
#guard (readClaim (writeClaim claim)).toOption = some claim
#guard !(checkText (write {document with version := 2}) claim)
#guard !(checkText (write document) (.mk [] [] (.ex 0 body)))
#guard !(checkText "{" claim)
#guard !(checkText (write document ++ " false") claim)
#guard !(checkText (String.singleton (Char.ofNat 955)) claim)

-- Scope and sort failures are caught before a typed certificate is constructed.
example : (Raw.Term.var 0).infer [] = none := by cbv
example : (Raw.Term.var 1).infer [0] = none := by cbv
example : (Raw.Term.var 0).decode [0] 1 = none := by cbv
example : (Raw.Term.app (.mk [0] 0) []).infer [] = none := by cbv
example : (Raw.Term.app (.mk [] 0) [.app (.mk [] 0) []]).infer [] = none := by cbv
example : (Raw.Term.app (.mk [1] 0) [.app (.mk [] 0) []]).infer [] = none := by cbv
example : (Raw.Formula.atom [1] [.var 0]).decode [0] = none := by cbv
example : (Raw.Formula.all 1 (.atom [0] [.var 0])).decode [] = none := by cbv
example : (Raw.Rule.exR [] 0 (.atom [0] [.var 0]) (.app (.mk [] 1) [])).decode [] = none := by cbv

-- Both arguments and their positions survive a mixed-sort, nested application.
private def mixed : Raw.Term :=
  .app (.mk [0,1] 2) [.app (.mk [] 0) [], .var 0]
#guard ((mixed.decode [1] 2).map Raw.Term.encode).isSome
example : mixed.decode [0] 2 = none := by cbv

-- All quantifier rules round-trip through raw data and JSON.
private def serializable : List Tree :=
  [quantifiedIdentity, universalToExistential, existentialIdentity]
#guard serializable.all (fun t =>
  checkText (write (.mk 1 (Raw.Sequent.encode t.conclusion) (.tree (Raw.Tree.encode t)))) t.conclusion)
#guard serializable.all (fun t =>
  checkText (write (.mk 1 (Raw.Sequent.encode t.conclusion)
    (.references (t.entries.map Raw.Entry.encode)))) t.conclusion)

-- Wrong eigenvariable scopes remain rejected after serialization.
private def wrongScope : Tree :=
  .node (.allR [instantiate 0 witness body] 0 body) [instanceProof]
#guard !(checkText (write (.mk 1 (Raw.Sequent.encode wrongScope.conclusion)
  (.tree (Raw.Tree.encode wrongScope)))) wrongScope.conclusion)

end Logic.FirstOrder.Certificate.Tests

namespace Logic.FirstOrder.Certificate.Tests

private def p : Formula [] := instantiate 0 witness body
private def q : Formula [] := .bang (.plus .one .zero)
private def rules : List (Rule []) :=
  [.identity (.tensor (.lolli p q) (.conj .top q)),
   .exchange [p,q] [q,p] p, .oneR, .oneL [p] p, .tensorR [p] [q] p q,
   .tensorL [] p q (.tensor p q), .lolliR [p] q p, .lolliL [p] [] p q q,
   .withR [p] p q, .withL1 [] p q p, .withL2 [] p q q,
   .plusR1 [p] p q, .plusR2 [q] p q, .plusL [] p q .top,
   .topR [p], .zeroL [p] q, .promote [.bang p] p,
   .derelict [] p p, .weaken [p] q p, .contract [] p p,
   .allR [] 0 body, .allL [] 0 body witness p, .exR [p] 0 body witness,
   .exL [] 0 body p, .cut [p] [] p p]

-- Exercise the external encoding and typed reconstruction of every rule tag.
#guard rules.all (fun r =>
  let t := Tree.node r []
  let d := Document.mk 1 (Raw.Sequent.encode t.conclusion) (.tree (Raw.Tree.encode t))
  (read (write d)).toOption.map write == some (write d))
#guard rules.all (fun r =>
  let raw := Raw.Rule.encode r
  (raw.decode []).map (fun decoded => (Lean.toJson (Raw.Rule.encode decoded)).compress) ==
    some (Lean.toJson raw).compress)
#guard (mixed.decode [1] 2).map (fun t => (Lean.toJson (Raw.Term.encode t)).compress) ==
  some (Lean.toJson mixed).compress

end Logic.FirstOrder.Certificate.Tests

namespace Logic.FirstOrder.Certificate.Tests

-- Generic reconstruction theorems apply without reducing the input term.
example {G s} (t : FirstOrder.Term G s) :
    (Raw.Term.encode t).decode G s = some t := Raw.Term.decodeEncode t
example {G} (a : FirstOrder.Formula G) :
    (Raw.Formula.encode a).decode G = some a := Raw.Formula.decodeEncode a
example (t : Tree) : (Raw.Tree.encode t).decode = some t := Raw.Tree.decodeEncode t
example (es : List Entry) : (es.map Raw.Entry.encode).mapM Raw.Entry.decode = some es :=
  Raw.entriesRoundTrip es

example : (Document.ofTree claim quantifiedIdentity).check claim = true := by
  rw [Document.ofTreeCheck]
  cbv
example : (Document.ofTree wrongScope.conclusion wrongScope).check wrongScope.conclusion = false := by
  rw [Document.ofTreeCheck]
  cbv
example : (Document.ofReferences claim quantifiedIdentity.entries).check claim = true :=
  exportedReferencesAccepted (by cbv)

-- Three distinct sorts remain distinct across two binders and a free variable.
private def mixedBinders : Raw.Formula :=
  .all 0 (.ex 1 (.atom [0,1,2] [.var 1,.var 0,.var 2]))
#guard (mixedBinders.decode [2]).map (fun a => (Lean.toJson (Raw.Formula.encode a)).compress) ==
  some (Lean.toJson mixedBinders).compress
#guard (mixedBinders.decode [1]).isNone

end Logic.FirstOrder.Certificate.Tests

namespace Logic.Mutual.Certificate.Tests

private def ident (A : Formula) : Logic.Certificate.Tree := .node (.identity A) []
private def localFacts (k : Fin 3) : FirstOrder.Certificate.Tree :=
  .node (H := (treeClauses label).constructors[k].fields ++ []) .oneR []
private def localSteps : Fin 3 -> Logic.Certificate.Tree :=
  Fin.cases (ident .one)
    (Fin.cases (.node (.oneL [.atom 3] (.atom 3)) [ident (.atom 3)])
      (Fin.cases
        (.node (.oneL [.atom 1,.atom 5] (.tensor (.atom 1) (.atom 5)))
          [.node (.tensorR [.atom 1] [.atom 5] (.atom 1) (.atom 5))
            [ident (.atom 1),ident (.atom 5)]]) Fin.elim0))

private def tag (s : Fin 2) : Tree (treeForest label) s :=
  .inductionFamily [] (.atom s.val) (fun j => .atom j.val) (fun _ => .one)
    localFacts localSteps (ident (.atom s.val))

private theorem factsAccepted (k : Fin 3) :
    FirstOrder.Certificate.accepts (localFacts k)
      (.mk _ [] (Finitary.interpretFO (Positive.observation (treeClauses label) k) .one)) = true :=
  FirstOrder.Certificate.nodeAccepted .oneR [] rfl .nil

private theorem stepsAccepted (k : Fin 3) :
    Logic.Certificate.accepts (localSteps k)
      (Positive.branchPremises (treeClauses label).constructors[k]
        (slots (treeForest label) k .one (fun j => .atom j.val)),
       Finitary.replace (Positive.unfoldAtom (treeClauses label) k)
         (.atom ((treeForest label).result k).val)) = true := by
  cases k using Fin.cases with
  | zero =>
    change Logic.Certificate.accepts (localSteps 0) ([.one],.one) = true
    cbv
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      change Logic.Certificate.accepts (localSteps 1) ([.one,.atom 3],.atom 3) = true
      cbv
    | succ k =>
      cases k using Fin.cases with
      | zero =>
        change Logic.Certificate.accepts (localSteps 2)
          ([.one,.atom 1,.atom 5],.tensor (.atom 1) (.atom 5)) = true
        cbv
      | succ k => exact Fin.elim0 k

private theorem tagAccepted (s : Fin 2) : accepts (tag s) ([],.atom s.val) = true :=
  inductionAccepted factsAccepted stepsAccepted
    (Logic.Certificate.nodeAccepted (.identity (.atom s.val)) [] rfl .nil)

-- One invariant per sort proves both halves of the tree/forest family.
example : accepts (tag 0) ([],.atom 0) = true := tagAccepted 0
example : accepts (tag 1) ([],.atom 1) = true := tagAccepted 1
example : (tag 0).hasCut = false := by cbv
#guard (tag 0).check && (tag 1).check
example : Derivation (treeForest label) .free 0 [] (.atom 0) :=
  Certificate.cutFree (tagAccepted 0)

-- Reject a missing recursive resource and an incorrect ordinary-field scope.
private def badSteps : Tree (treeForest label) 0 :=
  .inductionFamily [] (.atom 0) (fun j => .atom j.val) (fun _ => .one)
    localFacts (fun _ => ident .one) (ident (.atom 0))
private def badScopes : Tree (treeForest label) 0 :=
  .inductionFamily [] (.atom 0) (fun j => .atom j.val) (fun _ => .one)
    (fun _ => .node (H := []) .oneR []) localSteps (ident (.atom 0))
private def discardedInvariant : Tree (treeForest label) 0 :=
  .inductionFamily [] .one (fun j => .atom j.val) (fun _ => .one)
    localFacts localSteps (.node .oneR [])
#guard !badSteps.check
#guard !badScopes.check
#guard !discardedInvariant.check
#guard !(accepts (tag 0) ([],.atom 1))

-- The single-sort format covers positive declarations as well.
private def units : Nat -> Logic.Certificate.Tree
  | 0 => .node .oneR []
  | n + 1 => .node (.oneL (List.replicate n .one) .one) [units n]
private def positiveUnit : Tree (singleSort (treeClauses label)) 0 :=
  .inductionFamily [] .one (fun _ => .one) (fun _ => .one)
    localFacts (fun k => units ((treeClauses label).constructors[k].children + 1)) (units 1)
example : accepts positiveUnit ([],.one) = true := by cbv
example : Positive.Derivation (treeClauses label) .full [] .one :=
  positiveSound (t := positiveUnit) (claim := ([],.one)) (by cbv)
#guard positiveUnit.check

-- Cuts compose checked inductions; both linear contexts remain in the claim.
private def tagUse : Tree (treeForest label) 0 :=
  .inductionFamily [.atom 0] (.tensor (.atom 0) (.atom 0))
    (fun j => .atom j.val) (fun _ => .one) localFacts localSteps
    (.node (.tensorR [.atom 0] [.atom 0] (.atom 0) (.atom 0))
      [ident (.atom 0),ident (.atom 0)])
private def composed : Tree (treeForest label) 0 :=
  .cut [] [] (.atom 0) (.tensor (.atom 0) (.atom 0)) (tag 0) tagUse
example : accepts composed ([],.tensor (.atom 0) (.atom 0)) = true := by
  apply cutAccepted (tagAccepted 0)
  apply inductionAccepted (f := treeForest label) (s := 0) factsAccepted stepsAccepted
  change Logic.Certificate.accepts
    (.node (.tensorR [.atom 0] [.atom 0] (.atom 0) (.atom 0))
      [ident (.atom 0),ident (.atom 0)])
    ([.atom 0,.atom 0],.tensor (.atom 0) (.atom 0)) = true
  cbv
example : composed.hasCut = true := by cbv
#guard (applyTheorem [] [] (.atom 0) (.tensor (.atom 0) (.atom 0)) (tag 0) tagUse).isSome
#guard (applyTheorem [] [] (.atom 1) (.tensor (.atom 0) (.atom 0)) (tag 0) tagUse).isNone

-- A cut inside a component proof is counted even when induction is the root.
private def embeddedCut : Tree (treeForest label) 0 :=
  .inductionFamily [] (.atom 0) (fun j => .atom j.val) (fun _ => .one)
    localFacts localSteps
    (.node (.cut [.atom 0] [] (.atom 0) (.atom 0))
      [ident (.atom 0),ident (.atom 0)])
#guard embeddedCut.check && embeddedCut.hasCut

-- Tags are freely provable properties. Owned label resources are not duplicable.
example (t : Tree (treeForest label) 0) :
    accepts t ([.atom 2],.tensor (.atom 2) (.atom 2)) = false := by
  cases h : accepts t ([.atom 2],.tensor (.atom 2) (.atom 2)) with
  | false => rfl
  | true => exact False.elim (noTreeDuplication (Certificate.sound h))

example (t : Tree (treeForest label) 0) : accepts t ([],.zero) = false := by
  cases h : accepts t ([],.zero) with
  | false => rfl
  | true => exact False.elim (consistency leaf (Certificate.sound h))

end Logic.Mutual.Certificate.Tests

namespace Logic.Nominal.Prefix.Certificate.Tests
open FirstOrder

private def old : History 0 [0] := .ordinary 0 .empty
private def shared : History 0 [0,0] := .fresh old
private def name : Term [0,0] 0 := freshTerm 0
private def earlier : Term [0,0] 0 := weaken 0 (freshTerm 0)
private def evidence : FreshTree shared := .newest old (freshTerm 0)
private def pay (G : List Ty) : FirstOrder.Certificate.Tree := .node (H := G) .oneR []
private def ident {G} (A : FirstOrder.Formula G) : FirstOrder.Certificate.Tree := .node (.identity A) []

example : evidence.accepts (.mk 0 name earlier) = true := by cbv
example : evidence.accepts (.mk 0 name name) = false := by cbv
private def transported : FreshTree (.ordinary 1 shared) := .transport (.dropOrdinary 1 shared) evidence
example : transported.accepts (.mk 0 (weaken 1 name) (weaken 1 earlier)) = true := by cbv
private def restricted : FreshTree shared :=
  .restrict (.here shared) name earlier (.transport (.dropFresh shared) evidence)
example : restricted.accepts (.mk 0 name earlier) = true := by cbv
private def badRestriction : FreshTree shared :=
  .restrict (.here shared) earlier name (.transport (.dropFresh shared) evidence)
#guard !badRestriction.check

private def freshGoal : Tree old :=
  .nablaR [] (.fresh name earlier) (.freshR [] name earlier evidence (pay [0,0]))
example : accepts freshGoal ([],.nabla (.fresh name earlier)) = true := by cbv
example : freshGoal.hasCut = false := by cbv

private def nested : Tree (.empty : History 0 []) :=
  .nablaR [] (.nabla (.equal (freshTerm 0) (freshTerm 0)))
    (.nablaR [] (.equal (freshTerm 0) (freshTerm 0)) (.reflR [] (freshTerm 0) (pay [0,0])))
#guard nested.check

-- A true test cannot consume an unrelated ordinary linear token.
private def unpaid : Tree shared := .reflR [NameModel.token] name (pay [0,0])
example : unpaid.check = false := by cbv
private def wrongScope : Tree shared := .reflR [] name (pay [])
example : wrongScope.check = false := by cbv

-- Both occurrences of the binary predicate's argument denote the same name.
private def repeated : FirstOrder.Formula [0] :=
  .atom (.mk 2 (fun _ => 0)) (fun _ => freshTerm 0)
private def projection : UseTree (.empty : History 0 []) :=
  .generic (.fo (.conj repeated .top)) (.fo repeated) []
    (.foL (.conj repeated .top) [] (.fo repeated)
      (.fo [.conj repeated .top] repeated
        (.node (.withL1 [] repeated .top repeated) [ident repeated])))
example : projection.accepts (.nabla (.fo (.conj repeated .top)),[],.nabla (.fo repeated)) = true := by cbv
#guard projection.check && !projection.hasCut

private def openUnit : UseTree (.empty : History 0 []) :=
  .nablaL (.fo .one) [] (.fo .one) (.foL .one [] (.fo .one) (.fo [.one] .one (ident (G := [0]) .one)))
private def genericUnit : Tree (.empty : History 0 []) :=
  .nablaR [] (.fo .one) (.fo [] .one (pay [0]))
private def applied : Application (.empty : History 0 []) := .mk genericUnit openUnit
example : applied.accepts ([],.fo .one) = true := by cbv
example : Derivation .free (.empty : History 0 []) [] (.fo .one) :=
  Application.acceptedSound (a := applied) (claim := ([],.fo .one)) (by cbv)
#guard (compose (.nabla (.fo (.conj repeated .top))) (.nabla (.fo repeated))
    (.nabla (.fo repeated)) [] [] projection (.identity (.nabla (.fo repeated)))).isSome

private def ordinary : History 0 [0,0] := .ordinary 0 (.ordinary 0 .empty)
private def template : FirstOrder.Formula [0,0,0] :=
  .atom (.mk 2 (fun _ => 0)) (fun _ => freshTerm 0)
private def before : FirstOrder.Formula [0,0] := instantiate 0 name template
private def after : FirstOrder.Formula [0,0] := instantiate 0 earlier template
private def rewrite : UseTree ordinary :=
  .rewriteForward name earlier template [before] [] (.fo after) (.fo [after] after (ident after))
private def reverseRewrite : UseTree ordinary :=
  .rewriteBackward name earlier template [after] [] (.fo before) (.fo [before] before (ident before))
#guard rewrite.check && reverseRewrite.check
example : rewrite.accepts (.equal name earlier,[before],.fo after) = true := by cbv
private def lostOccurrence : UseTree ordinary :=
  .rewriteForward name earlier template [before,before] [] (.fo after) (.fo [after] after (ident after))
example : lostOccurrence.check = false := by cbv
private def wrongDirection : UseTree ordinary :=
  .rewriteForward name earlier template [before] [] (.fo before) (.fo [before] before (ident before))
#guard !wrongDirection.check

private def freshLeft : UseTree shared := .freshL name earlier [] (.fo .one)
  (.fo [.one] .one (ident (G := [0,0]) .one))
private def equalLeft : UseTree ordinary := .equalL name earlier [] (.fo .one)
  (.fo [.one] .one (ident (G := [0,0]) .one))
#guard freshLeft.check && equalLeft.check

-- A template can rewrite a free occurrence underneath an ordinary binder.
private def boundTemplate : FirstOrder.Formula [0,0,0] :=
  .all 0 (.atom (.mk 2 (fun _ => 0)) (Fin.cases (weaken 0 (freshTerm 0)) (fun _ => freshTerm 0)))
private def boundBefore : FirstOrder.Formula [0,0] := instantiate 0 name boundTemplate
private def boundAfter : FirstOrder.Formula [0,0] := instantiate 0 earlier boundTemplate
private def boundRewrite : UseTree ordinary :=
  .rewriteForward name earlier boundTemplate [boundBefore] [] (.fo boundAfter)
    (.fo [boundAfter] boundAfter (ident boundAfter))
#guard boundRewrite.check

private def cutGoal : Tree (.empty : History 0 []) :=
  .cut [] [] .one (.nabla (.equal (freshTerm 0) (freshTerm 0))) (pay [])
    (.nablaR [.one] (.equal (freshTerm 0) (freshTerm 0))
      (.reflR [.one] (freshTerm 0) (ident (G := [0]) .one)))
#guard cutGoal.check && cutGoal.hasCut
private def useChain : UseTree (.empty : History 0 []) :=
  .cut (.nabla (.fo (.conj repeated .top))) (.nabla (.fo repeated))
    (.nabla (.fo repeated)) [] [] projection (.identity (.nabla (.fo repeated)))
#guard useChain.check && useChain.hasCut

example (c : FreshTree (.fresh (.empty : History 0 []))) :
    c.accepts (.mk 0 (freshTerm 0) (freshTerm 0)) = false := by
  cases h : c.accepts (.mk 0 (freshTerm 0) (freshTerm 0)) with
  | false => rfl
  | true =>
    exact False.elim (NameModel.noSelfFresh 0 (.nablaR (.freshR (c.acceptedSound h) .oneR)))

-- These rejection statements quantify over every possible certificate.
example (t : Tree (.empty : History 0 [])) :
    accepts t ([],.nabla (.fresh (freshTerm 0) (freshTerm 0))) = false := by
  cases h : accepts t ([],.nabla (.fresh (freshTerm 0) (freshTerm 0))) with
  | false => rfl
  | true => exact False.elim (NameModel.noSelfFresh 0 (Certificate.sound h))
example (t : Tree shared) : accepts t ([NameModel.token],.equal name name) = false := by
  cases h : accepts t ([NameModel.token],.equal name name) with
  | false => rfl
  | true => exact False.elim (NameModel.noDiscardAtEquality shared name (Certificate.sound h))
example {k G} (g : History k G) (t : Tree g) : accepts t ([],.fo .zero) = false := by
  cases h : accepts t ([],.fo .zero) with
  | false => rfl
  | true => exact False.elim (NameModel.consistency g (Certificate.sound h))

end Logic.Nominal.Prefix.Certificate.Tests

namespace Logic.Nominal.Prefix.Certificate.Tests

-- A later ordinary variable may denote an earlier fresh declaration.
private def later : Tree (.ordinary 0 shared) :=
  .reflR [] (FirstOrder.freshTerm 0) (pay [0,0,0])
private def instantiated : Plan shared :=
  .instantiate (.assignVar name (.id shared)) (.proof later)
example : instantiated.accepts ([],.equal name name) = true := by cbv

private def testUse : UseTree shared := .equalL name name [] (.fo .one)
  (.fo [.one] .one (ident (G := [0,0]) .one))
private def chained : Plan shared := .apply instantiated testUse
example : chained.accepts ([],.fo .one) = true := by cbv
example : Derivation .free shared [] (.fo .one) :=
  Plan.acceptedSound (p := chained) (claim := ([],.fo .one)) (by cbv)
#guard chained.check

-- A composed plan retains both stages and checks the matching specification.
private def wrongUse : UseTree shared := .equalL name earlier [] (.fo .one)
  (.fo [.one] .one (ident (G := [0,0]) .one))
#guard !(Plan.apply instantiated wrongUse).check
#guard !(Plan.apply (.proof unpaid) testUse).check
#guard !(chained.accepts ([NameModel.token],.fo .one))

-- The producer's linear context survives application and instantiation.
private def tokenProof : Tree shared := .fo [NameModel.token] NameModel.token (ident (G := [0,0]) NameModel.token)
private def tokenPlan : Plan shared := .apply (.proof tokenProof) (.identity (.fo NameModel.token))
example : tokenPlan.accepts ([NameModel.token],.fo NameModel.token) = true := by cbv
example : tokenPlan.accepts ([],.fo NameModel.token) = false := by cbv

end Logic.Nominal.Prefix.Certificate.Tests

namespace Logic.HigherOrder.Tests
open Examples

-- Type-constructor arity and type-scheme instantiation are part of the syntax.
example : TypeExpr.subst (fun _ : Fin 1 => nat)
    (TypeExpr.arrow (.param 0) (.con 1 (fun _ => .param 0))) = .arrow nat (list nat) := rfl
example : model.types.interp (list nat) = List Nat := rfl
example : model.types.interp (.arrow nat nat) = (Nat -> Nat) := rfl
example : eval model (polymorphicIdentity (G := []) nat) emptyEnv (7 : Nat) = (7 : Nat) := rfl
example : eval model (polymorphicIdentity (G := []) (list nat)) emptyEnv ([1,2,3] : List Nat) = ([1,2,3] : List Nat) := rfl
example : eval model (polymorphicIdentity (G := []) (.arrow nat nat)) emptyEnv Nat.succ (4 : Nat) = (5 : Nat) := rfl

private def redex : Term signature [] nat := .app (identity nat) (numeral 7)
example : reduce redex = some (numeral 7) := rfl
example : (normalizeFuel 0 redex).finished = false := rfl
example : (normalizeFuel 1 redex).finished = true := rfl
example : (normalizeFuel 1 redex).term = numeral 7 := rfl
example : Convert redex (numeral 7) := (normalizeFuelCorrect 1 redex).1
example : BetaNormal (normalizeFuel 1 redex).term := (normalizeFuelCorrect 1 redex).2 rfl
example : (normalizeFuel 0 (numeral (G := []) 7)).finished = true := rfl

-- An older free variable stays free when substitution enters a new binder.
private def captureTest : Term signature [nat] (.arrow nat nat) :=
  .app (.lam (.lam (.var (.there .here)))) (.var .here)
example : reduce captureTest = some (.lam (.var (.there .here))) := rfl
example : Not (Convert (.lam (S := signature) (G := [nat]) (A := nat) (.var (.there .here)))
    (.lam (.var .here))) := captureChangesMeaning
example : Not (Convert (identity (G := []) nat) (.lam (numeral 0))) := identityNotConstant
example : Not (Convert (numeral (G := []) 0) (numeral 1)) := numeralSeparation (by decide)

-- Higher-order application uses a function-valued argument twice. This is
-- ordinary lambda-term usage, not duplication of a linear formula assumption.
private def twice : Term signature [] (.arrow (.arrow nat nat) (.arrow nat nat)) :=
  .lam (.lam (.app (.var (.there .here)) (.app (.var (.there .here)) (.var .here))))
private def twiceIdentity : Term signature [] nat :=
  .app (.app twice (identity nat)) (numeral 7)
example : (normalizeFuel 3 twiceIdentity).finished = false := rfl
example : (normalizeFuel 4 twiceIdentity).finished = true := rfl
example : (normalizeFuel 4 twiceIdentity).term = numeral 7 := rfl
example : (normalizeFuel 4 twiceIdentity).term = (normalizeFuel 20 twiceIdentity).term :=
  normalizeFuelUnique 4 20 twiceIdentity rfl rfl
example : Convert twiceIdentity redex := convertOfReductionEq twiceIdentity redex 4 1 rfl
example : eval model (normalizeFuel 2 twiceIdentity).term emptyEnv = eval model twiceIdentity emptyEnv :=
  normalizeFuelSound 2 twiceIdentity model emptyEnv

-- Reduction also visits lambda bodies and neutral application arguments.
private def underLambda : Term signature [] (.arrow nat nat) :=
  .lam (.app (identity nat) (.var .here))
example : reduce underLambda = some (identity nat) := rfl
private def inArgument : Term signature [.arrow nat nat] nat :=
  .app (.var .here) (.app (identity nat) (numeral 2))
example : reduce inArgument = some (.app (.var .here) (numeral 2)) := rfl

-- Eta conversion is available, but the beta evaluator does not eta-reduce.
private def etaForm : Term signature [.arrow nat nat] (.arrow nat nat) :=
  .lam (.app (.var (.there .here)) (.var .here))
example : Convert etaForm (.var .here) := Convert.eta (S := signature) (G := [.arrow nat nat]) (A := nat) (B := nat) (.var .here)
example : reduce etaForm = none := rfl
example : BetaNormal etaForm := (reduceNone_iff etaForm).mp rfl

-- Signature constants remain opaque to beta reduction, even when the
-- concrete model assigns identity to one of them.
example : reduce (.app (polymorphicIdentity (G := []) nat) (numeral 3)) = none := rfl

-- Two different redex choices have a common reduct; no evaluation strategy
-- is assumed in the confluence theorem.
private def twoRedexes : Term signature [] nat :=
  .app (identity nat) (.app (identity nat) (numeral 5))
example : Step twoRedexes (.app (identity nat) (numeral 5)) := .beta _ _
example : Step twoRedexes (.app (identity nat) (numeral 5)) :=
  .appRight (identity nat) (.beta _ _)
example : BetaSteps twoRedexes (numeral 5) :=
  .cons (.beta _ _) (.single (.beta _ _))
private def branching : Term signature [] nat :=
  .app (.lam (numeral 0)) (.app (identity nat) (numeral 5))
example : Step branching (numeral 0) := .beta _ _
example : Step branching (.app (.lam (numeral 0)) (numeral 5)) :=
  .appRight (.lam (numeral 0)) (.beta _ _)
example : Exists fun w => BetaSteps (numeral (G := []) 0) w /\
    BetaSteps (.app (.lam (numeral 0)) (numeral 5)) w :=
  betaConfluence (t := branching) (.single (.beta _ _))
    (.single (.appRight (.lam (numeral 0)) (.beta _ _)))
example {S G A} {t u v : Term S G A} (p : BetaSteps t u) (q : BetaSteps t v)
    (hu : BetaNormal u) (hv : BetaNormal v) : u = v := betaNormalUnique p q hu hv

end Logic.HigherOrder.Tests

namespace Logic.HigherOrder.Tests
open Examples

-- Strong normalization quantifies over every signature, open context and type.
example {S G A} (t : Term S G A) : StronglyNormalizing t := strongNormalization t
example {S G A} : WellFounded (fun u t : Term S G A => Step t u) := betaWellFounded
example {S G A} (t : Term S G A) : Exists fun n => (normalizeFuel n t).finished = true :=
  sufficientFuel t
example {S G A} (t : Term S G A) : BetaNormal (normalize t) := (normalizeCorrect t).2
example {S G A} (t : Term S G A) : normalize (normalize t) = normalize t := normalizeIdempotent t

-- Computation agrees with previously checked finite reductions.
example : normalize twiceIdentity = numeral 7 := (normalizeFuelAgrees twiceIdentity 4 rfl).symm
example : normalize redex = numeral 7 := (normalizeFuelAgrees redex 1 rfl).symm
example : normalize captureTest = .lam (.var (.there .here)) :=
  (normalizeFuelAgrees captureTest 1 rfl).symm
example : checkBeta twiceIdentity redex = true := by
  rw [checkBeta, <- normalizeFuelAgrees twiceIdentity 4 rfl, <- normalizeFuelAgrees redex 1 rfl]
  decide
example : BetaEquivalent twiceIdentity redex :=
  (betaEquivalent_iff_normalize_eq _ _).mpr
    ((normalizeFuelAgrees twiceIdentity 4 rfl).symm.trans (normalizeFuelAgrees redex 1 rfl))
example : checkBeta (numeral (G := []) 0) (numeral 1) = false := by
  rw [checkBeta, normalizeOfNormal ((reduceNone_iff _).mp rfl),
    normalizeOfNormal ((reduceNone_iff _).mp rfl)]
  decide

-- Equality encodings retain binder types and polymorphic type instances.
example : identity (G := []) nat = identity nat := by decide
example : Not (identity (G := []) nat = .lam (numeral 0)) := by decide
example : Not ((polymorphicIdentity (G := []) nat).encode =
    (polymorphicIdentity (G := []) (list nat)).encode) := by decide
example : Not ((identity (G := []) nat).encode = (identity (G := []) (list nat)).encode) := by decide
example {a n} (A B : TypeExpr a n) (h : A.encode = B.encode) : A = B := A.encodeInjective B h

-- Beta-normal eta expansions remain distinct for the beta-only checker.
example : checkBeta etaForm (.var .here) = false := by
  rw [checkBeta, normalizeOfNormal ((reduceNone_iff etaForm).mp rfl),
    normalizeOfNormal ((reduceNone_iff _).mp rfl)]
  decide
example : Not (BetaEquivalent etaForm (.var .here)) :=
  (checkBetaRejects _ _).mp (by
    rw [checkBeta, normalizeOfNormal ((reduceNone_iff etaForm).mp rfl),
      normalizeOfNormal ((reduceNone_iff _).mp rfl)]
    decide)
example : Convert etaForm (.var .here) :=
  Convert.eta (S := signature) (G := [.arrow nat nat]) (A := nat) (B := nat) (.var .here)

-- Opaque polymorphic constants do not acquire a delta rule from their model.
example : checkBeta (polymorphicIdentity (G := []) nat) (identity nat) = false := by
  rw [checkBeta, normalizeOfNormal ((reduceNone_iff _).mp rfl),
    normalizeOfNormal ((reduceNone_iff _).mp rfl)]
  decide
example {S G A} {t u : Term S G A} (p : BetaEquivalent t u) (sigma : Substitution S G G) :
    BetaEquivalent (subst sigma t) (subst sigma u) := p.substitution sigma
example {S G A} (t : Term S G A) (M : Model S) (env : Environment M G) :
    eval M (normalize t) env = eval M t env := normalizeSound t M env

private def iteratedTwice : Nat -> Term signature [] (.arrow nat nat)
  | 0 => identity nat
  | n + 1 => .app twice (iteratedTwice n)

-- Compiled execution is regression evidence, separate from the kernel proofs.
#eval do
  unless checkBeta twiceIdentity (numeral 7) do
    throw (IO.userError "higher-order beta normalization failed")
  unless checkBeta (.app (iteratedTwice 5) (numeral 9)) (numeral 9) do
    throw (IO.userError "higher-order repeated application failed")
  if checkBeta etaForm (.var .here) then
    throw (IO.userError "beta checker incorrectly included eta")
  if checkBeta (numeral (G := []) 0) (numeral 1) then
    throw (IO.userError "beta checker identified distinct constants")
  IO.println "Higher-order normalization runtime regressions passed."

-- The complete checker includes eta and preserves capture conditions.
example {S G A} (t : Term S G A) : BetaEta.StronglyNormalizing t :=
  BetaEta.strongNormalization t
example {S G A} (t u : Term S G A) : checkBetaEta t u = true <-> Convert t u :=
  checkBetaEta_iff t u
example {S G A} (t : Term S G A) : BetaEta.normalize (BetaEta.normalize t) = BetaEta.normalize t :=
  BetaEta.normalizeIdempotent t
example : checkBetaEta etaForm (.var .here) = true :=
  (checkBetaEta_iff _ _).mpr
    (Convert.eta (S := signature) (G := [.arrow nat nat]) (A := nat) (B := nat) (.var .here))
example : checkBetaEta (numeral (G := []) 0) (numeral 1) = false := by
  rw [checkBetaEta, BetaEta.normalizeOfNormal ((BetaEta.reduceNone_iff _).mp rfl),
    BetaEta.normalizeOfNormal ((BetaEta.reduceNone_iff _).mp rfl)]
  decide
example : checkBetaEta captureTest (.lam (.var .here)) = false :=
  (checkBetaEtaRejects _ _).mpr (fun p => captureChangesMeaning ((Convert.beta _ _).symm.trans p))
example : BetaEta.prune BetaEta.PartialRenaming.drop
    (.lam (S := signature) (G := [nat]) (A := nat) (.var (.there .here))) = none := rfl
example : BetaEta.prune BetaEta.PartialRenaming.drop
    (.lam (S := signature) (G := [nat]) (A := nat) (.var .here)) =
      some (identity (G := []) nat) := rfl

private def dependentEta : Term signature [.arrow nat (.arrow nat nat)] (.arrow nat nat) :=
  .lam (.app (.app (.var (.there .here)) (.var .here)) (.var .here))
example : BetaEta.reduce dependentEta = none := rfl
example : checkBetaEta dependentEta (identity nat) = false := by
  rw [checkBetaEta, BetaEta.normalizeOfNormal ((BetaEta.reduceNone_iff _).mp rfl),
    BetaEta.normalizeOfNormal ((BetaEta.reduceNone_iff _).mp rfl)]
  decide

private def nestedEta : Term signature [.arrow nat (.arrow nat nat)] (.arrow nat (.arrow nat nat)) :=
  .lam (.lam (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here)))
example : BetaEta.Step underLambda (identity nat) := .eta (A := nat) (B := nat) (identity nat)
example : BetaEta.Step underLambda (identity nat) := .lam (.beta _ _)
example : BetaEta.Join (identity (G := []) nat) (identity nat) :=
  BetaEta.localConfluence (t := underLambda) (.eta (A := nat) (B := nat) (identity nat)) (.lam (.beta _ _))

#eval do
  unless checkBetaEta etaForm (.var .here) do
    throw (IO.userError "beta/eta checker rejected eta")
  unless checkBetaEta nestedEta (.var .here) do
    throw (IO.userError "beta/eta checker failed beneath nested binders")
  unless checkBetaEta (.app (iteratedTwice 5) (numeral 9)) (numeral 9) do
    throw (IO.userError "beta/eta checker failed repeated application")
  unless checkBetaEta underLambda (identity nat) do
    throw (IO.userError "beta/eta critical overlap failed")
  if checkBetaEta dependentEta (identity nat) then
    throw (IO.userError "beta/eta checker dropped a used variable")
  if checkBetaEta captureTest (.lam (.var .here)) then
    throw (IO.userError "beta/eta checker captured a variable")
  if checkBetaEta (polymorphicIdentity (G := []) nat) (identity nat) then
    throw (IO.userError "beta/eta checker unfolded an opaque constant")
  if checkBetaEta (numeral (G := []) 0) (numeral 1) then
    throw (IO.userError "beta/eta checker identified distinct constants")
  IO.println "Higher-order beta/eta runtime regressions passed."

end Logic.HigherOrder.Tests

namespace Logic.Labelled.Tests

-- Empty label types and repeated occurrences are both supported.
example : Derives (Atom := Empty) .free [] .one := .oneR
example (a b : Bool) : Derives .free [.atom a, .atom b, .atom a]
    (.tensor (.atom a) (.tensor (.atom b) (.atom a))) :=
  .tensorR (G := [.atom a]) (D := [.atom b, .atom a]) .id
    (.tensorR (G := [.atom b]) (D := [.atom a]) .id .id)
example (a : Bool) : Not (Derives .full [.atom a] (.tensor (.atom a) (.atom a))) := noDuplication a
example : Formula.ofNat (decodeLabel [true,false,true])
    ((Formula.tensor (.atom true) (.atom false)).toNat (labelIndex [true,false,true])) =
      .tensor (.atom true) (.atom false) := by decide

end Logic.Labelled.Tests

namespace Logic.HigherOrder.Linear.Tests
open Logic.HigherOrder.Examples

private def P : Formula signature nat [] := atom (numeral 0)
private def Q : Formula signature nat [] := atom (numeral 1)
private def betaTerm : Term signature [] nat := .app (identity nat) (numeral 0)

example : atom betaTerm = P := (atom_eq_iff _ _).mpr (.beta _ _)
example : Derives .free [P,Q] (.tensor (atom betaTerm) Q) := by
  rw [(atom_eq_iff betaTerm (numeral 0)).mpr (.beta _ _)]
  exact .tensorR (G := [P]) (D := [Q]) .id .id
example : Derives .free [P] (.conj P P) := .withR .id .id
example : Derives .free [P] (.plus P Q) := .plusR1 .id
example : Derives .free [P,Q] .top := .topR
example : Derives .free [.zero] P := .zeroL
example : Derives .free [.bang P] (.tensor P P) :=
  .contract (.derelict (.exchange (List.Perm.swap _ _ _) (.derelict
    (.tensorR (G := [P]) (D := [P]) .id .id))))
example : Not (Derives .full [P] (.tensor P P)) := noDuplication (numeral 0)
example : Not (Derives .full [P] .one) := noDiscard (numeral 0)
example : Not (Derives .full [P] (.bang P)) := noPromotion (numeral 0)
example : Not (Derives .full [] P) := consistency (numeral 0)
example : Not (Derives (S := signature) (p := nat) (G := []) .full [] .zero) := zeroConsistency

private theorem fullCut : Derives .full [P,Q] (.tensor P Q) :=
  .cut (G := [P]) (D := [Q]) rfl .id
    (.tensorR (G := [P]) (D := [Q]) .id .id)
example : Derives .free [P,Q] (.tensor P Q) := cutElimination fullCut
example : Derives .free [.one,P] P :=
  applyTheorem (V := [.one]) (D := [P]) (.oneL (.lolliR .id)) .id
example : Derives .free [P,Q] (.tensor P Q) :=
  cutAdmissible (V := [P]) (D := [Q]) .id
    (.tensorR (G := [P]) (D := [Q]) .id .id)

-- Eta conversion is usable inside an atomic higher-order application.
-- The function argument is a free variable in the same shared term context.
private def vars := [TypeExpr.arrow (.arrow nat nat) nat, TypeExpr.arrow nat nat]
private def function : Term signature vars (.arrow nat nat) := .var (.there .here)
private def predicate : Term signature vars (.arrow (.arrow nat nat) nat) := .var .here
private def etaArgument : Term signature vars (.arrow nat nat) :=
  .lam (.app (weaken nat function) (.var .here))
private def leftAtom : Formula signature nat vars := atom (.app predicate etaArgument)
private def rightAtom : Formula signature nat vars := atom (.app predicate function)
private theorem etaAtomic : leftAtom = rightAtom :=
  (atom_eq_iff _ _).mpr (.app (.refl predicate) (.eta function))
example : Derives .free [.bang leftAtom] (.bang rightAtom) := by rw [etaAtomic]; exact .id
example : Derives .free [.tensor leftAtom rightAtom] (.tensor rightAtom rightAtom) := by
  rw [etaAtomic]; exact .id
example : checkBeta (.app predicate etaArgument) (.app predicate function) = false := by
  rw [checkBeta, normalizeOfNormal ((reduceNone_iff _).mp rfl),
    normalizeOfNormal ((reduceNone_iff _).mp rfl)]
  decide

example : checkBetaEta (.app predicate etaArgument) (.app predicate function) = true :=
  (checkBetaEta_iff _ _).mpr (.app (.refl predicate) (.eta function))

#eval do
  unless checkBetaEta (.app predicate etaArgument) (.app predicate function) do
    throw (IO.userError "beta/eta checker missed eta in a higher-order argument")
  IO.println "Higher-order argument eta regression passed."

-- Instantiation changes both assumptions and conclusion and preserves mode.
private def variableAtom : Formula signature nat [nat] := atom (.var .here)
private theorem openProof : Derives .free [variableAtom, atom (numeral 1)]
    (.tensor variableAtom (atom (numeral 1))) :=
  .tensorR (G := [variableAtom]) (D := [atom (numeral 1)]) .id .id
example : Derives .free [atom (numeral 7),Q] (.tensor (atom (numeral 7)) Q) :=
  substituteDerivation openProof (Substitution.single (numeral 7))
example (A : Formula signature nat [nat]) :
    substituteFormula (Substitution.single betaTerm) A =
      substituteFormula (Substitution.single (numeral 0)) A := by
  apply substituteFormulaCongruence
  intro B v
  cases v with
  | here => exact .beta _ _
  | there v => cases v
example {S G p} (A : Formula S p G) : substituteFormula Term.var A = A := substituteFormulaIdentity A
example {S G p} {V : Context S p G} {A} (h : Labelled.AlgebraValid V A) : Derives .free V A :=
  algebraValid_iff_cutFree.mp h

-- Concrete resource semantics distinguishes an observed numeral from one.
example : (tokenInterpretation.interp P emptyEnv).val (1 : Nat) := rfl
example : Not (tokenInterpretation.Valid [P] .one) := tokenNoDiscard (numeral 0) emptyEnv
example : Not (tokenInterpretation.Valid [P] (.tensor P P)) := tokenNoDuplication (numeral 0) emptyEnv
example : tokenInterpretation.Valid [P,Q] (.tensor P Q) := resourceSoundness fullCut tokenInterpretation
example {S p G D} (M : ResourceInterpretation S p) (sigma : Substitution S G D)
    (A : Formula S p G) (env : Environment M.terms D) :
    M.interp (substituteFormula sigma A) env = M.interp A (fun v => eval M.terms (sigma v) env) :=
  interpSubstitution M sigma A env

end Logic.HigherOrder.Linear.Tests

namespace Logic.HigherOrder.Quantified.Tests
open Logic.HigherOrder.Examples

private def P : Formula signature nat [] := atom (numeral 0)
private def Q : Formula signature nat [] := atom (numeral 1)
private def variableAtom : Formula signature nat [nat] := atom (.var .here)
private def identityBody : Formula signature nat [nat] := .lolli variableAtom variableAtom
private def quantifiedIdentity : Formula signature nat [] := .all nat identityBody
private theorem identityProof : CutFree [] quantifiedIdentity := .allR (.lolliR .id)

example : CutFree [] quantifiedIdentity := universalIdentity nat (.var .here)
example : CutFree [.all nat variableAtom] (.ex nat variableAtom) :=
  universalToExistential nat variableAtom (numeral 3)
example : CutFree [.bang (.all nat variableAtom)]
    (.tensor (atom (numeral 3)) (atom (numeral 3))) :=
  duplicateUniversalInstance nat variableAtom (numeral 3)
example : CutFree (G := []) [] (.all (.arrow nat nat)
    (.lolli (atom (.app (.var .here) (numeral 0)))
      (atom (.app (.var .here) (numeral 0))))) :=
  universalIdentity (.arrow nat nat) (.app (.var .here) (numeral 0))

-- Quantification over the observation type is ordinary typed term binding.
-- The observation is an atom; it does not identify p with Lean's Prop.
example {S : Signature} {p : Ty S.arity} :
    CutFree (S := S) (p := p) (G := []) []
      (.all p (.lolli (atom (.var .here)) (atom (.var .here)))) :=
  universalIdentity p (.var .here)

-- The two principal quantifier cuts, using genuinely bound bodies.
example : CutFree [] (instantiate nat (numeral 4) identityBody) := by
  have consumer : CutFree [quantifiedIdentity] (instantiate nat (numeral 4) identityBody) :=
    .allL (t := numeral 4) .id
  exact cutAdmissible (D := []) identityProof consumer
example : CutFree [] .one (S := signature) (p := nat) (G := []) := by
  have producer : CutFree [] (.ex nat (.one : Formula signature nat [nat])) :=
    .exR (t := numeral 4) .oneR
  have consumer : CutFree [.ex nat (.one : Formula signature nat [nat])] .one :=
    .exL (.oneL .oneR)
  exact cutAdmissible (D := []) producer consumer

-- Exponential cuts commute through both eigenvariable rules. These regress
-- restoration of omissions under weakening, with no fresh constant assumed.
example {S : Signature} {p s : Ty S.arity} {G : List (Ty S.arity)}
    {A : Formula S p G} (d : CutFree [] A) :
    CutFree [] (.all s (weakenFormula s A)) := by
  have promoted : CutFree [] (.bang A) := .promote (fun _ h => nomatch h) d
  have consumer : CutFree [.bang A] (.all s (weakenFormula s A)) :=
    .allR (.derelict .id)
  exact cutAdmissible (D := []) promoted consumer
example {S : Signature} {p s : Ty S.arity} {G : List (Ty S.arity)}
    {A : Formula S p G} (d : CutFree [] A) : CutFree [.ex s .one] A := by
  have promoted : CutFree [] (.bang A) := .promote (fun _ h => nomatch h) d
  have consumer : CutFree [.bang A, .ex s .one] A :=
    .exchange (.swap _ _ _) (.exL (.oneL (.derelict .id)))
  exact cutAdmissible promoted consumer

-- Nested additives, bang, and quantifiers participate in ordinary cuts.
private theorem fullProof : Provable [.one] (.conj quantifiedIdentity quantifiedIdentity) :=
  .cut (Gamma := [.one]) (Delta := []) rfl
    (.oneL (identityProof.ofCutFree .full)) (.withR .id .id)
example : CutFree [.one] (.conj quantifiedIdentity quantifiedIdentity) := cutElimination fullProof
example : Valid [.one] (.conj quantifiedIdentity quantifiedIdentity) := resourceSoundness fullProof
example : CutFree [.one,P] P :=
  applyTheorem (V := [.one]) (D := [P]) (.oneL (.lolliR .id)) .id
example : CutFree [.one,P] P :=
  applyTheoremAt (V := [.one]) (D := [P])
    (.oneL (.lolliR (.id (A := variableAtom)))) (Substitution.single (numeral 0)) .id

-- Convertible substitutions stay equal under nested formula binders.
example (A : Formula signature nat [nat]) :
    substituteFormula (Substitution.single (.app (identity nat) (numeral 0))) A =
      substituteFormula (Substitution.single (numeral 0)) A := by
  apply substituteFormulaCongruence
  intro B v
  cases v with
  | here => exact .beta _ _
  | there v => cases v
example : atom (.app (identity nat) (numeral (G := []) 0)) = P :=
  (atom_eq_iff _ _).mpr (.beta _ _)
example (f : Term signature [] (.arrow nat nat)) :
    atom (.app (.lam (.app (weaken nat f) (.var .here))) (numeral 0)) =
      atom (.app f (numeral 0)) :=
  (atom_eq_iff _ _).mpr (.app (.eta f) (.refl _))

example : Not (Provable [P] (.tensor P P)) := noDuplication (numeral 0)
example : Not (Provable [P] .one) := noDiscard (numeral 0)
example : Not (Provable [P] (.bang P)) := noPromotion (numeral 0)
example : Not (Provable [] P) := consistency (numeral 0)
example : Not (Provable (S := signature) (p := nat) (G := []) [] .zero) := zeroConsistency
example : Not (Provable [.all nat variableAtom]
    (.tensor (.all nat variableAtom) (.all nat variableAtom))) := universalNoDuplication
example : Not (Provable [.ex nat variableAtom] .one) := existentialNoDiscard
example : Not (Provable [.ex nat variableAtom] P) := noArbitraryExistentialWitness
example : Not (Provable [P] (.all nat variableAtom)) := noDependentGeneralization
example : Not (Valid [.all nat variableAtom] .one) :=
  tokenNoDiscard _ (tokenEnvironment []) tokenUniversal

-- Existing higher-order propositional theorems retain their rule mode.
example (A : Linear.Formula signature nat []) :
    CutFree [embed A] (.conj (embed A) (embed A)) :=
  embedDerivation (Labelled.Derives.withR .id .id)
example (M : ResourceInterpretation signature nat) (A : Linear.Formula signature nat [])
    (env : Environment M.terms []) : interp M (embed A) env = (M.interp A env).val :=
  interpEmbed M A env

example (V : Linear.Context signature nat []) (A : Linear.Formula signature nat [])
    (d : Provable (V.map embed) (embed A)) : Linear.Derives .free V A := conservative d
example (V : Linear.Context signature nat []) (A : Linear.Formula signature nat []) :
    Provable (V.map embed) (embed A) <-> Linear.Derives .full V A := provableEmbedIff

example : Not (Provable (S := sparseSignature) (p := .base 0) (G := [])
    [.all (.base 1) .one] (.ex (.base 1) .one)) := noWitnessFreeExistence

end Logic.HigherOrder.Quantified.Tests

namespace Logic.HigherOrder.Quantified.Indexed.Tests
open Logic.HigherOrder.Examples

private def P : Formula signature nat [] := atom (numeral 0)
private def bound : Formula signature nat [nat] := atom (.var .here)
private def identityGoal : Formula signature nat [] := .all nat (.lolli bound bound)

example : Valid [] identityGoal := soundness (universalIdentity nat (.var .here))
example : Provable [] identityGoal := completeness (soundness (universalIdentity nat (.var .here)))
example : CutFree [] identityGoal := valid_iff_cutFree.mp (soundness (universalIdentity nat (.var .here)))
example {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}
    (V : Context S p G) (A : Formula S p G) : Valid V A <-> Provable V A := valid_iff_provable
example {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}
    (A : Formula S p G) : Canonical.doctrine.interp A = Canonical.denote A := Canonical.truth A
example : Not (Canonical.doctrine.Valid [P] (.tensor P P)) := countermodel (noDuplication (numeral 0))
example : Not (Canonical.doctrine.Valid [.ex nat bound] P) := countermodel noArbitraryExistentialWitness
example : Not ((Canonical.doctrine (S := sparseSignature) (p := .base 0)).Valid
    [.all (.base 1) (.one : Formula sparseSignature (.base 0) [.base 1])]
    (.ex (.base 1) .one)) := countermodel noWitnessFreeExistence

-- Reindexing must respect conversion on every algebra element, not just atoms.
example (M : Doctrine signature nat) (x : (M.fiber [nat]).Carrier) :
    (M.reindex (Substitution.single (.app (identity nat) (numeral 0)))).map x =
      (M.reindex (Substitution.single (numeral 0))).map x := by
  apply M.conversion
  intro A v
  cases v with
  | here => exact .beta _ _
  | there v => cases v
example (M : Doctrine signature nat)
    (f : Term signature [] (.arrow nat nat)) (x : (M.fiber [.arrow nat nat]).Carrier) :
    (M.reindex (Substitution.single (.lam (.app (weaken nat f) (.var .here))))).map x =
      (M.reindex (Substitution.single f)).map x := by
  apply M.conversion
  intro A v
  cases v with
  | here => exact .eta f
  | there v => cases v

example (M : ResourceInterpretation signature nat) (A : Formula signature nat [])
    (env : Environment M.terms []) :
    (((Resource.doctrine M).interp A) env).val = Quantified.interp M A env := Resource.interpAgrees M A env
example (M : ResourceInterpretation signature nat) (V : Context signature nat [])
    (A : Formula signature nat []) :
    (Resource.doctrine M).Valid V A <-> forall env r,
      interpContext M V env r -> Quantified.interp M A env r := Resource.validAgrees M V A
example : Not (Provable [distributionInput] distributionOutput) := noDistribution
example : Quantified.Valid [distributionInput] distributionOutput := resourceDistribution _ _ _
example : Not (Valid [distributionInput] distributionOutput) := resourceDoctrineSeparation.2
example : forall M : ResourceInterpretation signature nat,
    (Resource.doctrine M).Valid [distributionInput] distributionOutput := resourceDoctrineSeparation.1
example : Not (forall {G} (V : Context signature nat G) (A : Formula signature nat G),
    Quantified.Valid V A -> Provable V A) := resourceIncomplete

end Logic.HigherOrder.Quantified.Indexed.Tests

namespace Logic.HigherOrder.Quantified.ObservationSubstitution.Tests
open Logic.HigherOrder.Examples

private def P : Formula signature nat [] := atom (numeral 0)
private def Q : Formula signature nat [] := atom (numeral 1)
private def parameterAtom : Formula signature nat [nat] := atom (.var .here)
private def pairTemplate : Formula signature nat [nat] := .tensor parameterAtom parameterAtom
private def pairs := template pairTemplate
private def universalTemplate : Formula signature nat [nat] :=
  .all nat (.lolli (atom (.var .here)) (atom (.var (.there .here))))
private def universals := template universalTemplate

example : pairs.onFormula P = .tensor P P := rfl
example : pairs.onFormula (.all nat (.lolli parameterAtom parameterAtom)) =
    .all nat (.lolli (.tensor parameterAtom parameterAtom) (.tensor parameterAtom parameterAtom)) := rfl
example : CutFree [.tensor P P, .tensor Q Q] (.tensor (.tensor P P) (.tensor Q Q)) :=
  pairs.derivation (.tensorR (Gamma := [P]) (Delta := [Q]) .id .id)
example : Not (Provable [P] (pairs.onFormula P)) := noDuplication (numeral 0)
example : CutFree [] (pairs.onFormula (.all nat (.lolli parameterAtom parameterAtom))) :=
  pairs.derivation (universalIdentity nat (.var .here))

-- Template-local binding does not capture its observation parameter.
example : universals.onFormula P =
    .all nat (.lolli (atom (.var .here)) (atom (numeral 0))) := rfl
example : universals.onFormula (atom (.var (G := [nat]) .here)) =
    .all nat (.lolli (atom (.var .here)) (atom (.var (.there .here)))) := rfl
example (A : Formula signature nat [nat]) :
    pairs.onFormula (instantiate nat (numeral 0) (weakenFormula nat A)) =
      instantiate nat (numeral 0) (pairs.onFormula (weakenFormula nat A)) :=
  pairs.instantiation nat (numeral 0) (weakenFormula nat A)
example (A : Formula signature nat []) : identity.onFormula A = A := identityFormula A
example (A : Formula signature nat []) :
    (pairs.compose universals).onFormula A = universals.onFormula (pairs.onFormula A) :=
  compositionFormula pairs universals A

-- Formula replacement can increase cut rank but adds no primitive cut rule.
private theorem saved : Provable [.one] (.lolli parameterAtom parameterAtom) := .oneL (.lolliR .id)
example : CutFree [.one, .tensor P P] (.tensor P P) :=
  pairs.applyTheoremAt saved (Substitution.single (numeral 0)) .id
example : CutFree [.tensor P P] (.conj (.tensor P P) (.tensor P P)) :=
  pairs.cutFreeReplacement (.cut (Gamma := [P]) (Delta := []) rfl .id (.withR .id .id))
example : CutFree [.bang (pairs.onFormula P)] (pairs.onFormula P) :=
  pairs.derivation (.derelict (.id (A := P)))

-- Interpretation is simultaneous replacement, not repeated rewriting of images.
example (M : ResourceInterpretation signature nat) (A : Formula signature nat [])
    (env : Environment M.terms []) :
    Quantified.interp M (pairs.onFormula A) env =
      Quantified.interp (resourceTemplate M pairTemplate) A env := interpTemplate M pairTemplate A env
example (A B C : Formula signature nat []) :
    Quantified.Valid (pairs.onContext [.conj A (.plus B C)])
      (pairs.onFormula (.plus (.conj A B) (.conj A C))) :=
  validTemplate pairTemplate (Indexed.resourceDistribution A B C)
example (M : Indexed.Doctrine signature nat) (A : Formula signature nat []) :
    M.interp (pairs.onFormula A) = (M.replaceObservations pairs).interp A := M.interpReplacement pairs A
example (A : Formula signature nat []) :
    Indexed.Valid [pairs.onFormula A] (pairs.onFormula (.conj A A)) :=
  Indexed.validReplacement pairs (Indexed.soundness (.withR (.id (A := A)) .id : CutFree [A] (.conj A A)))

example (theta : ObservationSubstitution signature nat) (A : Formula signature nat []) :
    (template (theta.onFormula parameterAtom)).onFormula A = theta.onFormula A :=
  theta.templateRepresentation A
example (theta : ObservationSubstitution signature nat) (A B C : Formula signature nat []) :
    Quantified.Valid (theta.onContext [.conj A (.plus B C)])
      (theta.onFormula (.plus (.conj A B) (.conj A C))) :=
  validReplacement theta (Indexed.resourceDistribution A B C)

end Logic.HigherOrder.Quantified.ObservationSubstitution.Tests

namespace Logic.Nominal.Prefix.Certificate.Reference.Tests
open FirstOrder

private def old : History 0 [0] := .ordinary 0 .empty
private def shared : History 0 [0,0] := .fresh old
private def ordinary : History 0 [0,0] := .ordinary 0 old
private def name : Term [0,0] 0 := freshTerm 0
private def earlier : Term [0,0] 0 := weaken 0 (freshTerm 0)
private def unitProof (G : List Ty) : FirstOrder.Certificate.Tree := .node (H := G) .oneR []
private def ident {G} (A : FirstOrder.Formula G) : FirstOrder.Certificate.Tree := .node (.identity A) []

-- All four judgment kinds can occur in the same table. Indices count back
-- from the most recent entry. Freshness evidence is checked before payment.
private def genericFresh : List Entry := [
  .mk (.newest old (freshTerm 0)) [],
  .mk (.fo (G := [0,0]) .oneR) [],
  .mk (.freshR shared [] name earlier) [1,0],
  .mk (.nablaR old [] (.fresh name earlier)) [0]]
example : checkReferences genericFresh (.goal old ([],.nabla (.fresh name earlier))) = true := by cbv
#guard !(genericFresh.any (fun e => e.rule.isCut))
example : Prefix.Valid old [] (.nabla (.fresh name earlier)) := goalValid (es := genericFresh) (by cbv)

-- Same term indices and sort list do not make ordinary and fresh histories equal.
private def wrongHistory : List Entry := [
  .mk (.newest old (freshTerm 0)) [],
  .mk (.fo (G := [0,0]) .oneR) [],
  .mk (.freshR ordinary [] name earlier) [1,0]]
#guard !checkReferences wrongHistory (.goal ordinary ([],.fresh name earlier))
#guard !checkReferences genericFresh (.goal (.ordinary 0 (.empty : History 1 [])) ([],.fo .one))
#guard !checkReferences [] (.goal old ([],.fo .one))

-- Missing, forward and wrong-kind references all reject.
#guard !checkReferences [.mk (.goalFo old [] .one) [0]] (.goal old ([],.fo .one))
#guard !checkReferences [.mk (.fo (G := [0]) .oneR) [], .mk (.goalFo old [] .one) [4]]
  (.goal old ([],.fo .one))
#guard !checkReferences [.mk (.fo (G := []) .oneR) [], .mk (.goalFo old [] .one) [0]]
  (.goal old ([],.fo .one))
#guard !checkReferences [.mk (.fo (G := [0]) .oneR) [], .mk (.goalFo old [] .one) [0],
  .mk (.goalFo old [] .one) [0]] (.goal old ([],.fo .one))

private def token : FirstOrder.Formula [] := NameModel.token
private def repeatedProof : List Entry := [
  .mk (.fo (.identity token)) [],
  .mk (.fo (.tensorR [token] [token] token token)) [0,0]]
example : checkReferences repeatedProof (.fo (.mk [] [token,token] (.tensor token token))) = true := by cbv
#guard !checkReferences repeatedProof (.fo (.mk [] [token] (.tensor token token)))
#guard !checkReferences [.mk (.fo (.identity token)) [],
  .mk (.fo (.tensorR [token] [] token token)) [0,0]] (.fo (.mk [] [token] (.tensor token token)))
-- Additive conjunction legitimately shares the same assumptions in both branches.
example : checkReferences [.mk (.fo (.identity token)) [],
    .mk (.fo (.withR [token] token token)) [0,0]] (.fo (.mk [] [token] (.conj token token))) = true := by cbv

private def evidence : FreshTree shared := .newest old (freshTerm 0)
private def restricted : FreshTree shared :=
  .restrict (.here shared) name earlier (.transport (.dropFresh shared) evidence)
private def freshGoal : Certificate.Tree old :=
  .nablaR [] (.fresh name earlier) (.freshR [] name earlier restricted (unitProof [0,0]))
example : checkReferences (exportFresh restricted).entries (.fresh shared (.mk 0 name earlier)) = true := by cbv
example : checkReferences (exportGoal freshGoal).entries (.goal old ([],.nabla (.fresh name earlier))) = true := by cbv
example : (exportGoal freshGoal).entries.any (fun e => e.rule.isCut) = false := by cbv

private def later : Certificate.Tree (.ordinary 0 shared) := .reflR [] (freshTerm 0) (unitProof [0,0,0])
private def instantiated : Plan shared := .instantiate (.assignVar name (.id shared)) (.proof later)
private def consumer : UseTree shared := .equalL name name [] (.fo .one)
  (.fo [.one] .one (ident (G := [0,0]) .one))
private def chained : Plan shared := .apply instantiated consumer
example : checkReferences (exportPlan chained).entries (.goal shared ([],.fo .one)) = true := by cbv
example : Derivation .free shared [] (.fo .one) := referencesCutFree (j := .goal shared ([],.fo .one)) (es := (exportPlan chained).entries) (by cbv)
#guard (exportPlan chained).entries.any (fun e => e.rule.isCut)
#guard !checkReferences (exportPlan chained).entries (.goal shared ([NameModel.token],.fo .one))
private def wrongConsumer : UseTree shared := .equalL name earlier [] (.fo .one)
  (.fo [.one] .one (ident (G := [0,0]) .one))
#guard !checkReferences (exportPlan (.apply instantiated wrongConsumer)).entries (.goal shared ([],.fo .one))

-- Both rewrite directions and generic focused rules are exported explicitly.
private def template : FirstOrder.Formula [0,0,0] :=
  .atom (.mk 1 (fun _ => 0)) (fun _ => freshTerm 0)
private def before : FirstOrder.Formula [0,0] := instantiate 0 name template
private def after : FirstOrder.Formula [0,0] := instantiate 0 earlier template
private def rewrite : UseTree ordinary := .rewriteForward name earlier template [before] [] (.fo after)
  (.fo [after] after (ident after))
example : checkReferences (exportUse rewrite).entries (.use ordinary (.equal name earlier,[before],.fo after)) = true := by cbv
private def backwards : UseTree ordinary := .rewriteBackward name earlier template [after] [] (.fo before)
  (.fo [before] before (ident before))
#guard checkReferences (exportUse backwards).entries (.use ordinary (.equal name earlier,[after],.fo before))
private def openUnit : UseTree (.empty : History 0 []) :=
  .nablaL (.fo .one) [] (.fo .one) (.foL .one [] (.fo .one) (.fo [.one] .one (ident (G := [0]) .one)))
#guard checkReferences (exportUse openUnit).entries (.use (.empty : History 0 []) (.nabla (.fo .one),[],.fo .one))
private def genericUnit : UseTree (.empty : History 0 []) := .generic (.fo .one) (.fo .one) [] (.identity (.fo .one))
#guard checkReferences (exportUse genericUnit).entries (.use (.empty : History 0 []) (.nabla (.fo .one),[],.nabla (.fo .one)))

-- Kernel-proved rejection quantifies over every possible reference sequence.
example (es : List Entry) :
    checkReferences es (.goal (.empty : History 0 []) ([],.nabla (.fresh (freshTerm 0) (freshTerm 0)))) = false :=
  rejectUnprovable (.goal (.empty : History 0 []) ([],.nabla (.fresh (freshTerm 0) (freshTerm 0)))) (NameModel.noSelfFresh 0) es
example (es : List Entry) : checkReferences es (.goal shared ([NameModel.token],.equal name name)) = false :=
  rejectUnprovable (.goal shared ([NameModel.token],.equal name name)) (NameModel.noDiscardAtEquality shared name) es
example {k G} (g : History k G) (es : List Entry) : checkReferences es (.goal g ([],.fo .zero)) = false :=
  rejectUnprovable (.goal g ([],.fo .zero)) (NameModel.consistency g) es
example {j : Judgment} (h : j.Provable) : Exists fun es => checkReferences es j = true := referencesComplete h
example {j : Judgment} (h : j.Provable) :
    Exists fun es => checkReferences es j = true /\ es.any (fun e => e.rule.isCut) = false := existsCutFreeReferences h
example {j : Judgment} : (Exists fun es => checkReferences es j = true) <-> j.Provable := existsReferences_iff

private def sourceReferences := (exportGoal later).entries
private def instantiatedReferences :=
  instantiation (.assignVar name (.id shared)) ([],.equal (freshTerm 0) (freshTerm 0)) sourceReferences
private def applicationReferences :=
  application shared [] [] (.equal name name) (.fo .one) instantiatedReferences (exportUse consumer).entries
example : checkReferences instantiatedReferences (.goal shared ([],.equal name name)) = true := by cbv
example : checkReferences applicationReferences (.goal shared ([],.fo .one)) = true := by cbv
example : checkReferences applicationReferences (.goal shared ([],.fo .one)) = true :=
  applicationAccepted shared [] [] (.equal name name) (.fo .one) (by cbv) (by cbv)
#guard !checkReferences (application shared [] [] (.equal name name) (.fo .one)
  instantiatedReferences (exportUse wrongConsumer).entries) (.goal shared ([],.fo .one))
private def identityUse := (exportUse (UseTree.identity (g := shared) (.fo NameModel.token))).entries
example : checkReferences (composition shared (.fo NameModel.token) (.fo NameModel.token)
    (.fo NameModel.token) [] [] identityUse identityUse)
    (.use shared (.fo NameModel.token,[],.fo NameModel.token)) = true := by cbv
private def tokenSource := (exportGoal (Certificate.Tree.fo (g := shared)
  [NameModel.token] NameModel.token (ident (G := [0,0]) NameModel.token))).entries
example : checkReferences (application shared [NameModel.token] [] (.fo NameModel.token)
    (.fo NameModel.token) tokenSource identityUse) (.goal shared ([NameModel.token],.fo NameModel.token)) = true := by cbv
#guard !checkReferences (application shared [NameModel.token] [] (.fo NameModel.token)
  (.fo NameModel.token) tokenSource identityUse) (.goal shared ([],.fo NameModel.token))

private def cutGoal : Certificate.Tree old :=
  .cut [] [] .one (.fo .one) (unitProof [0]) (.fo [.one] .one (ident (G := [0]) .one))
#guard checkReferences (exportGoal cutGoal).entries (.goal old ([],.fo .one))
#guard (exportGoal cutGoal).entries.any (fun e => e.rule.isCut)

#eval do
  unless checkReferences applicationReferences (.goal shared ([],.fo .one)) do
    throw (IO.userError "Nominal reference application rejected valid evidence")
  unless checkReferences repeatedProof (.fo (.mk [] [token,token] (.tensor token token))) do
    throw (IO.userError "Nominal reference sharing rejected two resource occurrences")
  if checkReferences wrongHistory (.goal ordinary ([],.fresh name earlier)) then
    throw (IO.userError "Nominal reference checker confused ordered histories")
  if checkReferences repeatedProof (.fo (.mk [] [token] (.tensor token token))) then
    throw (IO.userError "Nominal reference sharing duplicated a linear resource")
  IO.println "Nominal reference runtime regressions passed."

end Logic.Nominal.Prefix.Certificate.Reference.Tests

namespace Logic.Certificate.CutElimination.Tests
open Formula

private def p : Formula := .atom 0
private def q : Formula := .atom 1
private theorem reusableP : Reusable [!p] := Reusable.cons Reusable.nil

private structure Sample where
  label : String
  tree : Tree
  claim : Sequent

private def cutSample {G D A C} (label : String) (producer : Full G A)
    (consumer : Full (A :: D) C) : Sample :=
  .mk label (Proof.cut rfl producer consumer).toTree (G ++ D,C)

private def pairProducer : Full [p] (p & p) := .withR .id .id
private def promoted : Full [!p] (!p) := .promote reusableP (.derelict .id)
private def useTwice : Full [!p] (p ** p) :=
  .contract (.tensorR (.derelict .id) (.derelict .id))
private def tensorConsumer : Full [p ** q] (q ** p) :=
  .tensorL (.exchange (.swap _ _ _) (.tensorR .id .id))
private def plusConsumer : Full [p + p] p := .plusL .id .id
private def underBinder : Full [p & p] (q -o (p ** q)) :=
  .lolliR (.exchange (.swap _ _ _) (.tensorR (.withL1 .id) .id))
private def underPlus : Full [p & p, q + q] (q ** p) :=
  .exchange (.swap _ _ _) (.plusL (.tensorR .id (.withL1 .id)) (.tensorR .id (.withL2 .id)))

-- Principal reductions, commuting reductions, and exponential multicut.
private def samples : List Sample := [
  cutSample "unit" (.oneR) (.oneL (.id (A := p))),
  cutSample "tensor" (.tensorR (.id (A := p)) (.id (A := q))) tensorConsumer,
  cutSample "implication" (.lolliR (.id (A := p))) (.lolliL .id .id),
  cutSample "with-left" pairProducer (.withL1 .id),
  cutSample "with-right" pairProducer (.withL2 .id),
  cutSample "plus-left" (.plusR1 (.id (A := p))) plusConsumer,
  cutSample "plus-right" (.plusR2 (.id (A := p))) plusConsumer,
  cutSample "top" (.topR (G := [p])) .id,
  cutSample "zero" (.zeroL (G := []) (C := zero)) (.zeroL (G := []) (C := q)),
  cutSample "promotion-contraction" promoted useTwice,
  cutSample "promotion-weakening" promoted (.weaken .oneR),
  cutSample "promotion-dereliction" promoted (.derelict .id),
  cutSample "promotion-promotion" promoted (.promote reusableP (.withR (.derelict .id) (.derelict .id))),
  cutSample "retain-other-bang" promoted (.tensorR (.derelict .id) (.derelict (.id (A := p)))),
  cutSample "tensor-left-branch" pairProducer (.tensorR (.withL1 .id) (.id (A := q))),
  cutSample "tensor-right-branch" pairProducer
    (.exchange (.swap _ _ _) (.tensorR (.id (A := q)) (.withL2 .id))),
  cutSample "under-implication-binder" pairProducer underBinder,
  cutSample "under-with" pairProducer (.withR (.withL1 .id) (.withL2 .id)),
  cutSample "under-plus" pairProducer underPlus,
  cutSample "producer-unit-left" (.oneL (.id (A := p))) .id,
  cutSample "producer-tensor-left" tensorConsumer .id,
  cutSample "producer-implication-left" (.lolliL (.id (A := p)) (.id (A := q))) .id,
  cutSample "producer-with-left" (.withL1 (B := q) (.id (A := p))) .id,
  cutSample "producer-with-right" (.withL2 (A := q) (.id (A := p))) .id,
  cutSample "producer-plus-left" plusConsumer .id,
  cutSample "producer-dereliction" (.derelict (.id (A := p))) .id,
  cutSample "producer-weakening" (.weaken (A := p) (.id (A := q))) .id,
  cutSample "producer-contraction" useTwice .id,
  cutSample "nested-cuts" (.cut rfl promoted (.derelict .id)) (.withR .id .id)]

-- Uniform guarantees quantify over arbitrary executable derivations and
-- arbitrary untrusted trees, not just the concrete samples above.
example {G A} (proof : Full G A) : (tryEliminateCuts proof.toTree (G,A)).isSome = true :=
  (tryEliminateCutsSucceeds_iff _ _).mpr proof.toTreeAccepted
example {t claim u} (h : tryEliminateCuts t claim = some u) :
    accepts u claim = true /\ u.hasCut = false := tryEliminateCutsCorrect h
example {t claim u} (h : tryEliminateCuts t claim = some u) : tryEliminateCuts u claim = some u :=
  tryEliminateCutsIdempotent h
example {es claim u} (h : eliminateReferenceCuts es claim = some u) :
    Logic.Valid claim.1 claim.2 := eliminateReferenceCutsValid h
example {G D A C} (left : Free G A) (right : Free (A :: D) C) :
    Logic.CutFree (G ++ D) C := (cutAdmissible left right).derivation
example {G C} (proof : Full G C) : Logic.CutFree G C := (cutElimination proof).derivation
example {t claim} (h : accepts t claim = true) (free : t.hasCut = false) :
    tryEliminateCuts t claim = some t := tryEliminateCutsOfCutFree h free

private def identity : Tree := .node (.identity p) []
private def hiddenCut : Tree := .node (.cut [p] [] p p) [identity,identity]
example : (tryEliminateCuts hiddenCut ([p],p)).isSome = true := by cbv
example : (tryEliminateCuts hiddenCut ([p],p)).map Tree.hasCut = some false := by cbv

-- General impossibility results survive the transformation interface.
example (t : Tree) : tryEliminateCuts t ([p],p ** p) = none := by
  apply (tryEliminateCutsRejects_iff _ _).mpr
  cases h : accepts t ([p],p ** p) with
  | false => rfl
  | true => exact False.elim (Logic.noDuplication 0 (Certificate.sound h))
example (t : Tree) : tryEliminateCuts t ([p],one) = none := by
  apply (tryEliminateCutsRejects_iff _ _).mpr
  cases h : accepts t ([p],one) with
  | false => rfl
  | true => exact False.elim (Logic.noDiscard 0 (Certificate.sound h))

private def sharedReferences : List Entry := [
  .mk (.identity p) [],
  .mk (.tensorR [p] [p] p p) [0,0],
  .mk (.identity (p ** p)) [],
  .mk (.cut [p,p] [] (p ** p) (p ** p)) [1,0]]
private def selfReference : List Entry := [.mk (.oneL [] one) [0]]
private def invalidPromotion : Tree := .node (.promote [p] p) [identity]
private def invalidExchange : Tree := .node (.exchange [p] [p,p] p) [identity]

#eval do
  for sample in samples do
    let sample : Sample := sample
    unless sample.tree.hasCut do
      throw (IO.userError (sample.label ++ ": test contains no cut"))
    let some result := tryEliminateCuts sample.tree sample.claim
      | throw (IO.userError (sample.label ++ ": tree cut elimination failed"))
    unless accepts result sample.claim && !result.hasCut do
      throw (IO.userError (sample.label ++ ": invalid cut-free tree"))
    unless checkReferences result.entries sample.claim do
      throw (IO.userError (sample.label ++ ": cut-free reference export rejected"))
    let some fromReferences := eliminateReferenceCuts sample.tree.entries sample.claim
      | throw (IO.userError (sample.label ++ ": reference cut elimination failed"))
    unless accepts fromReferences sample.claim && !fromReferences.hasCut do
      throw (IO.userError (sample.label ++ ": invalid cut-free reference proof"))
  let some shared := eliminateReferenceCuts sharedReferences ([p,p],p ** p)
    | throw (IO.userError "Shared-reference cut elimination failed")
  unless accepts shared ([p,p],p ** p) && !shared.hasCut do
    throw (IO.userError "Shared-reference cut elimination lost multiplicity")
  if (eliminateReferenceCuts sharedReferences ([p],p ** p)).isSome then
    throw (IO.userError "Shared references duplicated a linear resource")
  if (eliminateReferenceCuts selfReference ([],one)).isSome then
    throw (IO.userError "Forward reference survived cut elimination")
  if (tryEliminateCuts invalidPromotion ([p],!p)).isSome then
    throw (IO.userError "Illegal promotion survived cut elimination")
  if (tryEliminateCuts invalidExchange ([p,p],p)).isSome then
    throw (IO.userError "Invalid exchange survived cut elimination")
  if (tryEliminateCuts hiddenCut ([],p)).isSome then
    throw (IO.userError "Cut elimination ignored the requested claim")
  let some applied := applyAndEliminateCuts promoted.toTree useTwice.toTree [!p] [] (!p) (p ** p)
    | throw (IO.userError "Cut-free theorem application failed")
  unless accepts applied ([!p],p ** p) && !applied.hasCut do
    throw (IO.userError "Cut-free theorem application changed its context")
  if (applyAndEliminateCuts identity identity [] [] p p).isSome then
    throw (IO.userError "Theorem application discarded its producer context")
  IO.println ("Executable cut elimination passed " ++ toString samples.length ++ " tree/reference cases.")

end Logic.Certificate.CutElimination.Tests

namespace Logic.FirstOrder.Certificate.CutElimination.Tests
local infixr:70 " ** " => Formula.tensor
local infixr:66 " & " => Formula.conj
local infixr:60 " -o " => Formula.lolli
local prefix:max "!" => Formula.bang
local instance {H} : Add (Formula H) := .mk Formula.plus
private def p : Formula [] := .atom (.mk 0 (fun i => nomatch i)) (fun i => nomatch i)
private def q : Formula [] := .all 2 .one
private def zero : Formula [] := .zero
private theorem reusableP : Reusable [!p] := by
  intro A h
  cases h with
  | head => exact .intro p rfl
  | tail _ h => cases h

private structure Sample where
  label : String
  tree : Tree
  claim : Sequent

private def cutSample {H} {G D : Context H} {A C : Formula H} (label : String)
    (producer : Full G A) (consumer : Full (A :: D) C) : Sample :=
  .mk label (Proof.cut rfl producer consumer).toTree (.mk H (G ++ D) C)

private def pairProducer : Full [p] (p & p) := .withR .id .id
private def promoted : Full [!p] (!p) := .promote reusableP (.derelict .id)
private def useTwice : Full [!p] (p ** p) :=
  .contract (.tensorR (.derelict .id) (.derelict .id))
private def tensorConsumer : Full [p ** q] (q ** p) :=
  .tensorL (.exchange (.swap _ _ _) (.tensorR .id .id))
private def plusConsumer : Full [p + p] p := .plusL .id .id
private def underBinder : Full [p & p] (q -o (p ** q)) :=
  .lolliR (.exchange (.swap _ _ _) (.tensorR (.withL1 .id) .id))
private def underPlus : Full [p & p, q + q] (q ** p) :=
  .exchange (.swap _ _ _) (.plusL (.tensorR .id (.withL1 .id)) (.tensorR .id (.withL2 .id)))

-- Principal reductions, commuting reductions, and exponential multicut.
private def propositionalSamples : List Sample := [
  cutSample "unit" (.oneR) (.oneL (.id (A := p))),
  cutSample "tensor" (.tensorR (.id (A := p)) (.id (A := q))) tensorConsumer,
  cutSample "implication" (.lolliR (.id (A := p))) (.lolliL .id .id),
  cutSample "with-left" pairProducer (.withL1 .id),
  cutSample "with-right" pairProducer (.withL2 .id),
  cutSample "plus-left" (.plusR1 (.id (A := p))) plusConsumer,
  cutSample "plus-right" (.plusR2 (.id (A := p))) plusConsumer,
  cutSample "top" (.topR (Gamma := [p])) .id,
  cutSample "zero" (.zeroL (Gamma := []) (C := zero)) (.zeroL (Gamma := []) (C := q)),
  cutSample "promotion-contraction" promoted useTwice,
  cutSample "promotion-weakening" promoted (.weaken .oneR),
  cutSample "promotion-dereliction" promoted (.derelict .id),
  cutSample "promotion-promotion" promoted (.promote reusableP (.withR (.derelict .id) (.derelict .id))),
  cutSample "retain-other-bang" promoted (.tensorR (.derelict .id) (.derelict (.id (A := p)))),
  cutSample "tensor-left-branch" pairProducer (.tensorR (.withL1 .id) (.id (A := q))),
  cutSample "tensor-right-branch" pairProducer
    (.exchange (.swap _ _ _) (.tensorR (.id (A := q)) (.withL2 .id))),
  cutSample "under-implication-binder" pairProducer underBinder,
  cutSample "under-with" pairProducer (.withR (.withL1 .id) (.withL2 .id)),
  cutSample "under-plus" pairProducer underPlus,
  cutSample "producer-unit-left" (.oneL (.id (A := p))) .id,
  cutSample "producer-tensor-left" tensorConsumer .id,
  cutSample "producer-implication-left" (.lolliL (.id (A := p)) (.id (A := q))) .id,
  cutSample "producer-with-left" (.withL1 (B := q) (.id (A := p))) .id,
  cutSample "producer-with-right" (.withL2 (A := q) (.id (A := p))) .id,
  cutSample "producer-plus-left" plusConsumer .id,
  cutSample "producer-dereliction" (.derelict (.id (A := p))) .id,
  cutSample "producer-weakening" (.weaken (A := p) (.id (A := q))) .id,
  cutSample "producer-contraction" useTwice .id,
  cutSample "nested-cuts" (.cut rfl promoted (.derelict .id)) (.withR .id .id)]


private def symbol : PredicateSymbol := .mk 1 (fun _ => 0)
private def body : Formula [0] := .atom symbol (fun _ => freshTerm 0)
private def witness (s : Ty) : Term [] s :=
  .apply {arity := 0, domain := Fin.elim0, result := s} (fun i => nomatch i)
private def pc : Formula [] := instantiate 0 (witness 0) body
private def universal : Full [] (.all 0 (.lolli body body)) := .allR (.lolliR .id)
private def existentialIdentity : Full [.ex 0 body] (.ex 0 body) :=
  .exL (.exR (t := freshTerm 0) .id)
private def produceExistential : Full [pc] (.ex 0 body) := .exR (t := witness 0) .id
private def allToEx : Full [.all 0 body] (.ex 0 body) :=
  .exR (t := witness 0) (.allL (t := witness 0) .id)
private def openUnit : Full (G := []) [.ex 1 .one] .one := .exL (.oneL .oneR)
private def nested : Full [] (.all 0 (.all 1 (.lolli (weakenFormula 1 body) (weakenFormula 1 body)))) :=
  .allR (.allR (.lolliR .id))

private def openPair : Full [body] (.conj body body) := .withR .id .id

private def quantifiedSamples : List Sample := [
  cutSample "universal-principal" universal (.allL (t := witness 0) .id),
  cutSample "existential-principal" produceExistential existentialIdentity,
  cutSample "universal-to-existential" allToEx existentialIdentity,
  cutSample "commute-under-universal" pairProducer
    (.allR (s := 1) (Gamma := [p & p]) (A := weakenFormula 1 p) (.withL1 .id)),
  cutSample "commute-under-existential" pairProducer
    (.exchange (.swap _ _ _) (.exL (s := 1) (A := .one) (C := p) (Gamma := [p & p]) (.oneL (.withL1 .id)))),
  cutSample "producer-existential-left" openUnit (.oneL (.id (A := p))),
  cutSample "promoted-multicut-under-universal" promoted
    (.allR (s := 1) (Gamma := [!p])
      (A := .tensor (weakenFormula 1 p) (weakenFormula 1 p))
      (.contract (.tensorR (Gamma := [weakenFormula 1 (!p)]) (Delta := [weakenFormula 1 (!p)])
        (.derelict .id) (.derelict .id)))),
  cutSample "promoted-multicut-under-existential" promoted
    (.exchange (.swap _ _ _) (.exL (s := 1) (A := .one) (C := p) (Gamma := [!p]) (.oneL (.derelict .id)))),
  cutSample "nested-different-sorts" nested (.allL (t := witness 0) (.allL (t := witness 1) .id)),
  cutSample "open-scope-under-universal" openPair
    (.allR (s := 1) (Gamma := [.conj body body]) (A := weakenFormula 1 body) (.withL1 .id)),
  cutSample "open-scope-under-existential" openPair
    (.exchange (.swap _ _ _) (.exL (s := 1) (A := .one) (C := body)
      (Gamma := [.conj body body]) (.oneL (.withL1 .id))))]

-- The guarantees apply to every accepted certificate and every typed proof.
example {H} {G : Context H} {A : Formula H} (proof : Full G A) :
    (tryEliminateCuts proof.toTree (.mk H G A)).isSome = true :=
  (tryEliminateCutsSucceeds_iff _ _).mpr proof.toTreeAccepted
example {t claim u} (h : tryEliminateCuts t claim = some u) :
    accepts u claim = true /\ u.hasCut = false := tryEliminateCutsCorrect h
example {t claim u} (h : tryEliminateCuts t claim = some u) : tryEliminateCuts u claim = some u :=
  tryEliminateCutsIdempotent h
example {es claim u} (h : eliminateReferenceCuts es claim = some u) :
    FirstOrder.Indexed.Valid claim.assumptions claim.conclusion := eliminateReferenceCutsAlgebraValid h
example {H} {G D : Context H} {A C : Formula H} (left : Free G A) (right : Free (A :: D) C) :
    FirstOrder.CutFree (G ++ D) C := (cutAdmissible left right).derivation
example {H} {G : Context H} {C : Formula H} (proof : Full G C) :
    FirstOrder.CutFree G C := (cutElimination proof).derivation

-- Distinct ordinary variables can have identical substitution images. The
-- assumptions still have two occurrences after the substitution.
private def atomAt {H} (t : Term H 0) : Formula H := .atom symbol (fun _ => t)
private def newer : Formula [0,0] := atomAt (freshTerm 0)
private def older : Formula [0,0] := atomAt (weaken 0 (freshTerm 0))
private def collapse : Substitution [0,0] [] :=
  composeSubstitution (instantiateSubstitution 0 (freshTerm 0)) (instantiateSubstitution 0 (witness 0))
private def pairSource : Full [newer,older] (.tensor newer older) := .tensorR .id .id
private def scopeProof : Full (G := [0]) []
    (.all 1 (.lolli (weakenFormula 1 body) (weakenFormula 1 body))) := .allR (.lolliR .id)
private def mixedScope : Formula [0,0] := .tensor (atomAt (freshTerm 0)) (weakenFormula 0 body)
private def captureProof : Full (G := [0]) [] (.all 0 (.lolli mixedScope mixedScope)) :=
  .allR (.lolliR .id)
private def sameWitness : Substitution [0] [] := instantiateSubstitution 0 (witness 0)
private def wrongScope : Tree := .node (H := [1]) .oneR []
private def wrongEigenvariable : Tree := .node (H := []) (.allR [] 0 .one) [wrongScope]
private def invalidPromotion : Tree := .node (.promote [p] p) [.node (.identity p) []]
private def selfReference : List Entry := [.mk [] (.oneL [] .one) [0]]
private def sharedReferences : List Entry := [
  .mk [] (.identity p) [],
  .mk [] (.tensorR [p] [p] p p) [0,0],
  .mk [] (.identity (.tensor p p)) [],
  .mk [] (.cut [p,p] [] (.tensor p p) (.tensor p p)) [1,0]]

-- Kernel reduction also exercises a quantified principal cut.
private def quantifiedCut : Tree :=
  (Proof.cut rfl universal (Proof.allL (t := witness 0) .id)).toTree
example : (tryEliminateCuts quantifiedCut (.mk [] [] (.lolli pc pc))).isSome = true := by cbv

#eval do
  let samples := propositionalSamples ++ quantifiedSamples
  for sample in samples do
    let sample : Sample := sample
    unless sample.tree.hasCut do
      throw (IO.userError (sample.label ++ ": test contains no cut"))
    let some result := tryEliminateCuts sample.tree sample.claim
      | throw (IO.userError (sample.label ++ ": first-order tree cut elimination failed"))
    unless accepts result sample.claim && !result.hasCut do
      throw (IO.userError (sample.label ++ ": cut-free first-order tree rejected"))
    unless checkReferences result.entries sample.claim do
      throw (IO.userError (sample.label ++ ": cut-free reference export rejected"))
    let some fromReferences := eliminateReferenceCuts sample.tree.entries sample.claim
      | throw (IO.userError (sample.label ++ ": first-order reference cut elimination failed"))
    unless accepts fromReferences sample.claim && !fromReferences.hasCut do
      throw (IO.userError (sample.label ++ ": cut-free reference proof rejected"))
  let some collapsed := instantiateAndEliminateCuts collapse [newer,older] (.tensor newer older) pairSource.toTree
    | throw (IO.userError "Substitution with repeated images failed")
  unless accepts collapsed (.mk [] [pc,pc] (.tensor pc pc)) && !collapsed.hasCut do
    throw (IO.userError "Substitution did not retain both assumptions")
  if accepts collapsed (.mk [] [pc] (.tensor pc pc)) then
    throw (IO.userError "Substitution collapsed distinct resource occurrences")
  let some scopedResult := instantiateAndEliminateCuts sameWitness []
    (.all 1 (.lolli (weakenFormula 1 body) (weakenFormula 1 body))) scopeProof.toTree
    | throw (IO.userError "Substitution beneath a differently sorted binder failed")
  unless accepts scopedResult (.mk [] [] (.all 1 (.lolli (weakenFormula 1 pc) (weakenFormula 1 pc)))) do
    throw (IO.userError "Substitution captured an ordinary parameter")
  let some captureResult := instantiateAndEliminateCuts sameWitness []
    (.all 0 (.lolli mixedScope mixedScope)) captureProof.toTree
    | throw (IO.userError "Substitution beneath a same-sort binder failed")
  let expectedBody : Formula [0] := .tensor body (weakenFormula 0 pc)
  unless accepts captureResult (.mk [] [] (.all 0 (.lolli expectedBody expectedBody))) do
    throw (IO.userError "Substitution confused a bound variable with an older parameter")
  let consumer : Full [pc] (.conj pc pc) := .withR .id .id
  let some applied := applyInstantiated sameWitness [body] body [] (.conj pc pc)
    (Proof.id (m := .full) (A := body)).toTree consumer.toTree
    | throw (IO.userError "Instantiated theorem application failed")
  unless accepts applied (.mk [] [pc] (.conj pc pc)) && !applied.hasCut do
    throw (IO.userError "Instantiated theorem application lost its context")
  let some shared := eliminateReferenceCuts sharedReferences (.mk [] [p,p] (.tensor p p))
    | throw (IO.userError "Shared-reference first-order cut failed")
  unless accepts shared (.mk [] [p,p] (.tensor p p)) && !shared.hasCut do
    throw (IO.userError "Reference sharing changed linear multiplicity")
  if (eliminateReferenceCuts sharedReferences (.mk [] [p] (.tensor p p))).isSome then
    throw (IO.userError "Shared first-order references duplicated a resource")
  if (tryEliminateCuts wrongScope (.mk [0] [] .one)).isSome then
    throw (IO.userError "First-order cut eliminator ignored the variable scope")
  if (tryEliminateCuts wrongEigenvariable (.mk [] [] (.all 0 .one))).isSome then
    throw (IO.userError "First-order cut eliminator accepted a wrong eigenvariable sort")
  if (tryEliminateCuts invalidPromotion (.mk [] [p] (!p))).isSome then
    throw (IO.userError "First-order cut eliminator accepted illegal promotion")
  if (eliminateReferenceCuts selfReference (.mk [] [] .one)).isSome then
    throw (IO.userError "First-order cut eliminator accepted a forward reference")
  IO.println ("Executable first-order cut elimination passed " ++ toString samples.length ++ " tree/reference cases.")

end Logic.FirstOrder.Certificate.CutElimination.Tests

namespace Logic.Nominal.Synchronized.Tests
open FirstOrder

private abbrev F (G : List Ty) := Linear.Formula [0,1] G
private theorem name0 : List.Mem 0 [0,1] := .head _
private theorem name1 : List.Mem 1 [0,1] := .tail _ (.head _)
private def body : F [0] := Linear.namedToken 0 (freshTerm 0)
private def genericAtom : F [] := .nabla 0 name0 body
private def genericUnit : F [] := .nabla 0 name0 .one
private def p : F [] := Linear.token

-- Principal block/block reduction retains all three source occurrences.
private theorem synchronizedCut : Provable [genericAtom, genericAtom, genericAtom]
    (.nabla 0 name0 (.tensor (.tensor body body) body)) := by
  apply Derives.cut rfl ((synchronize 0 name0 body body).ofCutFree .full)
  exact .blockR (Gamma := []) (bodies := [.tensor body body, body])
    (.tensorR (Gamma := [.tensor body body]) (Delta := [body]) .id .id)
example : CutFree [genericAtom, genericAtom, genericAtom]
    (.nabla 0 name0 (.tensor (.tensor body body) body)) := cutElimination synchronizedCut

-- A principal generic consumer removes only the multiplicative unit.
example : CutFree [genericAtom, genericUnit] genericAtom := by
  apply cutAdmissible (synchronize 0 name0 body .one)
  exact .generic (.tensorL (.exchange (.swap _ _ _) (.oneL .id)))

-- A block-left principal cut closes a local name with both units paid for.
example : CutFree [genericUnit] (.one : F []) := by
  apply cutAdmissible (G := []) (A := genericUnit) (Derives.nablaR .oneR)
  exact .blockL (Gamma := []) (bodies := [.one,.one]) (.oneL (.oneL .oneR))

-- Commuting a consumer-side cut into the ordinary part of a generic block.
example : CutFree [p,genericUnit] (.nabla 0 name0 (Linear.weakenFormula 0 p)) := by
  apply cutAdmissible (A := .conj p p) (Derives.withR .id .id)
  apply Derives.exchange (.swap _ _ _)
  exact .blockR (Gamma := [.conj p p]) (bodies := [.one]) (.oneL (.withL1 .id))

-- A block-left producer commutes past a cut on an ordinary conclusion.
example : CutFree [genericUnit,p] (.conj p p) := by
  apply cutAdmissible (G := [genericUnit,p]) (D := []) (A := p)
  . exact .blockL (Gamma := [p]) (bodies := [.one]) (.oneL .id)
  . exact .withR .id .id

-- Bang multicut must restore an opened bound bang while removing the side
-- occurrence selected by cut. The two occurrences remain distinct.
private theorem promoted : CutFree [Linear.Formula.bang p] (Linear.Formula.bang p) :=
  .promote (fun A mem => by cases mem with | head => exact .intro p rfl | tail _ no => cases no)
    (.derelict .id)
example : CutFree [Linear.Formula.bang p, .nabla 0 name0 (.bang (Linear.weakenFormula 0 p))]
    (.nabla 0 name0 (.tensor (Linear.weakenFormula 0 p) (Linear.weakenFormula 0 p))) := by
  apply cutAdmissible promoted
  apply Derives.exchange (.swap _ _ _)
  exact .blockR (Gamma := [.bang p]) (bodies := [.bang (Linear.weakenFormula 0 p)])
    (.tensorR (Gamma := [.bang (Linear.weakenFormula 0 p)])
      (Delta := [.bang (Linear.weakenFormula 0 p)]) (.derelict .id) (.derelict .id))

-- Both designated nominal sorts can occur beneath ordinary connectives,
-- including implication, bang and ordinary universal quantification.
example : CutFree ([] : Linear.Context [0,1] [])
    (.bang (.all 2 (.nabla 1 name1 (.nabla 0 name0 (.lolli .one .one))))) :=
  .promote (fun _ no => by cases no) (.allR (.nablaR (.nablaR (.lolliR .id))))

example {G} (s : Ty) (allowed : List.Mem s [0,1]) (bs : Linear.Context [0,1] (s :: G)) :
    CutFree (bs.map (Linear.Formula.nabla s allowed)) (.nabla s allowed (tensorContext bs)) :=
  synchronizeFinite s allowed bs

example : Not (Provable [p] (.tensor p p)) := noDuplication
example : Not (Provable [p] .one) := noDiscard
example : Not (Provable ([] : Linear.Context [0,1] []) .zero) := consistency
example : Not (Provable [.nabla 0 name0 (.tensor body body)] (.tensor genericAtom genericAtom)) :=
  noTensorDistribution 0 name0
example : Not (Provable [Linear.namedToken 0 (Linear.defaultTerm 0 : Term [] 0)] genericAtom) :=
  noArbitraryGeneralization 0 name0

-- The original candidate is strictly weaker; the synchronized calculus
-- proves the missing sequent while retaining cut elimination and soundness.
example : CutFree [genericAtom,genericAtom] (.nabla 0 name0 (.tensor body body)) /\
    Not (Linear.Provable [genericAtom,genericAtom] (.nabla 0 name0 (.tensor body body))) :=
  synchronizationStrict 0 name0

example {G m} (Gamma : FirstOrder.Context G) (C : FirstOrder.Formula G) :
    Derives m (Gamma.map (Linear.embed (N := [0,1]))) (Linear.embed C) <->
      FirstOrder.Derives m Gamma C := conservative Gamma C

example {G m} {Gamma : Linear.Context [0,1] G} {C : F G} (proof : Derives m Gamma C) :
    Linear.Valid Gamma C := soundness proof

example : Not (forall {G : List Ty} (Gamma : Linear.Context [0,1] G) (C : F G),
    Linear.Valid Gamma C -> Provable Gamma C) := cofiniteResourceIncomplete

end Logic.Nominal.Synchronized.Tests

namespace Logic.Nominal.Scoped.Tests
open FirstOrder
private abbrev F (G : List Ty) := Formula [0,1] G
private theorem name0 : List.Mem 0 [0,1] := .head _
private theorem name1 : List.Mem 1 [0,1] := .tail _ (.head _)
private def h : History [0,1] [2] := .ordinary 2 .empty
private def old : Term [2] 2 := freshTerm 2
private def name : Term [0,2] 0 := freshTerm 0
private def older : Term [0,2] 2 := weaken 0 old
private def apart : F [0,2] := .fresh 0 name0 name older
private def genericApart : F [2] := .nabla 0 name0 apart
private def p : F [2] := token

-- Freshness holds for every earlier ordinary value, including values of a
-- different sort. The reverse binder order is refuted by a concrete model.
example : CutFree h [] genericApart := freshForEarlier h name0 old
example : CutFree (.empty : History [0,1] []) []
    (.all 2 (.nabla 0 name0 apart)) := .allR (freshForEarlier h name0 old)
example : Not (Provable (.empty : History [0,1] []) []
    (.nabla 0 name0 (.all 0 (.fresh 0 name0 (weaken 0 (freshTerm 0)) (freshTerm 0))))) :=
  noFreshForLater 0 name0

-- Later ordinary variables can be instantiated by an earlier fresh name.
private def laterAlias : History.Map (.ordinary 0 (.fresh 0 name0 h)) (.fresh 0 name0 h) :=
  History.instantiate _ name
example : laterAlias.terms 0 0 rfl = name := rfl
example : CutFree (.fresh 0 name0 h) []
    (substituteFormula laterAlias.terms (.equal (freshTerm 0) (freshTerm 0))) :=
  substituteDerivation (Derives.equalR (freshTerm 0) Derives.oneR) laterAlias
example : Apart (.fresh 0 name0 h) name0 name older := .newest name0 h old
example : Apart (.ordinary 0 (.fresh 0 name0 h)) name0 (weaken 0 name) (weaken 0 older) := by
  exact Apart.transport (.dropOrdinary 0 _) (.newest name0 h old)
example : Not (Exists fun m : History.Map (.fresh 0 name0 (.ordinary 0 (.empty : History [0,1] [])))
    (.ordinary 0 .empty) => m.terms = Nominal.History.assign (freshTerm 0) (identitySubstitution [0])) :=
  noEarlierCapture 0 name0

-- Two nominal sorts and arbitrary ordinary binders coexist beneath bang.
example : CutFree (.empty : History [0,1] []) []
    (.bang (.all 2 (.nabla 1 name1 (.nabla 0 name0
      (.tensor (.equal (freshTerm 0) (freshTerm 0))
        (.fresh 0 name0 (freshTerm 0) (weaken 0 (freshTerm 1)))))))) :=
  .promote (fun _ no => by cases no) (.allR (.nablaR
    (freshAndReflexive (.fresh 1 name1 h) name0 (freshTerm 1))))

-- Principal cuts on tests retain all paid-for assumptions.
example : CutFree (.fresh 0 name0 h) [.one,token] (token : F [0,2]) := by
  apply cutAdmissible (G := [.one]) (D := [token]) (A := apart)
  . exact .freshR (.newest name0 h old) (.oneL .oneR)
  . exact .freshL .id
example : CutFree h [.one,p] p := by
  apply cutAdmissible (G := [.one]) (D := [p]) (A := .equal old old)
  . exact .equalR old (.oneL .oneR)
  . exact .equalL .id

-- Opening generic tests together uses one name and preserves multiplicity.
private theorem paired : CutFree h [genericApart,genericApart]
    (.nabla 0 name0 (.tensor apart apart)) := synchronize h name0 apart apart
example : CutFree h [genericApart,genericApart] genericApart := by
  apply cutAdmissible paired
  exact .generic (.tensorL (.freshL .id))
example : CutFree h [genericApart] genericApart := by
  apply cutAdmissible (G := []) (D := [genericApart]) (freshForEarlier h name0 old)
  exact .blockR (Gamma := []) (bodies := [apart,apart]) (.freshL .id)

-- A vacuous fresh extension is discharged by block-left with no bodies.
example : CutFree h [p] p :=
  restrictScope 0 name0 (Derives.id (g := .fresh 0 name0 h) (A := weakenFormula 0 p))

-- Applying a proved implication performs cut elimination and retains the
-- theorem's and argument's linear contexts.
example : CutFree h [p] p :=
  applyTheorem (Derives.lolliR (Derives.id (A := p))) Derives.id
example : CutFree (.ordinary 1 h) [weakenFormula 1 p] (weakenFormula 1 p) := by
  exact applyTheoremAt (Derives.lolliR (Derives.id (A := p))) (.dropOrdinary 1 h) .id

example : Not (Provable h [p] (.tensor p p)) := noDuplication h
example : Not (Provable h [p] .one) := noDiscard h
example : Not (Provable h [p] (.equal old old)) := noDiscardAtEquality h old
example : Not (Provable (.fresh 0 name0 h) [] (.fresh 0 name0 name name)) :=
  noSelfFresh _ name0 name
example : Not (Provable (.fresh 0 name0 h) [] .zero) := consistency _

example {G m} (hist : History [0,1] G) (Gamma : Linear.Context [0,1] G) (C : Linear.Formula [0,1] G) :
    Derives m hist (Gamma.map embed) (embed C) <-> Synchronized.Derives m Gamma C :=
  conservative hist Gamma C
example {G m} {hist : History [0,1] G} {Gamma : Context [0,1] G} {C : F G}
    (proof : Derives m hist Gamma C) : Valid hist Gamma C := soundness proof

-- These paired claims prevent the initial tests from being advertised as
-- complete equality/freshness elimination rules.
example : Valid (.fresh 0 name0 h) [.fresh 0 name0 name name] .zero :=
  selfFreshEliminationValid _ name0 name .zero
example : Not (Provable (.fresh 0 name0 h) [.fresh 0 name0 name name] .zero) :=
  noSelfFreshElimination _ name0 name
example : Not (Provable (N := [0,1]) (.ordinary 0 (.ordinary 0 .empty))
    [.equal (freshTerm 0) (weaken 0 (freshTerm 0)), embed (Linear.namedToken 0 (freshTerm 0))]
    (embed (Linear.namedToken 0 (weaken 0 (freshTerm 0))))) := noEqualityTransport 0
example : Not (forall {G : List Ty} (hist : History [0,1] G) (Gamma : Context [0,1] G) (C : F G),
    Valid hist Gamma C -> Provable hist Gamma C) := testSemanticsIncomplete 0 name0

end Logic.Nominal.Scoped.Tests

namespace Logic.Nominal.Constraints.Tests
open FirstOrder
private theorem allowed : List.Mem 0 [0] := .head _
private def hist : Scoped.History [0] [0] := .ordinary 0 .empty
private def x : Term [0] 0 := freshTerm 0

example : CutFree hist [.fresh 0 allowed x x] .zero := selfFreshElimination hist allowed x [] .zero
example : CutFree hist [.equal x x, .fresh 0 allowed x x] .zero :=
  equalityFreshnessElimination hist allowed x x [] .zero
example : CutFree hist [.fresh 0 allowed x x] .zero := by
  apply cutAdmissible (G := []) (D := [.fresh 0 allowed x x]) (A := .equal x x)
  . exact .equalR x .oneR
  . exact .equalFreshL
example : CutFree hist [] (.nabla 0 allowed (.lolli (.equal (freshTerm 0) (weaken 0 x)) .zero)) :=
  freshNamesDistinct hist allowed x
example : CutFree hist [] (.nabla 0 allowed (.lolli (.equal (weaken 0 x) (freshTerm 0)) .zero)) :=
  freshNamesDistinctReverse hist allowed x
example : Not (Provable hist [] .zero) := consistency hist
example : Not (Provable hist [Scoped.token] (.tensor Scoped.token Scoped.token)) := noDuplication hist
example : CutFree hist [.fresh 0 allowed x x] .zero /\
    Not (Scoped.Provable hist [.fresh 0 allowed x x] .zero) := selfFreshStrict hist allowed x
end Logic.Nominal.Constraints.Tests

namespace Logic.Nominal.Equational.Tests
open FirstOrder Constraints.Theory
private theorem name0 : List.Mem 0 [0,1] := .head _
private theorem name1 : List.Mem 1 [0,1] := .tail _ (.head _)
private def hist : Scoped.History [0,1] [0,0,0] := .ordinary 0 (.ordinary 0 (.ordinary 0 .empty))
private def w : World [0,1] [0,0,0] := World.base hist
private def x : Term [0,0,0] 0 := freshTerm 0
private def y : Term [0,0,0] 0 := weaken 0 (freshTerm 0)
private def z : Term [0,0,0] 0 := weaken 0 (weaken 0 (freshTerm 0))
private def px : Scoped.Formula [0,1] [0,0,0] := Scoped.embed (Linear.namedToken 0 x)
private def py : Scoped.Formula [0,1] [0,0,0] := Scoped.embed (Linear.namedToken 0 y)
private def pz : Scoped.Formula [0,1] [0,0,0] := Scoped.embed (Linear.namedToken 0 z)
private def eqxy : Scoped.Formula [0,1] [0,0,0] := .equal x y
private def eqyz : Scoped.Formula [0,1] [0,0,0] := .equal y z

example : CutFree w [eqxy] (.equal y x) := equalitySymmetric w x y
example : CutFree w [eqxy,eqyz] (.equal x z) := equalityTransitive w x y z
example : CutFree w [eqxy,px] py := .testL (.equal x y) (.atomEq (fun _ => .hyp (.head _)))

-- The theorem transports every formula shape, not just atomic predicates.
private def nested : Scoped.Formula [0,1] (0 :: [0,0,0]) :=
  .bang (.all 2 (.nabla 1 name1 (.ex 0
    (.lolli (.tensor (.equal (freshTerm 0) (freshTerm 0)) .one)
      (.conj (.fresh 1 name1 (weaken 0 (freshTerm 1)) (freshTerm 0)) (.plus .one .zero))))))
example : CutFree w [eqxy, Scoped.instantiate 0 x nested] (Scoped.instantiate 0 y nested) :=
  equalityTransport w x y nested

-- Principal equality cut discharges an assumed fact using a nontrivial
-- transitivity derivation. The atomic resource is retained once.
example : CutFree w [eqxy,eqyz,px] pz := by
  apply cutAdmissible (equalityTransitive w x y z)
  exact .testL (.equal x z) (.atomEq (fun _ => .hyp (.head _)))

-- Atomic conversion composes at the cut boundary under one shared theory.
private def assumptions : World [0,1] [0,0,0] := (w.assume (.equal x y)).assume (.equal y z)
example : CutFree assumptions [px] pz := by
  apply cutAdmissible (G := [px]) (D := []) (A := py)
  . exact .atomEq (fun _ => .hyp (.tail _ (.head _)))
  . exact .atomEq (fun _ => .hyp (.head _))

-- Side cuts commute through test-left in either derivation.
example : CutFree w [px,eqxy] py := by
  apply cutAdmissible (G := [px]) (D := [eqxy]) (A := px) Derives.id
  exact .exchange (.swap _ _ _) (.testL (.equal x y) (.atomEq (fun _ => .hyp (.head _))))
example : CutFree w [eqxy,px] (.conj py py) := by
  apply cutAdmissible (G := [eqxy,px]) (D := []) (A := py)
  . exact .testL (.equal x y) (.atomEq (fun _ => .hyp (.head _)))
  . exact .withR .id .id

-- Promoted multicut must preserve the equality assumption while restoring
-- reusable resources beneath test-left.
private theorem promoted : CutFree w [.bang px] (.bang px) :=
  .promote (fun A mem => by cases mem with | head => exact .intro px rfl | tail _ no => cases no)
    (.derelict .id)
example : CutFree w [.bang px,eqxy] py := by
  apply cutAdmissible (D := [eqxy]) promoted
  exact .exchange (.swap _ _ _) (.testL (.equal x y) (.derelict (.atomEq (fun _ => .hyp (.head _)))))

-- Test facts may be reused; an unrelated owned resource may not be copied.
example : CutFree w [eqxy] (.tensor eqxy eqxy) :=
  .testL (.equal x y) (.tensorR (Gamma := []) (Delta := [])
    (.equalR (.hyp (.head _)) .oneR) (.equalR (.hyp (.head _)) .oneR))
example : Not (Provable w [.equal x x, Scoped.token] (.tensor Scoped.token Scoped.token)) :=
  noDuplicationWithEquality hist x
example : Not (Provable w [Scoped.token] (.equal x x)) := noDiscardAtEquality hist x
example : Not (Provable w [Scoped.token] .one) := noDiscard hist
example : Not (Provable w [] .zero) := consistency hist

example : CutFree w [.fresh 0 name0 x x] .zero := selfFreshElimination w name0 x [] .zero
example : CutFree w [eqxy,.fresh 0 name0 x y] .zero := equalityFreshnessElimination w name0 x y [] .zero
example : CutFree w [] (.nabla 0 name0 (.lolli (.equal (freshTerm 0) (weaken 0 x)) .zero)) :=
  freshNamesDistinct w name0 x
example : Not (Provable (World.base (.empty : Scoped.History [0,1] [])) []
    (.nabla 0 name0 (.all 0 (.fresh 0 name0 (weaken 0 (freshTerm 0)) (freshTerm 0))))) :=
  noFreshForLater 0 name0

-- A freshness producer cuts against a consumer that uses the new fact in
-- a contradiction, rather than merely discarding it.
private def named : World [0,1] (0 :: [0,0,0]) := w.fresh 0 name0
private def oldx : Term (0 :: [0,0,0]) 0 := weaken 0 x
private def freshAtom : Term (0 :: [0,0,0]) 0 := freshTerm 0
example : CutFree named [.equal freshAtom oldx] .zero := by
  apply cutAdmissible (G := []) (D := [.equal freshAtom oldx])
    (A := .fresh 0 name0 freshAtom oldx)
  . exact .freshR (.history (.newest name0 hist x)) .oneR
  . exact .exchange (.swap _ _ _) (equalityFreshnessElimination named name0 freshAtom oldx [] .zero)

-- Ordinary aliasing can refer to an earlier nominal declaration even with
-- a nonempty equality theory; history maps still prevent earlier capture.
private def aliasWorld := named.assume (.equal freshAtom freshAtom)
private def alias := World.instantiate aliasWorld freshAtom
example : alias.terms 0 0 rfl = freshAtom := rfl
example : World.Legal Constraints.sideModel (World.base hist)
    (fun _ => (0 : Name)) := .intro trivial (fun _ no => by cases no)

example {G} (h : Scoped.History [0,1] G) (Gamma : Linear.Context [0,1] G) (C : Linear.Formula [0,1] G) :
    Provable (World.base h) (Gamma.map Scoped.embed) (Scoped.embed C) <-> Synchronized.Provable Gamma C :=
  conservative h Gamma C
example {G m} {v : World [0,1] G} {Gamma : Scoped.Context [0,1] G} {C : Scoped.Formula [0,1] G}
    (d : Derives m v Gamma C) : Valid v Gamma C := soundness d

-- The reusable side theory has its own syntactic cut theorem.
example : Entails hist [.equal x y,.equal y z] (.equal x z) :=
  .trans (.hyp (.head _)) (.hyp (.tail _ (.head _)))
example : Inconsistent hist [.equal x y,.fresh name0 x y] :=
  equalityFreshnessConflict (.hyp (.head _)) (.hyp (.tail _ (.head _)))
example : Not (Inconsistent hist []) := emptyConsistent hist
example : Entails hist [] (.equal x y) <-> x = y := equalityEmpty

end Logic.Nominal.Equational.Tests

namespace Logic.Nominal.FunctionSupport.Tests
example (E : List Name) : Not (Supports E evenName) := evenNameNotSupported E
example : Not (forall P : Name -> Prop, Exists fun E : List Name => Supports E P) :=
  fullFunctionSpaceNotFinite
example (n a : Name) (outside : Outside a (atName n).support) :
    Cofinite (atName n).predicate <-> a = n := genericAtFresh (atName n) a outside
example (P Q : SupportedPredicate) (a : Name)
    (outside : Outside a (P.support ++ Q.support)) :
    Cofinite (conjunction P Q).predicate <-> P.predicate a /\ Q.predicate a :=
  genericAtFresh (conjunction P Q) a outside
example : Not (Exists fun P : SupportedPredicate => P.predicate = evenName) := evenNameNotRepresentable
end Logic.Nominal.FunctionSupport.Tests

example : Not (forall {G} (hist : Logic.Nominal.Scoped.History [0,1] G)
    (Gamma : Logic.Nominal.Scoped.Context [0,1] G) (C : Logic.Nominal.Scoped.Formula [0,1] G),
    Logic.Nominal.Equational.Valid (Logic.Nominal.Equational.World.base hist) Gamma C ->
      Logic.Nominal.Equational.Provable (Logic.Nominal.Equational.World.base hist) Gamma C) :=
  Logic.Nominal.Equational.cofiniteResourceIncomplete

namespace Logic.Nominal.Sets.Tests

example (p q : Permutation) : (p.compose q).inverse = q.inverse.compose p.inverse := p.inverseCompose q
example (a b c : Name) : (Permutation.transposition a b).unapply
    ((Permutation.transposition a b).apply c) = c := (Permutation.transposition a b).leftInv c
example (a b : Name) : Fresh Space.names a b <-> Not (a = b) := freshName a b
example (a : Name) : Not (Fresh Space.names a a) := fun h => (freshName a a).mp h rfl
example {X Y Z : Space} (f : Map (X.product Y) Z) (x : X.Carrier) (y : Y.Carrier) :
    ((Map.curry f).toFun x).toFun y = f.toFun (x,y) := Map.curryBeta f x y
example {X Y : Space} (f : Map X Y) (x : X.Carrier) (a : Name)
    (hf : Fresh (X.arrow Y) a f) (hx : Fresh X a x) : Fresh Y a (f.toFun x) := freshApplication hf hx
example : Not (Exists fun P : Predicate Space.names => P.toFun = FunctionSupport.evenName) := evenNameExcluded
example (P : Predicate Space.names) (E : List Name)
    (h : (functionAction Space.names Truth).Supports E P.toFun) (a : Name) (ha : Outside a E) :
    Cofinite P.toFun <-> P.toFun a := genericAtFresh P h ha

-- Currying retains support of captured names; it does not require functions
-- to be equivariant with empty support.
private def captured : Map Space.names Space.names := Map.constant Space.names (7 : Nat)
example : captured.toFun (2 : Nat) = (7 : Nat) := rfl
example : (Map.rename (Permutation.transposition 7 9) captured).toFun (2 : Nat) = (9 : Nat) := rfl
example : Not ((Space.names.arrow Space.names).action.Supports [] captured) := by
  intro h
  have eq := congrArg (fun f : Map Space.names Space.names => f.toFun (2 : Nat))
    (h (Permutation.transposition 7 9) (fun _ mem => nomatch mem))
  change (9 : Nat) = 7 at eq
  contradiction

example (n : Name) : Not (forall r, (BagModel.owns n).predicate.toFun r ->
    BagModel.resources.one.predicate.toFun r) := BagModel.noDiscard n
example (n : Name) : Not (forall r, (BagModel.owns n).predicate.toFun r ->
    (BagModel.resources.tensor.toFun (BagModel.owns n,BagModel.owns n)).predicate.toFun r) :=
  BagModel.noDuplication n
example (p : Permutation) (n : Name) : BagModel.permute p (Bag.single n) = Bag.single (p.apply n) :=
  BagModel.permuteSingle p n
example (n : Name) : (BagModel.ownership.toFun n).predicate.toFun (Bag.single n) := rfl
example (n : Name) : Not ((BagModel.ownership.toFun n).predicate.toFun Bag.empty) := by
  intro h
  change Bag.empty = Bag.single n at h
  have counts := congrArg (fun x : Bag => x.count n) h
  simp [Bag.empty, Bag.single] at counts
example (R : ResourceAction Logic.tokens.toPartial.asResource) (P : Logic.tokens.toPartial.Pred)
    (p : Permutation) : Logic.tokens.toPartial.asResource.bang (R.rename p P) =
      R.rename p (Logic.tokens.toPartial.asResource.bang P) := R.bangRename p P

end Logic.Nominal.Sets.Tests

namespace Logic.HigherOrder.Nominal.Tests
open Logic.Nominal.Sets

variable {S : Signature} {G : List (Ty S.arity)} {A B : Ty S.arity}
example (M : Model S) (t : Term S G A) (env : Environment M G) :
    Exists fun E : List Logic.Nominal.Name => (M.types.interp A).action.Supports E (eval M t env) :=
  valueFiniteSupport M t env
example (M : Model S) (body : Term S (A :: G) B) (x : Term S G A) (env : Environment M G) :
    eval M (.app (.lam body) x) env = eval M (instantiate body x) env := betaSound M body x env
example (M : Model S) (f : Term S G (.arrow A B)) (env : Environment M G) :
    eval M (.lam (.app (weaken A f) (.var .here))) env = eval M f env := etaSound M f env
example (M : Model S) (t t' : Term S G A) (h : Convert t t') (env : Environment M G) :
    eval M t env = eval M t' env := conversionSound h M env
example (M : ParameterModel S) (t : Term S G A) (env : Environment M.toModel G)
    (a : Logic.Nominal.Name) (ha : Logic.Nominal.Outside a M.parameters)
    (he : Fresh (M.toModel.envSpace G) a env) : Fresh (M.types.interp A) a (eval M.toModel t env) :=
  evalFresh M t env a ha he

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
private def namedLambda : Term sample [] (.arrow (.base 0) (.base 0)) :=
  .lam (.const 0 Fin.elim0)
example : (eval (nameTerms sample 7) namedLambda PUnit.unit).toFun (2 : Nat) = (7 : Nat) := rfl
example : Not (Fresh ((nameTypes sample).interp (.arrow (.base 0) (.base 0))) 7
    (eval (nameTerms sample 7) namedLambda PUnit.unit)) := by
  intro h
  have hx : Fresh ((nameTypes sample).interp (.base 0)) 7 (2 : Nat) := (freshName 7 2).mpr (by decide)
  have bad := freshApplication h hx
  exact (freshName 7 7).mp bad rfl

private def hist : Scoped.History sample [.base 0] [.base 0] := .fresh (.base 0) (.head _) .empty
private def name : Term sample [.base 0] (.base 0) := .var .here
private def alias := Scoped.History.instantiate hist name
example : alias.terms (.here : Var [.base 0,.base 0] (.base 0)) = name := rfl
example : Not (Scoped.Apart hist (.head []) name name) := Scoped.noSelfApart hist (.head []) name
example : Exists fun env => Scoped.History.Legal (nameScoped sample 0) hist env := Scoped.nameHistoryInhabited hist
example : Scoped.Apart (hist.fresh (.base 0) (.head [])) (.head []) (.var .here)
    (weaken (.base 0) (.lam (.var (.there .here)) : Term sample [.base 0] (.arrow (.base 0) (.base 0)))) :=
  .newest (.head []) hist _

example {p : Ty S.arity} (t : Term S G p) :
    Not (Logic.HigherOrder.Quantified.Provable [Logic.HigherOrder.Quantified.atom t] .one) :=
  Quantified.noDiscard t
example {p : Ty S.arity} (t : Term S G p) :
    Not (Logic.HigherOrder.Quantified.Provable [Logic.HigherOrder.Quantified.atom t]
      (.tensor (Logic.HigherOrder.Quantified.atom t) (Logic.HigherOrder.Quantified.atom t))) :=
  Quantified.noDuplication t
example {p : Ty S.arity} (t : Term S G p) :
    Not (Logic.HigherOrder.Quantified.Provable [Logic.HigherOrder.Quantified.atom t]
      (.bang (Logic.HigherOrder.Quantified.atom t))) := Quantified.noPromotion t
example {p : Ty S.arity} {m Gamma C} (d : Logic.HigherOrder.Quantified.Derives m (S := S) (p := p) (G := G) Gamma C) :
    Quantified.Valid Gamma C := Quantified.resourceSoundness d
example (t : Term S G (.base 0)) (env : Environment (nameTerms S 0) G) (r : Logic.Nominal.Bag) :
    Quantified.interp (bagInterpretation S 0).forget (Logic.HigherOrder.Quantified.atom t) env r <->
      r = Logic.Nominal.Bag.single (eval (nameTerms S 0) t env) := bagAtom 0 t env r

end Logic.HigherOrder.Nominal.Tests

namespace Logic.HigherOrder.Nominal.Equational.Tests

variable {S : Signature} {N G : List (Ty S.arity)} {A B : Ty S.arity}
variable (hist : Scoped.History S N G) (E : List (Fact S N G))
variable (x y : Term S G A)
example : Entails hist [] (.equal x y) <-> Convert x y := equalityEmpty
example (body : Term S (A :: G) B) (h : Entails hist E (.equal x y)) :
    Entails hist E (.equal (instantiate body x) (instantiate body y)) := .congr body h
example (body : Term S (A :: G) B) :
    Entails hist [] (.equal (.app (.lam body) x) (instantiate body x)) := .convert (.beta body x)
example (body : Term S (A :: G) B) (h : Entails hist E (.equal x y)) :
    Entails hist E (.equal (.app (.lam body) x) (instantiate body y)) :=
  .trans (.convert (.beta body x)) (.congr body h)
-- Rewriting a captured value inside a lambda is a typed term-context case.
example (h : Entails hist E (.equal x y)) :
    Entails hist E (.equal (instantiate (.lam (.var (.there .here)) :
      Term S (A :: G) (.arrow B A)) x)
      (instantiate (.lam (.var (.there .here)) : Term S (A :: G) (.arrow B A)) y)) :=
  .congr _ h
example {f : Fact S N G} (h : Entails hist E (.equal x y))
    (k : Entails hist (.equal x y :: E) f) : Entails hist E f := h.cut k
example (allowed : List.Mem A N) (h : Entails hist E (.equal x y))
    (fresh : Entails hist E (.fresh allowed x y)) : Inconsistent hist E := equalityFreshnessConflict h fresh
example {H : List (Ty S.arity)} {target : Scoped.History S N H}
    (map : Scoped.History.Map hist target) {f : Fact S N G} (h : Entails hist E f) :
    Entails target (E.map (Fact.substitute map.terms)) (f.substitute map.terms) := h.substitute map
example {f : Fact S N G} (h : Entails hist E f) (M : ScopedModel S N)
    (env : Environment M.toModel G) (legal : Scoped.History.Legal M hist env)
    (facts : forall a, List.Mem a E -> a.Holds M env) : f.Holds M env := h.sound M env legal facts
example (h : Scoped.History S [.base 0] G) : Not (Inconsistent h []) := emptyConsistent h

end Logic.HigherOrder.Nominal.Equational.Tests


example : Not (forall {G}
    (D : Logic.HigherOrder.Quantified.Context Logic.HigherOrder.Examples.signature Logic.HigherOrder.Examples.nat G)
    (C : Logic.HigherOrder.Quantified.Formula Logic.HigherOrder.Examples.signature Logic.HigherOrder.Examples.nat G),
    Logic.HigherOrder.Nominal.Quantified.Valid D C -> Logic.HigherOrder.Quantified.Provable D C) :=
  Logic.HigherOrder.Nominal.Quantified.resourceIncomplete

namespace Logic.HigherOrder.Nominal.Equational.Tests
variable {S : Signature} {N G H : List (Ty S.arity)}
example (M : ScopedModel S N) (g : World S N G) (h : World S N H)
    (map : World.Map g h) (env : Environment M.toModel H) (legal : World.Legal M h env) :
    World.Legal M g (substituteEnvironment M.toModel map.terms env) := World.legalMap M map env legal
example (g : World S N G) (f : Fact S N G) (proof : g.Proves f) : World.Map (g.assume f) g :=
  World.Map.discharge g f proof
end Logic.HigherOrder.Nominal.Equational.Tests

namespace Logic.HigherOrder.Nominal.Equational.CombinedTests
open Scoped
variable {S : Signature} {N G H : List (Ty S.arity)} {s t : Ty S.arity}
variable (w : World S N G) (hist : Scoped.History S N G)
variable (A B C : Scoped.Formula S N G) (allowed : List.Mem s N)
variable (x y : Term S G s)

example {V D} (p : CutFree w V A) (q : CutFree w (A :: D) C) : CutFree w (V ++ D) C := cutAdmissible p q
example {D} (p : Provable w D C) : CutFree w D C := cutElimination p
example {m D} (p : Derives m w D C) : Valid w D C := soundness p
example {m D} (p : Derives m w D C) (M : Scoped.SupportedModel S N)
    (env : Environment M.toModel G) (legal : World.Legal M.toScopedModel w env)
    (r : M.resources.pcm.Resource) (input : Scoped.interpContext M.forget D env r) :
    ((M.formula C).toFun env).predicate.toFun r := supportedSoundness p M env legal r input
example {m D} (p : Derives m w D C) {h : World S N H} (map : World.Map w h) :
    Derives m h (substituteContext map.terms D) (Scoped.substituteFormula map.terms C) := substituteDerivation p map
example : Not (Provable (World.base hist) [] .zero) := consistency hist
example : Not (Provable (World.base hist) [token] .one) := noDiscard hist
example : Not (Provable (World.base hist) [token] (.tensor token token)) := noDuplication hist
example : Not (Provable (World.base hist) [token] (.bang token)) := noPromotion hist
example : Not (Provable (World.base hist) [.conj .one token] (.bang token)) := noBangFromWith hist
example : Not (Provable (World.base hist) [token] (.equal x x)) := noDiscardAtEquality hist x
example : Not (Provable (World.base hist) [.equal x x, token] (.tensor token token)) := noDuplicationWithEquality hist x
example : Not (Provable (World.base hist) [] (.fresh s allowed x x)) := noSelfFresh hist allowed x
example : Not (Provable (World.base (S := S) .empty) [] (.nabla s allowed (.all s
    (.fresh s allowed (weaken s (freshTerm s)) (freshTerm s))))) := noFreshForLater s allowed
example : CutFree w [] (.nabla s allowed (.equal (freshTerm s) (freshTerm s))) :=
  .nablaR (.equalR (.refl _) .oneR)
example : CutFree w [] (.nabla s allowed (.lolli (.equal (freshTerm s) (weaken s x)) .zero)) :=
  freshNamesDistinct w allowed x
-- One opened generic name is shared by both resource assumptions.
example (P Q : Scoped.Formula S N (s :: G)) :
    CutFree w [.nabla s allowed P, .nabla s allowed Q] (.nabla s allowed (.tensor P Q)) := by
  exact .blockR (Gamma := []) (bodies := [P,Q]) (.tensorR (Gamma := [P]) (Delta := [Q]) .id .id)
-- Empty generic blocks discharge an unused fresh scope without a closed term.
example : CutFree w [A] A := .blockL (s := s) (allowed := allowed) (bodies := []) .id
example (body : Term S (s :: G) t) :
    CutFree w [] (.equal (.app (.lam body) x) (HigherOrder.instantiate body x)) :=
  .equalR (.convert (.beta body x)) .oneR
example (f : Term S G (.arrow s t)) :
    CutFree w [] (.equal (.lam (.app (weaken s f) (.var .here))) f) :=
  .equalR (.convert (.eta f)) .oneR
-- The ordinary eigenvariable can have a function type with no closed constants.
example : CutFree w [] (.all (.arrow s t) (.equal (freshTerm (.arrow s t)) (freshTerm (.arrow s t)))) :=
  .allR (.equalR (.refl _) .oneR)
example (P : Scoped.Formula S N (s :: G)) :
    CutFree w [.equal x y, Scoped.instantiate s x P] (Scoped.instantiate s y P) := equalityTransport w x y P
example (P : Scoped.Formula S N (s :: G)) :
    CutFree w [.all s P] (Scoped.instantiate s x P) := .allL .id
example (P : Scoped.Formula S N (s :: G)) :
    CutFree w [Scoped.instantiate s x P] (.ex s P) := .exR .id
example {V D} (lemma : Provable w V (.lolli A B)) (argument : Provable w D A) :
    CutFree w (V ++ D) B := applyTheorem lemma argument
example {V D} (lemma : Provable w V (.lolli A B)) {h : World S N H} (map : World.Map w h)
    (argument : Provable h D (Scoped.substituteFormula map.terms A)) :
    CutFree h (substituteContext map.terms V ++ D) (Scoped.substituteFormula map.terms B) := applyTheoremAt lemma map argument
example (Gamma : Logic.Context) (C : Logic.Formula) :
    Provable (World.base hist) (Gamma.map embedPropositional) (embedPropositional C) <-> Logic.Provable Gamma C :=
  propositionalConservative hist Gamma C
example : Valid w [.conj A (.plus B C)] (.plus (.conj A B) (.conj A C)) := resourceDistribution w A B C
example : Not (forall {G} (h : Scoped.History S N G) (D : Scoped.Context S N G) (C : Scoped.Formula S N G),
    Valid (World.base h) D C -> Provable (World.base h) D C) := cofiniteResourceIncomplete
example (M : Scoped.SupportedModel S N) (P : Scoped.Formula S N (s :: G))
    (env : Environment M.toModel G) (r : M.resources.pcm.Resource) :
    Exists fun E => forall a, Logic.Nominal.Outside a E ->
      (Scoped.interp M.forget (.nabla s allowed P) env r <->
       Scoped.interp M.forget P ((M.domain s allowed).atom a,env) r) := M.nablaFreshWitness allowed P env r
example (P : Scoped.Formula S N (s :: G)) (h : w.Proves (.equal x y)) :
    CutFree w [Scoped.instantiate s x (.bang (.nabla s allowed (Scoped.weakenFormula s P)))]
      (Scoped.instantiate s y (.bang (.nabla s allowed (Scoped.weakenFormula s P)))) := instanceCongruence w h _

-- Lambda-valued atoms are observed through supported application.
private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
private def functionPredicate : Scoped.PredicateSymbol sample :=
  { name := 3, arity := 1, domain := fun _ => .arrow (.base 0) (.base 0) }
private def captured : Term sample [.base 0] (.arrow (.base 0) (.base 0)) := .lam (.var (.there .here))
private def observesFunction : Scoped.Formula sample [.base 0] [.base 0] := .atom functionPredicate (fun _ => captured)
example (a : Logic.Nominal.Name) (r : Logic.Nominal.Bag) :
    Scoped.interp (scopedBagModel sample [.base 0]).forget observesFunction (a,PUnit.unit) r <->
      r = Logic.Nominal.Bag.single a := Iff.rfl
example (a : Logic.Nominal.Name) (r : Logic.Nominal.Bag) :
    (((scopedBagModel sample [.base 0]).formula observesFunction).toFun (a,PUnit.unit)).predicate.toFun r <->
      r = Logic.Nominal.Bag.single a := Iff.rfl

end Logic.HigherOrder.Nominal.Equational.CombinedTests

namespace Logic.Nominal.Sets.FixedPointTests
variable {M : ResourceModel} (R : ResourceAction M)
variable (F : Map R.assertions R.assertions) (mono : R.Monotone F)
example : F.toFun (R.leastPreFixed F) = R.leastPreFixed F := R.leastPreFixedFixed F mono
example (I : R.Assertion) (closed : R.PreFixed F I) : R.Below (R.leastPreFixed F) I := R.leastPreFixedLeast F closed
example (p : Permutation) : R.leastPreFixed (Map.rename p F) = R.assertions.action.act p (R.leastPreFixed F) :=
  R.leastPreFixedRename F p
example (body : R.Positive) : R.Monotone (body.operator R) := body.monotone R
example (body : R.Positive) : R.Below ((body.operator R).toFun (body.least R)) (body.least R) := body.fold R
example (P : R.Assertion) (r : M.pcm.Resource) :
    ((R.iteration P).least).predicate.toFun r <-> R.FiniteIteration P r := R.iterationFinite P r
example : Not (R.Monotone R.negativeOperator) := R.negativeOperatorNotMonotone
example (n : Name) :
    ((BagModel.resources.iteration (BagModel.owns n)).least).predicate.toFun (Bag.single n) := by
  apply (BagModel.resources.iterationFinite _ _).mpr
  exact .cons (Bag.model.comm ((Bag.model.leftId _ _).mpr rfl)) rfl (.nil rfl)
example (n : Name) :
    ((BagModel.resources.iteration (BagModel.owns n)).least).predicate.toFun (Bag.add (Bag.single n) (Bag.single n)) := by
  apply (BagModel.resources.iterationFinite _ _).mpr
  apply ResourceAction.FiniteIteration.cons rfl rfl
  exact .cons (Bag.model.comm ((Bag.model.leftId _ _).mpr rfl)) rfl (.nil rfl)
end Logic.Nominal.Sets.FixedPointTests

namespace Logic.HigherOrder.Nominal.Equational.BudgetTests
variable {S : Signature} {N G : List (Ty S.arity)} (hist : Scoped.History S N G)
example : Not (Valid (World.base hist) [.conj .one token] (.bang token)) := invalidBangFromWith hist
example : Not (Valid (World.base hist) [.conj .one token] (.tensor token token)) := invalidDuplicationFromWith hist
end Logic.HigherOrder.Nominal.Equational.BudgetTests

namespace Logic.HigherOrder.Nominal.Inductive.Tests
variable {S : Signature} {N K G H J : List (Ty S.arity)}
variable (A : Body S N K G) (B : Body S N K K)
variable (P Q : Scoped.Formula S N K)
example : Entails P P := .refl P
example (pq : Entails P Q) (w : Equational.World S N G) :
    Equational.CutFree w [A.fill P] (A.fill Q) := A.mapProof pq w
example (pq : Entails P Q) : Entails (B.fill P) (B.fill Q) := B.monotone pq
example (sigma : Substitution S G H) :
    (A.substitute sigma).fill P = Scoped.substituteFormula sigma (A.fill P) := A.fillSubstitution sigma P
example (sigma : Substitution S G H) (tau : Substitution S H J) :
    (A.substitute sigma).substitute tau = A.substitute (Quantified.composeSubstitution sigma tau) := A.substituteComposition sigma tau
example : A.substitute (Quantified.identitySubstitution G) = A := A.substituteIdentity
example : Body.bind (.recur (Quantified.identitySubstitution K)) A = A := A.bindIdentity
example (C : Body S N J K) (R : Scoped.Formula S N J) :
    (Body.bind C A).fill R = A.fill (C.fill R) := A.fillBind C R
example (C : Body S N J K) (sigma : Substitution S G H) :
    (Body.bind C A).substitute sigma = Body.bind C (A.substitute sigma) := A.substituteBind C sigma
example (s : Ty S.arity) :
    (Body.all s (.recur (Quantified.weakeningSubstitution s)) : Body S N K K).fill P =
      .all s (Scoped.weakenFormula s P) := rfl
example (s : Ty S.arity) (allowed : List.Mem s N) :
    (Body.nabla s allowed (.recur (Quantified.weakeningSubstitution s)) : Body S N K K).fill P =
      .nabla s allowed (Scoped.weakenFormula s P) := rfl
example (s : Ty S.arity) (allowed : List.Mem s N) (pq : Entails P Q) :
    Entails
      ((Body.bang (.nabla s allowed (.all s (.recur
        (Quantified.composeSubstitution (Quantified.weakeningSubstitution s) (Quantified.weakeningSubstitution s)))))).fill P)
      ((Body.bang (.nabla s allowed (.all s (.recur
        (Quantified.composeSubstitution (Quantified.weakeningSubstitution s) (Quantified.weakeningSubstitution s)))))).fill Q) :=
  Body.monotone _ pq
example (M : Scoped.Model S N) (env : Environment M.toModel G) :
    Scoped.interp M (A.fill P) env = A.interp M (Scoped.interp M P) env := A.interpFill M P env
example (M : Scoped.SupportedModel S N) (env : Environment M.toModel G) (I : (predicateSpace M K).Carrier) :
    ((A.supported M).toFun (env,I)).predicate.toFun = A.interp M.forget (fun rho => (I.toFun rho).predicate.toFun) env :=
  A.supportedAgreement M I env
example (M : Scoped.SupportedModel S N) : (B.operator M).toFun (B.least M) = B.least M := B.leastFixed M
example (step : Entails (B.fill P) P) (M : Scoped.SupportedModel S N) :
    Included M.forget (fun env => ((B.least M).toFun env).predicate.toFun) (Scoped.interp M.forget P) := B.invariantSound P step M
example (step : Entails (B.fill P) P) (n : Nat) : Entails (B.approximation n) P := B.approximationInduction P step n
example (n : Nat) : Entails (B.approximation n) (B.approximation (n + 1)) := B.approximationStep n
example (M : Scoped.SupportedModel S N) (n : Nat) :
    Included M.forget (Scoped.interp M.forget (B.approximation n))
      (fun env => ((B.least M).toFun env).predicate.toFun) := B.approximationBelowLeast M n
example (step : Entails (B.fill P) P) (n : Nat) (w : Equational.World S N G) (sigma : Substitution S K G)
    {V D : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (producer : Equational.Provable w V (Scoped.substituteFormula sigma (B.approximation n)))
    (consumer : Equational.Provable w (Scoped.substituteFormula sigma P :: D) C) :
    Equational.CutFree w (V ++ D) C := B.approximationUse P step n w sigma producer consumer
example : Entails ((seedBody P).fill P) P := seedInvariant P
example (M : Scoped.SupportedModel S N) (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    (((seedBody P).least M).toFun env).predicate.toFun r <-> Scoped.interp M.forget P env r := seedLeast P M env r
example (M : Scoped.SupportedModel S N) (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    Not ((((Body.recur (Quantified.identitySubstitution K) : Body S N K K).least M).toFun env).predicate.toFun r) :=
  pureRecursionEmpty M env r
-- The target may contain earlier names. Formal arguments do not promise
-- distinctness or freshness, so both arguments can denote that one name.
example (s : Ty S.arity) (allowed : List.Mem s N) :
    Equational.World.Map (parameterWorld [s,s]) (Equational.World.base (.fresh s allowed (.empty (S := S)))) :=
  instantiateWorld _ (fun v => match v with | .here => .var .here | .there .here => .var .here)
example (M : Scoped.SupportedModel S N) (env : Environment M.toModel K) :
    Equational.World.Legal M.toScopedModel (parameterWorld K) env := parameterLegal M.toScopedModel env
end Logic.HigherOrder.Nominal.Inductive.Tests

namespace Logic.Nominal.Sets.RelationFixedPointTests
variable {M : ResourceModel} (R : ResourceAction M) (X : Space.{0})
variable (F : Map (R.relations X) (R.relations X)) (mono : R.RelationMonotone X F)
example : F.toFun (R.relationLeast X F) = R.relationLeast X F := R.relationLeastFixed X F mono
example (P : (R.relations X).Carrier) (step : R.RelationPreFixed X F P) :
    R.RelationBelow X (R.relationLeast X F) P := R.relationLeastInduction X F step
example (p : Permutation) : R.relationLeast X (Map.rename p F) = (R.relations X).action.act p (R.relationLeast X F) :=
  R.relationLeastRename X F p
example (n : Nat) : Not (((ApproximationBoundary.approximation n).toFun .none).predicate.toFun (0 : Nat)) :=
  ApproximationBoundary.noFiniteLimit n
example : (ApproximationBoundary.least.toFun .none).predicate.toFun (0 : Nat) := ApproximationBoundary.leastLimit
example : Not (forall x r, (ApproximationBoundary.least.toFun x).predicate.toFun r ->
    Exists fun n => ((ApproximationBoundary.approximation n).toFun x).predicate.toFun r) :=
  ApproximationBoundary.notFiniteApproximationComplete
end Logic.Nominal.Sets.RelationFixedPointTests

namespace Logic.Inductive.General.Tests

variable (a b : Formula) (f : Body)

example : CutFree [f.fill (.mu f)] (.mu f) := fold f
example : CutFree [.mu f] (f.fill (.mu f)) := unfold f
example (i : Formula) (step : CutFree [f.fill i] i) : CutFree [.mu f] i := induction f step
example {g d : Context} {c : Formula} (p : CutFree g (.mu f))
    (q : CutFree (.mu f :: d) c) : CutFree (g ++ d) c := cutAdmissible p q
example {g : Context} {c : Formula} (p : Provable g c) : CutFree g c := cutElimination p
example {g : Context} {c : Formula} : Valid g c <-> CutFree g c := validIffCutFree
example (m : Model) (good : m.Admissible) : m.body f (m.interp (.mu f)) = m.interp (.mu f) :=
  m.fixedPoint good f
example (r : ResourceModel) : (resourceModel r).Admissible := resourceAdmissible r
example : Phase.model.Admissible := Phase.admissible
example : CutFree [.mu .recur] .zero := pureRecursionEmpty
example : CutFree [a] (.mu (seed a)) := seedFold a
example : CutFree [.mu (seed a)] a := seedInduction a
example : CutFree [] (.mu (listBody a)) := listNil a
example : CutFree [a, .mu (listBody a)] (.mu (listBody a)) := listCons a
example : CutFree [a,a,a] (.mu (listBody a)) := listBuild a 3
example : CutFree [.mu (seed (.tensor (.mu (listBody a)) (.bang b)))]
    (.tensor (.mu (listBody a)) (.bang b)) := nestedInvariant a b
example : CutFree [.mu (.bang .recur)] .zero := bangRecursionEmpty
example : CutFree [.mu (.lolli a .recur)] (.lolli a (.mu (.lolli a .recur))) := implicationUnfold a
example : CutFree [.mu (seed (.mu (seed a)))] a := seedCompose a
example (h : CutFree [a] b) : CutFree [(Body.bang (.tensor .recur (.lolli a .recur))).fill a]
    ((Body.bang (.tensor .recur (.lolli a .recur))).fill b) := Body.mapProof _ h
example (p q : Body) (h : forall i, CutFree [p.fill i] (q.fill i)) :
    CutFree [.mu p] (.mu q) := bodyComparison p q h
-- Exchange preserves two separate linear occurrences even around induction.
example : CutFree [a,b,a] (.tensor (.mu (listBody a)) b) :=
  .exchange (List.Perm.cons a (List.Perm.swap _ _ [])) (.tensorR (listBuild a 2) .id)
example (i : Nat) : Not (Provable [.atom i] (.tensor (.atom i) (.atom i))) := noDuplication i
example (i : Nat) : Not (Provable [.atom i] .one) := noDiscard i
example (i : Nat) : Not (Provable [] (.atom i)) := consistency i
example : Not (Provable [] .zero) := zeroConsistency
example (i : Nat) : Not (Provable [.conj .one (.atom i)] (.bang (.atom i))) := noBangFromWith i
example : Not (Provable [.mu (listBody (.atom 0))] .one) := noDiscardList
example : Not (Provable [.conj (.atom 0) (.plus (.atom 1) (.atom 2))]
    (.plus (.conj (.atom 0) (.atom 1)) (.conj (.atom 0) (.atom 2)))) := noDistribution
example {g : Logic.Context} {c : Logic.Formula} :
    Provable (g.map Formula.embed) (Formula.embed c) <-> Logic.CutFree g c := conservativeIff
example {g : Context} {c : Formula} (h : Not (Provable g c)) :
    Not (Phase.model.Valid g c) := countermodel h

end Logic.Inductive.General.Tests

namespace Logic.HigherOrder.Nominal.Inductive.Phase.Tests
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution weakeningSubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)}
variable (i j : Scoped.Formula S N K) (x y : Predicate S N K)
variable (hx : Candidate i x) (hy : Candidate j y)
variable (w : World S N G) (v : World S N H) (args : Substitution S K G)
variable (sigma : Substitution S G H) (legal : Admissible w v sigma)

example : Natural (close x) := closeNatural x
example : Closed (close x) := closeClosed x
example (g : Scoped.Context S N G) (h : x w args g) :
    close x v (composeSubstitution args sigma) (substituteContext sigma g) :=
  closeNatural x args sigma legal g (enter hx.natural w args g h)
example : Candidate (.tensor i j) (tensor x y) := hx.tensor hy
example : Candidate (.conj i j) (meet x y) := hx.conj hy
example : Candidate (.plus i j) (plus x y) := hx.plus hy
example : Candidate (.lolli i j) (lolli x y) := hx.lolli hy
example : Candidate (.bang i) (bang x) := hx.bang
example : Candidate (Scoped.substituteFormula args i) (reindex args x) := hx.reindex args
example (b : Body S N K G) : Candidate (b.fill i) (interpret x b) := fundamental b hx
example (b : Body S N K G) (h : Included x y) : Included (interpret x b) (interpret y b) := interpretMonotone b h
example (b : Body S N K G) :
    @Eq (Predicate S N H) (interpret x (b.substitute sigma)) (reindex sigma (interpret x b)) :=
  interpretSubstitution b x sigma
example {L} (a : Body S N K G) (b : Body S N L K) (p : Predicate S N L) :
    @Eq (Predicate S N G) (interpret p (Body.bind b a)) (interpret (interpret p b) a) := interpretBind a b p
example (d : Scoped.Context S N G) (c : Scoped.Formula S N G) (test : Tests x w args d c) :
    Tests x v (composeSubstitution args sigma) (substituteContext sigma d) (Scoped.substituteFormula sigma c) :=
  test.transport sigma legal
example (s : Ty S.arity) (allowed : List.Mem s N) :
    x (w.fresh s allowed) (composeSubstitution args (weakeningSubstitution s))
      (Scoped.weakenContext s [Scoped.substituteFormula args i]) :=
  hx.natural args (weakeningSubstitution s) (Admissible.fresh w s allowed) _ (hx.identity w args)
example (f : Equational.Fact S N G) : x (w.assume f) args [Scoped.substituteFormula args i] := hx.identity _ _
example (s : Ty S.arity) (a : Scoped.Formula S N (s :: K)) (p : Predicate S N (s :: K))
    (hp : Candidate a p) : Candidate (.all s a) (all p) := hp.all
example (s : Ty S.arity) (a : Scoped.Formula S N (s :: K)) (p : Predicate S N (s :: K))
    (hp : Candidate a p) : Candidate (.ex s a) (ex p) := hp.ex
example (s : Ty S.arity) (allowed : List.Mem s N) (a : Scoped.Formula S N (s :: K))
    (p : Predicate S N (s :: K)) (hp : Candidate a p) : Candidate (.nabla s allowed a) (nabla allowed p) := hp.nabla allowed
-- Candidate construction preserves both ordinary and nominal binders around
-- recursive calls with changed argument substitutions.
example (s : Ty S.arity) (allowed : List.Mem s N) :
    Candidate ((Body.bang (.nabla s allowed (.all s (.recur
      (composeSubstitution (weakeningSubstitution s) (weakeningSubstitution s)))))).fill i)
      (interpret x (.bang (.nabla s allowed (.all s (.recur
        (composeSubstitution (weakeningSubstitution s) (weakeningSubstitution s))))))) := fundamental _ hx
-- Repeated formal arguments may denote the same earlier fresh name.
example (s : Ty S.arity) (allowed : List.Mem s N) (a : Scoped.Formula S N [s,s])
    (p : Predicate S N [s,s]) (hp : Candidate a p) :
    p (World.base (.fresh s allowed (.empty (S := S))))
      ((fun z => match z with | .here => .var .here | .there .here => .var .here) : Substitution S [s,s] [s])
      [Scoped.substituteFormula
        ((fun z => match z with | .here => .var .here | .there .here => .var .here) : Substitution S [s,s] [s]) a] := hp.identity _ _
example (b : Body S N K K) : Natural (least b) := leastNatural b
example (b : Body S N K K) : Closed (least b) := leastClosed b
example (b : Body S N K K) : PreFixed b (least b) := leastFold b
example (b : Body S N K K) (pre : PreFixed b x) : Included (least b) x := leastInduction b (.intro i hx) pre
-- This theorem intentionally requires actual fold/induction rule evidence.
example (b : Body S N K K) (rules : InductionRules b i) : Candidate i (least b) := leastCandidate b i rules
example (b : Body S N K K) (rules : InductionRules b i) : Included (least b) (interpret (least b) b) := leastUnfold b i rules
example : Candidate (.zero : Scoped.Formula S N K) (least (.recur (identitySubstitution K))) := emptyCandidate
example (g : Scoped.Context S N G) (no : Not (Equational.CutFree w g .zero)) :
    Not (least (.recur (identitySubstitution K)) w args g) := fun h => no (emptyReflects w args g h)

end Logic.HigherOrder.Nominal.Inductive.Phase.Tests

namespace Logic.HigherOrder.Nominal.Equational.ConversionTests
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N G H : List (Ty S.arity)}
variable (w : World S N G) (v : World S N H)
variable (a b c : Scoped.Formula S N G) (g d : Scoped.Context S N G)

example (h : FormulaEqual w a b) : FormulaEqual w b a := h.symm
example (h : FormulaEqual w a b) (k : FormulaEqual w b c) : FormulaEqual w a c := h.trans k
example (h : FormulaEqual w a b) : Scoped.formulaSize a = Scoped.formulaSize b := h.size
example (h : ContextEqual w g d) : g.length = d.length := h.length
example (h : FormulaEqual w a b) (map : World.Map w v) :
    FormulaEqual v (Scoped.substituteFormula map.terms a) (Scoped.substituteFormula map.terms b) := h.transport map
example (h : FormulaEqual w a b) : CutFree w [a] b /\ CutFree w [b] a := h.derivesBoth
example (h : FormulaEqual w a b) : CutFree w [.lolli b c] (.lolli a c) :=
  (FormulaEqual.lolli h.symm (FormulaEqual.refl w c)).derives
example (p : CutFree w g a) (context : ContextEqual w g d) (conclusion : FormulaEqual w a b) :
    CutFree w d b := convertCutFree p context conclusion
example (p : Provable w g a) (map : World.Map w v) (d : Scoped.Context S N H) (b : Scoped.Formula S N H)
    (context : ContextEqual v (substituteContext map.terms g) d)
    (conclusion : FormulaEqual v (Scoped.substituteFormula map.terms a) b) : Provable v d b :=
  convertDerivation p map context conclusion
example (s : Ty S.arity) (allowed : List.Mem s N) (a b : Scoped.Formula S N (s :: G))
    (h : FormulaEqual (w.fresh s allowed) a b) :
    CutFree w [.nabla s allowed a, .nabla s allowed a]
      (.tensor (.nabla s allowed b) (.nabla s allowed b)) :=
  convertCutFree (.tensorR .id .id) (ContextEqual.refl w _)
    (.tensor (.nabla h) (.nabla h))
-- Congruence cannot merge or erase linear occurrences.
example : Not (ContextEqual w [a,a] [a]) := by
  intro h
  have impossible := h.length
  cases impossible
example : Not (ContextEqual w [a] []) := by
  intro h
  cases h
example : Not (FormulaEqual w (.conj .one a) (.bang a)) := by
  intro h
  cases h
-- Equality of the test itself may change both endpoints. The consumer's
-- world contains the changed test, and derives the original fact from it.
example {s} (t u t' u' : Term S G s)
    (left : w.Proves (.equal t t')) (right : w.Proves (.equal u u')) :
    CutFree w [.equal t' u'] (.equal t u) :=
  convertCutFree (Derives.testL (.equal t u) (.equalR (.hyp (.head _)) .oneR))
    (.cons (.equal left right) .nil) (FormulaEqual.refl w _)
example {s} (t u : Term S G s) (body : Scoped.Formula S N (s :: G))
    (related : w.Proves (.equal t u)) (p : CutFree w g (Scoped.instantiate s t body)) :
    CutFree w g (Scoped.instantiate s u body) := by
  apply convertCutFree p (ContextEqual.refl w g)
  apply FormulaEqual.instances
  intro r z
  cases z with
  | here => exact related
  | there z => exact .refl _
-- The same structural transformer preserves known countermodels; allowing
-- equality conversion still supplies no unpaid resource occurrences.
example (hist : Scoped.History S N G) (p : CutFree (World.base hist) [token] a)
    (related : FormulaEqual (World.base hist) a (.tensor token token)) : False :=
  noDuplication hist ((convertCutFree p (ContextEqual.refl _ _) related).ofCutFree .full)
example (hist : Scoped.History S N G) (p : CutFree (World.base hist) [token] a)
    (related : FormulaEqual (World.base hist) a .one) : False :=
  noDiscard hist ((convertCutFree p (ContextEqual.refl _ _) related).ofCutFree .full)
end Logic.HigherOrder.Nominal.Equational.ConversionTests

namespace Logic.HigherOrder.Nominal.Inductive.Phase.EqualityTests
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N K L G H : List (Ty S.arity)}
variable (w : World S N G) (v : World S N H) (args args' : Substitution S K G)
variable (i : Scoped.Formula S N K) (x : Predicate S N K) (hx : EqualityCandidate i x)

example : EqualityCandidate i (equalProof i) := EqualityCandidate.proof i
example : @Eq (Predicate S N K) (proof i) (equalProof i) := proofEqualsEqualProof i
example (h : ArgsEqual w args args') (g : Scoped.Context S N G) (p : proof i w args g) :
    proof i w args' g := proofRespectful i w args args' h g p
example (h : ArgsEqual w args args') (g : Scoped.Context S N G) (p : x w args g) :
    x w args' g := hx.respectful w args args' h g p
example (b : Body S N K G) : EqualityCandidate (b.fill i) (equalityInterpret x b) := equalityFundamental b hx
example (b : Body S N K G) : @Eq (Predicate S N G) (equalityInterpret x b) (interpret x b) :=
  equalityInterpretEq b x
example (b : Body S N K G) : Respectful (interpret x b) := interpretRespectful hx.respectful b
example (sigma : Substitution S K L) :
    @Eq (Predicate S N L) (equalProof (Scoped.substituteFormula sigma i)) (reindex sigma (equalProof i)) :=
  equalProofSubstitution sigma i
example (b : Body S N K G) (sigma : Substitution S G H) :
    @Eq (Predicate S N H) (equalityInterpret x (b.substitute sigma)) (reindex sigma (equalityInterpret x b)) :=
  equalityInterpretSubstitution b x sigma
example (a : Body S N K G) (b : Body S N L K) (y : Predicate S N L) :
    @Eq (Predicate S N G) (equalityInterpret y (Body.bind b a)) (equalityInterpret (equalityInterpret y b) a) :=
  equalityInterpretBind a b y
-- Both arguments can name the same nominal declaration; no distinctness
-- constraint is hidden in the candidate's formal parameter context.
example (s : Ty S.arity) (allowed : List.Mem s N) (i : Scoped.Formula S N [s,s]) :
    equalProof i (World.base (.fresh s allowed (.empty (S := S))))
      ((fun z => match z with | .here => .var .here | .there .here => .var .here) : Substitution S [s,s] [s])
      [Scoped.substituteFormula
        ((fun z => match z with | .here => .var .here | .there .here => .var .here) : Substitution S [s,s] [s]) i] :=
  (equalProofCandidate i).identity _ _
example (s : Ty S.arity) (allowed : List.Mem s N) :
    EqualityCandidate ((Body.bang (.nabla s allowed (.all s (.recur
      (composeSubstitution (weakeningSubstitution s) (weakeningSubstitution s)))))).fill i)
      (equalityInterpret x (.bang (.nabla s allowed (.all s (.recur
        (composeSubstitution (weakeningSubstitution s) (weakeningSubstitution s))))))) := equalityFundamental _ hx
example (b : Body S N K K) : Natural (equalityLeast b) := equalityLeastNatural b
example (b : Body S N K K) : Closed (equalityLeast b) := equalityLeastClosed b
example (b : Body S N K K) : Respectful (equalityLeast b) := equalityLeastRespectful b
example (b : Body S N K K) : EqualityPreFixed b (equalityLeast b) := equalityLeastFold b
example (b : Body S N K K) (pre : EqualityPreFixed b x) : Included (equalityLeast b) x :=
  equalityLeastInduction b (.intro i hx) pre
-- The induction interface remains an explicit hypothesis here, rather than
-- a hidden rule added to the existing combined judgment.
example (b : Body S N K K) (rules : InductionRules b i) : EqualityCandidate i (equalityLeast b) :=
  equalityLeastCandidate b i rules
example (b : Body S N K K) (rules : InductionRules b i) :
    Included (equalityLeast b) (equalityInterpret (equalityLeast b) b) := equalityLeastUnfold b i rules
example : EqualityCandidate (.zero : Scoped.Formula S N K) (equalityLeast (.recur (identitySubstitution K))) :=
  emptyEqualityCandidate
example (g : Scoped.Context S N G) (no : Not (Equational.CutFree w g .zero)) :
    Not (equalityLeast (.recur (identitySubstitution K)) w args g) := fun h => no (emptyEqualityReflects w args g h)
end Logic.HigherOrder.Nominal.Inductive.Phase.EqualityTests

namespace Logic.HigherOrder.Nominal.Inductive.Kernel.Regression
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)}
variable (w : World S N G) (b : Body S N K K) (i : Formula S N K)
variable (args args' : Substitution S K G)

-- Actual object rules, including arbitrary invariants containing fixed points.
example : CutFree w [substituteFormula args (b.fill (definition b))] (.mu b args) := fold b w args
example : CutFree w [.mu b args] (substituteFormula args (b.fill (definition b))) := unfold b w args
example (step : CutFree (parameterWorld K) [b.fill i] i) :
    CutFree w [.mu b args] (substituteFormula args i) := induction b w args step
example (eq : SubstitutionsEqual w args args') : CutFree w [.mu b args] (.mu b args') := muEquality w b args args' eq
example : CutFree w [] (.mu (listBody i) args) := listNil w i args
example : CutFree w [substituteFormula args i, .mu (listBody i) args] (.mu (listBody i) args) := listCons w i args
example : CutFree w (List.replicate 5 (substituteFormula args i)) (.mu (listBody i) args) := listBuild w i args 5
example : CutFree w [.mu (.recur (identitySubstitution K)) args] .zero := emptyRecursion w args
example : CutFree w [.mu (.plus (.fixed (definition b)) (.recur (identitySubstitution K))) args] (.mu b args) :=
  seedNested w b args
example (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree w [.mu (.nabla s allowed (.recur (weakeningSubstitution s))) args] .zero := genericEmpty w s allowed args

-- Cut is eliminated even when the cut formula itself is inductive.
example (d : Context S N G) (c : Formula S N G) (client : CutFree w (.mu (listBody i) args :: d) c) :
    CutFree w (List.replicate 3 (substituteFormula args i) ++ d) c := listUse w i args 3 client
example (g d : Context S N G) (a c : Formula S N G)
    (p : CutFree w g a) (q : CutFree w (a :: d) c) : CutFree w (g ++ d) c := cutAdmissible p q
example (g : Context S N G) (a : Formula S N G) (p : Provable w g a) : CutFree w g a := cutElimination p
example (g : Context S N G) (a : Formula S N G) : Provable w g a <-> CutFree w g a := provableIffCutFree
example (g : Context S N G) (a : Formula S N G) (p : Provable w g a) : Phase.Realizes w g a := candidateSoundness p

-- Linear constructors and eigenvariable rules remain available around mu.
example : CutFree w [.mu b args, .mu b args'] (.tensor (.mu b args) (.mu b args')) := .tensorR .id .id
example : CutFree w [] (.lolli (.mu b args) (.mu b args)) := .lolliR .id
example : CutFree w [.bang (.mu b args)] (.tensor (.mu b args) (.mu b args)) :=
  .contract (.tensorR (.derelict .id) (.derelict .id))
example : CutFree w [.bang (.mu b args)] .one := .weaken .oneR
example : CutFree w [.plus (.mu b args) (.mu b args)] (.mu b args) := .plusL .id .id
example : CutFree w [.conj (.mu b args) (.mu b args)] (.mu b args) := .withL1 .id
example (s : Ty S.arity) : CutFree w [] (.all s (.lolli
    (weakenFormula s (.mu b args)) (weakenFormula s (.mu b args)))) := .allR (.lolliR .id)
example (s : Ty S.arity) (t : Term S G s) (a : Formula S N (s :: G)) :
    CutFree w [instantiate s t a] (.ex s a) := .exR .id
example (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N (s :: G)) :
    CutFree w [.nabla s allowed a] (.nabla s allowed a) := .generic .id
example (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree w [] (.nabla s allowed .one) := .nablaR .oneR

-- Scope transport and pointwise argument equality preserve the entire judgment.
example (v : World S N H) (sigma : Substitution S G H) (legal : Admissible w v sigma)
    (g : Context S N G) (a : Formula S N G) (p : CutFree w g a) :
    CutFree v (substituteContext sigma g) (substituteFormula sigma a) := substituteWith p sigma legal
example (g d : Context S N G) (a c : Formula S N G) (p : CutFree w g a)
    (eqg : ContextEqual w g d) (eqa : FormulaEqual w a c) : CutFree w d c := convertCutFree p eqg eqa
example : Phase.EqualityCandidate (definition b) (Phase.least (Phase.interpretBody b)) :=
  Phase.muCandidate b (Phase.interpretBody b) (Phase.interpretBodyMonotone b) (fun h => Phase.bodyCandidate b h)
example : Phase.EqualityCandidate (.mu b args) (Phase.interpretFormula (.mu b args)) := Phase.formulaCandidate _
example (a : Formula S N G) (sigma : Substitution S G H) :
    @Eq (Phase.Predicate S N H) (Phase.interpretFormula (substituteFormula sigma a))
      (Phase.reindex sigma (Phase.interpretFormula a)) := Phase.interpretFormulaSubstitution a sigma
example : @Eq (Phase.Predicate S N K) (Phase.interpretFormula (b.fill i))
    (Phase.interpretBody b (Phase.interpretFormula i)) := Phase.interpretBodyFill b i

-- Independent resource-model checks include derivations with cut and induction.
example (g : Context S N G) (a : Formula S N G) (p : Provable w g a) : Valid w g a := soundness p
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [] .zero) := consistency hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] .one) := noDiscard hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] (.tensor token token)) := noDuplication hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [] (.mu (.recur (identitySubstitution K)) args)) :=
  noEmptyRecursion hist args
end Logic.HigherOrder.Nominal.Inductive.Kernel.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Kernel.ConservativeRegression
open Equational
variable {S : Signature} {N G : List (Ty S.arity)}
example (w : World S N G) (g : Scoped.Context S N G) (c : Scoped.Formula S N G) :
    Provable w (embedContext g) (embed c) <-> Equational.Provable w g c := coreConservative
example (w : World S N G) (g : Context S N G) (c : Formula S N G) (p : Provable w g c)
    (hg : NoMuContext g) (hc : NoMu c) : Equational.CutFree w (eraseContext g) (erase c) := coreReflection p hg hc
example (w : World S N G) (g : Scoped.Context S N G) (c : Scoped.Formula S N G) (p : Equational.CutFree w g c) :
    CutFree w (embedContext g) (embed c) := embedDerivation p
example (c : Scoped.Formula S N G) : erase (embed c) = c := eraseEmbed c
example (g : Scoped.Context S N G) : eraseContext (embedContext g) = g := eraseEmbedContext g
example (c : Scoped.Formula S N G) : NoMu (embed c) := noMuEmbed c
example (w : World S N G) (a b c : Formula S N G) :
    Valid w [.conj a (.plus b c)] (.plus (.conj a b) (.conj a c)) := resourceDistribution w a b c
example : Not (forall {H} (hist : Scoped.History S N H) (g : Context S N H) (c : Formula S N H),
    Valid (World.base hist) g c -> Provable (World.base hist) g c) := supportedResourceIncomplete
example (i : Nat) : Not (Provable (S := S) (N := N) (World.base .empty)
    [embed (Equational.embedPropositional (.conj .one (.atom i)))]
    (embed (Equational.embedPropositional (.bang (.atom i))))) := noBangFromWith i
end Logic.HigherOrder.Nominal.Inductive.Kernel.ConservativeRegression

namespace Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Regression
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K L G H : List (Ty S.arity)} {P Q R : List (List (Ty S.arity))}
variable (a : Template S N P G) (b : Definition S N P K G)
variable (rho eta : Assignment S N P) (theta : Replacement S N P Q) (tau : Replacement S N Q R)
variable (sigma : Substitution S G H)

example : a.bind identity = a := a.bindIdentity
example : b.bind identity = b := b.bindIdentity
example : (a.bind theta).bind tau = a.bind (fun i => (theta i).bind tau) := a.bindComposition theta tau
example : (b.bind theta).bind tau = b.bind (fun i => (theta i).bind tau) := b.bindComposition theta tau
example : (a.substitute sigma).bind theta = (a.bind theta).substitute sigma := a.bindSubstitution theta sigma
example : (b.substitute sigma).bind theta = (b.bind theta).substitute sigma := b.bindSubstitution theta sigma
example : (a.substitute sigma).instantiate rho = substituteFormula sigma (a.instantiate rho) := a.instantiateSubstitution rho sigma
example : (b.substitute sigma).instantiate rho = Body.substitute sigma (b.instantiate rho) := b.instantiateSubstitution rho sigma
example (delta : Assignment S N Q) : (a.bind theta).instantiate delta = a.instantiate (fun i => (theta i).instantiate delta) :=
  a.instantiateBind theta delta
example (delta : Assignment S N Q) : (b.bind theta).instantiate delta = b.instantiate (fun i => (theta i).instantiate delta) :=
  b.instantiateBind theta delta

-- An added predicate slot is distinct from every ordinary variable binder.
example (t : Template S N P K) : (a.weaken).bind (opening t) = a := a.openWeaken t
example (t : Template S N (K :: P) G) (u : Template S N P K) :
    (t.bind (lift theta)).bind (opening (u.bind theta)) = (t.bind (opening u)).bind theta := t.liftOpening u theta
example (t : Template S N (K :: P) G) (u : Template S N P K) :
    (t.bind (opening u)).instantiate rho = t.instantiate (extendAssignment (u.instantiate rho) rho) := t.instantiateOpening u rho
example (t : Definition S N (L :: P) K G) (u : Template S N P L) :
    (t.bind (opening u)).instantiate rho = t.instantiate (extendAssignment (u.instantiate rho) rho) := t.instantiateOpening u rho

-- Bound term variables can be passed into formulas of any simple type.
example (s : Ty S.arity) (f : Formula S N [s]) :
    (Template.all s parameter).instantiate (singleAssignment f) = .all s f := allParameterInstance s f
example (s : Ty S.arity) (f : Formula S N [s]) :
    (Template.ex s parameter).instantiate (singleAssignment f) = .ex s f := exParameterInstance s f
example (s : Ty S.arity) (allowed : List.Mem s N) (f : Formula S N [s]) :
    (Template.nabla s allowed parameter).instantiate (singleAssignment f) = .nabla s allowed f := nablaParameterInstance s allowed f
example (s t : Ty S.arity) (f : Formula S N [.arrow s t]) :
    (Template.all (.arrow s t) parameter).instantiate (singleAssignment f) = .all (.arrow s t) f := allParameterInstance _ f

-- Parameters may have different arities and opposite variances.
example (args : Substitution S K G) (args' : Substitution S L G) :
    (Template.lolli (.hole (.here : Slot [K,L] K) args) (.hole (.there .here) args') : Template S N [K,L] G).checkVariance
      (fun i => match i with | .here => false | .there .here => true | .there (.there j) => nomatch j) true = true := rfl
example : (listTemplate : Template S N [K] K).checkVariance (fun _ => true) true = true := listCovariant
example : (negativeTemplate : Template S N [K] K).checkVariance (fun _ => false) true = true := negativeContravariant
example : (negativeTemplate : Template S N [K] K).checkVariance (fun _ => true) true = false := negativeNotCovariant
example : (mixedTemplate : Template S N [K] K).checkVariance (fun _ => true) true = false := mixedNotCovariant
example : (mixedTemplate : Template S N [K] K).checkVariance (fun _ => false) true = false := mixedNotContravariant
example (f : Formula S N K) : listTemplate.instantiate (singleAssignment f) = definition (listBody f) := listInstance f
example (f g : Formula S N K) (h : CutFree (parameterWorld K) [f] g) :
    CutFree (parameterWorld K) [definition (listBody f)] (definition (listBody g)) := listParameterMap f g h
example (t : Template S N [K] K) : listTemplate.bind (fun i => match i with | .here => t | .there j => nomatch j) =
    .mu (.plus (.fixed (.fixed .one)) (.tensor (.fixed t) (.recur (identitySubstitution K)))) (identitySubstitution K) := listReplacement t
example : Not (Provable (S := S) (N := N) (World.base .empty) [.lolli .zero .zero] (.lolli .one .zero)) := noCovariantAntecedent
example : Not (forall (t : Template S N [[]] []) (r e : Assignment S N [[]]), UniformLe r e ->
    CutFree (World.base .empty) [t.instantiate r] (t.instantiate e)) := notEveryTemplateMonotone

-- Proof transport preserves both occurrences of a repeated linear assumption.
example (w : World S N G) (eq : Equivalent rho eta) :
    CutFree w [a.instantiate eta, a.instantiate eta] (.tensor (a.instantiate eta) (a.instantiate eta)) :=
  transportCutFree [a,a] (.tensor a a) (fun t _ => t.relatedEquivalent (.intro eq.right eq.left))
    ((Template.tensor a a).relatedEquivalent eq) w (.tensorR .id .id)
example (w : World S N G) (g : List (Template S N P G)) (eq : Equivalent rho eta) :
    Provable w (g.map (Template.instantiate rho)) (a.instantiate rho) <->
      Provable w (g.map (Template.instantiate eta)) (a.instantiate eta) := equivalentProvable g a eq w
example (w : World S N G) (signs : Directions P) (ok : a.checkVariance signs true = true) (h : Directed signs rho eta) :
    CutFree w [a.instantiate rho] (a.instantiate eta) := a.varianceMap signs ok h w
example (w : World S N G) (eq : Equivalent rho eta) :
    CutFree w [a.instantiate rho] (a.instantiate eta) /\ CutFree w [a.instantiate eta] (a.instantiate rho) := a.congruent eq w

-- Semantic substitution and variance range over arbitrary supported relations.
example (M : Scoped.SupportedModel S N) (v : Valuation M Q) :
    (a.bind theta).meaning M v = a.meaning M (fun i => (theta i).meaning M v) := a.meaningBind M v theta
example (M : Scoped.SupportedModel S N) (v : Valuation M Q) :
    (b.bind theta).meaning M v = b.meaning M (fun i => (theta i).meaning M v) := b.meaningBind M v theta
example (M : Scoped.SupportedModel S N) :
    a.meaning M (formulaValuation M rho) = Formula.meaning M (a.instantiate rho) := a.meaningInstantiate M rho
example (M : Scoped.SupportedModel S N) :
    b.meaning M (formulaValuation M rho) = Body.meaning M (b.instantiate rho) := b.meaningInstantiate M rho
example (M : Scoped.SupportedModel S N) (v : Valuation M P) (env : Environment M.toModel H) :
    (a.substitute sigma).interp M v env = a.interp M v (substituteEnvironment M.toModel sigma env) := a.interpSubstitution M v sigma env
example (M : Scoped.SupportedModel S N) (v : Valuation M Q) (env : Environment M.toModel G) :
    (a.bind theta).interp M v env = a.interp M (fun i => (theta i).meaning M v) env := a.interpBind M v theta env
example (M : Scoped.SupportedModel S N) (env : Environment M.toModel G) :
    a.interp M (formulaValuation M rho) env = Kernel.interp M (a.instantiate rho) env := a.interpInstantiate M rho env
example (M : Scoped.SupportedModel S N) (v v' : Valuation M P) (signs : Directions P)
    (ok : a.checkVariance signs true = true) (h : SemanticDirected M signs v v') :
    forall env r, a.interp M v env r -> a.interp M v' env r := a.semanticVariance M signs ok h
example (M : Scoped.SupportedModel S N) (v : Valuation M P) (d : Definition S N P K K) :
    (d.operator M v).toFun (d.least M v) = d.least M v := d.leastFixed M v
example (M : Scoped.SupportedModel S N) (v : Valuation M P) (d : Definition S N P K K) :
    M.action.RelationMonotone (M.toModel.envSpace K) (d.operator M v) := d.operatorMonotone M v

-- Substitution certificates compose, including two polarity reversals.
example (signs : Directions P) (positive : Bool) :
    (a.substitute sigma).checkVariance signs positive = a.checkVariance signs positive := a.varianceSubstitution sigma signs positive
example (signs : Directions P) (positive : Bool) :
    (b.substitute sigma).checkVariance signs positive = b.checkVariance signs positive := b.varianceSubstitution sigma signs positive
example (sourceSigns : Directions P) (targetSigns : Directions Q) (positive : Bool)
    (steps : forall {J} (i : Slot P J), (theta i).checkVariance targetSigns (sourceSigns i) = true)
    (ok : a.checkVariance sourceSigns positive = true) :
    (a.bind theta).checkVariance targetSigns positive = true := a.varianceBind theta sourceSigns targetSigns positive steps ok
example (sourceSigns : Directions P) (targetSigns : Directions Q) (positive : Bool)
    (steps : forall {J} (i : Slot P J), (theta i).checkVariance targetSigns (sourceSigns i) = true)
    (ok : b.checkVariance sourceSigns positive = true) :
    (b.bind theta).checkVariance targetSigns positive = true := b.varianceBind theta sourceSigns targetSigns positive steps ok
example : ((negativeTemplate : Template S N [K] K).bind
    (fun i => match i with | .here => negativeTemplate | .there j => nomatch j)).checkVariance (fun _ => true) true = true := rfl
example : ((listTemplate : Template S N [K] K).bind
    (fun i => match i with | .here => listTemplate | .there j => nomatch j)).checkVariance (fun _ => true) true = true := rfl
example : (a.weaken (K := K)).bind (lift theta) = (a.bind theta).weaken := a.weakenBind theta
example : @Eq (Replacement S N (K :: P) (K :: P)) (lift identity) identity := liftIdentity
example : @Eq (Replacement S N (K :: P) (K :: R)) (fun i => (lift theta i).bind (lift tau))
    (lift (fun i => (theta i).bind tau)) := liftComposition theta tau
end Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Regression

namespace Logic.Nominal.Sets.FamilyRegression
variable {M : ResourceModel} (R : ResourceAction M) {n : Nat} (X : Fin n -> Space.{0})
variable (F : Map (R.families X) (R.families X))

example (p : (R.families X).Carrier) : (R.unpackFamily X).toFun ((R.packFamily X).toFun p) = p := R.unpackPack X p
example (p : (R.relations (Space.finiteSum n X)).Carrier) :
    (R.packFamily X).toFun ((R.unpackFamily X).toFun p) = p := R.packUnpack X p
example (p : (R.families X).Carrier) (h : R.FamilyPreFixed X F p) :
    R.FamilyBelow X (R.familyLeast X F) p := R.familyLeastInduction X F h
example (h : R.FamilyMonotone X F) : F.toFun (R.familyLeast X F) = R.familyLeast X F := R.familyLeastFixed X F h
example (h : R.FamilyMonotone X F) : R.FamilyPreFixed X F (R.familyLeast X F) := R.familyLeastFold X F h
example (h : R.FamilyMonotone X F) : R.FamilyBelow X (R.familyLeast X F) (F.toFun (R.familyLeast X F)) := R.familyLeastUnfold X F h
example (H : Map (R.families X) (R.families X)) (h : R.FamilyMonotone X H)
    (le : forall p, R.FamilyBelow X (F.toFun p) (H.toFun p)) :
    R.FamilyBelow X (R.familyLeast X F) (R.familyLeast X H) := R.familyLeastMonotone X F H h le
example (p : Permutation) : R.familyLeast X (Map.rename p F) = (R.families X).action.act p (R.familyLeast X F) := R.familyLeastRename X F p
example (p : (R.families (fun i : Fin 0 => nomatch i)).Carrier) :
    R.familyLeast (fun i : Fin 0 => nomatch i) (Map.identity _) = p := by funext i; nomatch i
end Logic.Nominal.Sets.FamilyRegression

namespace Logic.Nominal.Sets.BekicRegression
variable {M : ResourceModel} (R : ResourceAction M) (X Y : Space.{0})
variable (F : Map (R.binaryRelations X Y) (R.relations X)) (G : Map (R.binaryRelations X Y) (R.relations Y))
variable (mf : R.BinaryMonotone X Y F) (mg : R.BinaryMonotone X Y G)
example : R.binaryLeast X Y F G = R.bekicPair X Y F G := R.bekicDecomposition X Y F G mf mg
example : F.toFun (R.bekicPair X Y F G) = (R.bekicPair X Y F G).1 /\
    G.toFun (R.bekicPair X Y F G) = (R.bekicPair X Y F G).2 := R.bekicFixed X Y F G mf mg
example (p : (R.relations X).Carrier) (q : (R.relations Y).Carrier)
    (fp : R.RelationBelow X (F.toFun (p,q)) p) (gq : R.RelationBelow Y (G.toFun (p,q)) q) :
    R.BinaryBelow X Y (R.bekicPair X Y F G) (p,q) := R.bekicInduction X Y F G mf mg p q fp gq
example (p : (R.binaryRelations X Y).Carrier) :
    (R.familyToBinary X Y).toFun ((R.binaryToFamily X Y).toFun p) = p := R.binaryRoundTrip X Y p
example (p : (R.families (ResourceAction.binaryDomains X Y)).Carrier) :
    (R.binaryToFamily X Y).toFun ((R.familyToBinary X Y).toFun p) = p := R.binaryFamilyRoundTrip X Y p
end Logic.Nominal.Sets.BekicRegression

namespace Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Regression
open Logic.Nominal.Sets
variable {S : Signature} {N K G : List (Ty S.arity)} {P : List (List (Ty S.arity))}
variable (M : Scoped.SupportedModel S N) (F : System S N P)

example (p : Valuation M P) : @Eq (Valuation M P) ((unpackValuation M P).toFun ((packValuation M P).toFun p)) p := unpackPackValuation M p
example (p : (M.action.relations (argumentSpace M P)).Carrier) :
    (packValuation M P).toFun ((unpackValuation M P).toFun p) = p := packUnpackValuation M p
example (p : Valuation M P) (a : Template S N P G) (env : Environment M.toModel G) :
    (a.jointMeaning M).toFun (p,env) = (a.meaning M p).toFun env := a.jointAgreement M p env
example (p : Valuation M P) (a : Definition S N P K G) (env : Environment M.toModel G) (q : (predicateSpace M K).Carrier) :
    (a.jointMeaning M).toFun (p,(env,q)) = (a.meaning M p).toFun (env,q) := a.jointAgreement M p env q
example (p : Valuation M P) (a : Definition S N P K K) :
    (a.jointOperator M).toFun p = a.operator M p := a.jointOperatorAgreement M p
example (p : Valuation M P) : @Eq (Valuation M P) ((F.operator M).toFun p) (fun i => (F.body i).meaning M p) := F.operatorAgreement M p
example : Monotone M (F.operator M) := F.operatorMonotone M
example (i : Slot P K) : (F.body i).meaning M (F.meaning M) = F.meaning M i := F.equation M i
example (i : Slot P K) (env : Environment M.toModel K) (r : M.resources.pcm.Resource)
    (h : (F.body i).interp M (F.meaning M) env r) : ((F.meaning M i).toFun env).predicate.toFun r := F.fold M i env r h
example (i : Slot P K) (env : Environment M.toModel K) (r : M.resources.pcm.Resource)
    (h : ((F.meaning M i).toFun env).predicate.toFun r) : (F.body i).interp M (F.meaning M) env r := F.unfold M i env r h
example (p : Valuation M P)
    (step : forall {J} (i : Slot P J) env r, (F.body i).interp M p env r -> ((p i).toFun env).predicate.toFun r) :
    Below M (F.meaning M) p := F.induction M p step
example (H : System S N P)
    (h : forall p : Valuation M P, forall {J} (i : Slot P J) env r, (F.body i).interp M p env r -> (H.body i).interp M p env r) :
    Below M (F.meaning M) (H.meaning M) := F.meaningMonotone M H h
example (a : Formula S N K) : @Eq (Valuation M [K,K]) ((seedCycle a).meaning M) (seedValuation M a) := seedCycleExact M a
example (i : Slot [K,K] K) (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    Not ((((seedCycle (Formula.zero : Formula S N K)).meaning M i).toFun env).predicate.toFun r) := emptyCycle M i env r
example (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    Not ((((nested : System S N [K]).meaning M .here).toFun env).predicate.toFun r) := nestedEmpty M env r
example (s : Ty S.arity) (a : Formula S N []) (b : Formula S N [s]) :
    ((heterogeneous s a b).body .here).checkVariance (fun _ => true) true = true := rfl
example (s : Ty S.arity) (a : Formula S N []) (b : Formula S N [s]) :
    ((heterogeneous s a b).body (.there .here)).checkVariance (fun _ => true) true = true := rfl
example : ((nested : System S N [K]).body .here).checkVariance (fun _ => true) true = true := rfl
example : Not (((Template.lolli (.hole .here (Quantified.identitySubstitution K)) (.fixed .zero)) : Template S N [K] K).checkVariance
    (fun _ => true) true = true) := Bool.noConfusion
example (r : Logic.Nominal.Bag) :
    ((((seedCycle (token : Formula S N [])).meaning (scopedBagModel S N) .here).toFun ()).predicate.toFun r <->
      r = Logic.Nominal.Bag.single 0) := seedTokenMeaning r
example : Not ((((seedCycle (token : Formula S N [])).meaning (scopedBagModel S N) .here).toFun ()).predicate.toFun Logic.Nominal.Bag.empty) := seedTokenNotEmpty
example : Not ((scopedBagModel S N).resources.pcm.star
    ((((seedCycle (token : Formula S N [])).meaning (scopedBagModel S N) .here).toFun ()).predicate.toFun)
    ((((seedCycle (token : Formula S N [])).meaning (scopedBagModel S N) .here).toFun ()).predicate.toFun)
    (Logic.Nominal.Bag.single 0)) := seedTokenNotDuplicated

example (invariants : Assignment S N P) (proofs : Obligations .full F invariants) :
    Obligations .free F invariants := eliminateObligationCuts F invariants proofs
example (invariants : Assignment S N P) : Obligations .full F invariants <-> Obligations .free F invariants :=
  obligationsIffCutFree F invariants
example (invariants : Assignment S N P) (proofs : Obligations .full F invariants) :
    Below M (F.meaning M) (formulaValuation M invariants) := F.proofInduction invariants proofs M
example (a : Formula S N K) : Obligations .free (seedCycle a) (seedAssignment a) := seedObligations a
example (a : Formula S N K) : Below M ((seedCycle a).meaning M) (formulaValuation M (seedAssignment a)) :=
  (seedCycle a).proofInduction (seedAssignment a) (seedObligations a) M
end Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Regression
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}
variable (a : Template S N P G) (b : Definition S N P K G)
variable (rho eta : Assignment S N P) (v z : Valuation S N P)
variable (F : Family.System S N P)

-- All connectives share the candidate/substitution laws, including local mu.
example (h : Represents rho v) : Phase.EqualityCandidate (a.instantiate rho) (interpret v a) := representation a h
example (h : Represents rho v) (i : Formula S N K) (x : Phase.Predicate S N K)
    (hx : Phase.EqualityCandidate i x) :
    Phase.EqualityCandidate ((b.instantiate rho).fill i) (interpretDefinition v b x) := definitionRepresentation b h hx
example (sigma : Substitution S G H) :
    @Eq (Phase.Predicate S N H) (interpret v (a.substitute sigma)) (Phase.reindex sigma (interpret v a)) := substitution v a sigma
example (sigma : Substitution S G H) (x : Phase.Predicate S N K) :
    @Eq (Phase.Predicate S N H) (interpretDefinition v (b.substitute sigma) x)
      (Phase.reindex sigma (interpretDefinition v b x)) := definitionSubstitution v b sigma x
example (theta : Replacement S N P Q) (u : Valuation S N Q) :
    @Eq (Phase.Predicate S N G) (interpret u (a.bind theta))
      (interpret (fun i => interpret u (theta i)) a) := replacement a theta u
example (theta : Replacement S N P Q) (u : Valuation S N Q) (x : Phase.Predicate S N K) :
    @Eq (Phase.Predicate S N G) (interpretDefinition u (b.bind theta) x)
      (interpretDefinition (fun i => interpret u (theta i)) b x) := definitionReplacement b theta u x
example : @Eq (Phase.Predicate S N G) (interpret (formulaValuation rho) a)
    (Phase.interpretFormula (a.instantiate rho)) := instantiation a rho
example (x : Phase.Predicate S N K) :
    @Eq (Phase.Predicate S N G) (interpretDefinition (formulaValuation rho) b x)
      (Phase.interpretBody (b.instantiate rho) x) := definitionInstantiation b rho x
example (signs : Directions P) (ok : a.checkVariance signs true = true) (h : Directed signs v z) :
    Phase.Included (interpret v a) (interpret z a) := variance a signs ok h
example (h : a.CandidateRelated v z) : Phase.Included (interpret v a) (interpret z a) := map a h
example (h : b.CandidateRelated v z) (x y : Phase.Predicate S N K) (xy : Phase.Included x y) :
    Phase.Included (interpretDefinition v b x) (interpretDefinition z b y) := definitionMap b h xy
example (w : World S N G) (h : a.Related rho eta) :
    CutFree w [a.instantiate rho] (a.instantiate eta) := transport a h w
example (w : World S N G) (h : b.Related rho eta) (p q : Formula S N K)
    (pq : Provable (parameterWorld K) [p] q) :
    CutFree w [(b.instantiate rho).fill p] ((b.instantiate eta).fill q) := definitionTransport b h pq w

-- The least-family intersection is non-vacuous and monotone, but its general
-- unfolding theorem deliberately exposes the representation hypothesis.
example : Families.Monotone (operator F) := operatorMonotone F
example : Exists fun u => Families.Eligible u /\ Families.PreFixed (operator F) u := Families.hasPreFixed _
example : Families.PreFixed (operator F) (Families.least (operator F)) := Families.fold _ (operatorMonotone F)
example (h : Families.Eligible v) (step : Families.PreFixed (operator F) v) :
    Families.Below (Families.least (operator F)) v := Families.induction _ h step
example (image : Families.Eligible (operator F (Families.least (operator F)))) :
    Families.Below (Families.least (operator F)) (operator F (Families.least (operator F))) :=
  Families.unfoldOfRepresented _ (operatorMonotone F) image
example (i : Slot P K) : Phase.Natural (Families.least (operator F) i) := Families.natural _ i
example (i : Slot P K) : Phase.Closed (Families.least (operator F) i) := Families.closed _ i
example (i : Slot P K) : Phase.Respectful (Families.least (operator F) i) := Families.respectful _ i
example (proofs : Family.Obligations .full F rho) :
    Families.Below (Families.least (operator F)) (formulaValuation rho) := invariant F rho proofs
example (proofs : Family.Obligations .full F rho) (i : Slot P K)
    (w : World S N G) (args : Substitution S K G) (g : Context S N G)
    (h : Families.least (operator F) i w args g) :
    CutFree w g (substituteFormula args (rho i)) := reflectsInvariant F rho proofs i w args g h
example (proofs : Family.Obligations .full F rho) (i : Slot P K)
    (w : World S N G) (args : Substitution S K G) (g : Context S N G)
    (h : Families.least (operator F) i w args g) (d : Context S N K) (c : Formula S N K)
    (client : Provable (parameterWorld K) (rho i :: d) c) :
    CutFree w (g ++ substituteContext args d) (substituteFormula args c) := useInvariant F rho proofs i w args g h client
example : Represents rho (Families.least (operator F)) <-> Family.Obligations .free F rho /\ Generates F rho :=
  representedSolutionIff F rho
example (h : Represents rho (Families.least (operator F))) : Family.Obligations .free F rho := solutionObligations F rho h
example (proofs : Family.Obligations .full F rho) (gen : Generates F rho) :
    Families.Below (Families.least (operator F)) (operator F (Families.least (operator F))) := solutionUnfold F rho proofs gen
example (proofs : Family.Obligations .free F zeroAssignment) :
    Represents zeroAssignment (Families.least (operator F)) := zeroSolution F proofs

-- Concrete solutions discharge the representation hypotheses.
example (p : Formula S N K) :
    @Eq (Valuation S N [K,K]) (Families.least (operator (Family.seedCycle p)))
      (formulaValuation (Family.seedAssignment p)) := seedExact p
example (p : Formula S N K) : Represents (Family.seedAssignment p) (Families.least (operator (Family.seedCycle p))) := seedRepresents p
example (p : Formula S N K) : Families.Below (Families.least (operator (Family.seedCycle p)))
    (operator (Family.seedCycle p) (Families.least (operator (Family.seedCycle p)))) := seedUnfold p
example (p : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    Families.least (operator (Family.seedCycle p)) .here w args [substituteFormula args p] := seedIdentity p w args
example (p q : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args p, substituteFormula args q, substituteFormula args q]
      (.tensor (substituteFormula args p) (.tensor (substituteFormula args q) (substituteFormula args q))) := seedUseTwice p q w args
example (p q : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args p, substituteFormula args q]
      (.tensor (substituteFormula args p) (substituteFormula args q)) := seedUseWithCut p q w args
example (p : Formula S N K) : Family.Obligations .full (Family.seedCycle p) (Family.seedAssignment p) := seedObligationsWithCut p
example (p : Formula S N K) (w : World S N G) (args : Substitution S K G) (g : Context S N G)
    (h : Families.least (operator (Family.seedCycle p)) .here w args g) :
    CutFree w g (substituteFormula args p) := seedReflectWithCut p w args g h
example : Family.Obligations .free (Family.nested : Family.System S N [K]) zeroAssignment := nestedZeroObligations
example : Represents (zeroAssignment : Assignment S N [K]) (Families.least (operator Family.nested)) := nestedRepresents
example : Families.Below (Families.least (operator (Family.nested : Family.System S N [K])))
    (operator Family.nested (Families.least (operator Family.nested))) := nestedUnfold

-- Impossible resource transformations stay impossible in the candidates.
example (hist : Scoped.History S N G) : Not
    (Families.least (operator (Family.seedCycle (Formula.one : Formula S N G))) .here
      (World.base hist) (identitySubstitution G) [token]) := noCandidateDiscard hist
example (hist : Scoped.History S N G) : Not
    (Families.least (operator (Family.seedCycle (Formula.tensor token token : Formula S N G))) .here
      (World.base hist) (identitySubstitution G) [token]) := noCandidateDuplication hist
example (hist : Scoped.History S N G) (args : Substitution S K G) : Not
    (Families.least (operator (Family.nested : Family.System S N [K])) .here (World.base hist) args []) := nestedNotEmpty hist args
example : Family.Obligations .free (Family.seedCycle (Formula.zero : Formula S N K)) (Family.seedAssignment .one) /\
    Not (Generates (Family.seedCycle (Formula.zero : Formula S N K)) (Family.seedAssignment .one)) := upperInvariantInsufficient
end Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Regression
open Equational
open Kernel.Predicate (Slot)
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}
variable (b : Family S N P) (i : Slot P K) (w : World S N G) (args : Substitution S K G)

-- Actual object fold/induction rules, exact contexts and family-wide candidates.
example : CutFree w [substituteFormula args ((b i).fill (definition b))] (.mu b i args) := fold b i w args
example : CutFree w [.mu b i args] (substituteFormula args ((b i).fill (definition b))) := unfold b i w args
example (inv : Assignment S N P) (step : forall {J} (j : Slot P J), CutFree (parameterWorld J) [(b j).fill inv] (inv j)) :
    CutFree w [.mu b i args] (substituteFormula args (inv i)) := induction b i w args step
example (args' : Substitution S K G) (eq : SubstitutionsEqual w args args') :
    CutFree w [.mu b i args] (.mu b i args') := muEquality w b i args args' eq
example (sigma : Substitution S G H) :
    substituteFormula sigma (.mu b i args) = .mu b i (Quantified.composeSubstitution args sigma) := rfl
example : substituteFormula args (definition b i) = .mu b i args := definitionInstance b i args
example (a : Body S N P G) (sigma : Substitution S G H) (inv : Assignment S N P) :
    (a.substitute sigma).fill inv = substituteFormula sigma (a.fill inv) := a.fillSubstitution sigma inv
example (a : Body S N P G) (replacement : {J : List (Ty S.arity)} -> Slot P J -> Body S N Q J)
    (inv : Assignment S N Q) : (a.bind replacement).fill inv = a.fill (fun j => (replacement j).fill inv) := a.fillBind replacement inv
example (inv : Assignment S N P) (v : Phase.Valuation S N P) (h : Phase.Represents inv v) (a : Body S N P G) :
    Phase.EqualityCandidate (a.fill inv) (Phase.interpretBody a v) := Phase.bodyCandidate a h
example : Phase.Represents (definition b) (Phase.least (Phase.interpretFamily b)) := Phase.familyCandidate b
example : Phase.Below (Phase.least (Phase.interpretFamily b))
    (Phase.interpretFamily b (Phase.least (Phase.interpretFamily b))) := Phase.familyUnfold b
example : @Eq (Phase.Valuation S N P) (Phase.interpretFamily b (Phase.least (Phase.interpretFamily b)))
    (Phase.least (Phase.interpretFamily b)) := Phase.familyFixed b
example : Phase.EqualityCandidate (.mu b i args) (Phase.interpretFormula (.mu b i args)) := Phase.formulaCandidate _
example (x : Phase.Valuation S N P) (h : Phase.Eligible x) (pre : Phase.PreFixed (Phase.interpretFamily b) x) :
    Phase.Below (Phase.least (Phase.interpretFamily b)) x := Phase.leastInduction _ h pre
example (g : Context S N G) (c : Formula S N G) (p : Provable w g c) : CutFree w g c := cutElimination p
example (g d : Context S N G) (a c : Formula S N G) (p : CutFree w g a) (q : CutFree w (a :: d) c) :
    CutFree w (g ++ d) c := cutAdmissible p q
example (g : Context S N G) (c : Formula S N G) : Provable w g c <-> CutFree w g c := provableIffCutFree
example (g : Context S N G) (c : Formula S N G) (p : Provable w g c) (v : World S N H)
    (sigma : Substitution S G H) (legal : Admissible w v sigma) :
    Provable v (substituteContext sigma g) (substituteFormula sigma c) := substituteWith p sigma legal
example (g : Context S N G) (c : Formula S N G) (p : Provable w g c) : Valid w g c := soundness p
example (M : Scoped.SupportedModel S N) :
    @Eq (ResourceValuation M P) ((familyOperator M b).toFun (familyLeast M b)) (familyLeast M b) := familyLeastFixed M b
example (M : Scoped.SupportedModel S N) (inv : ResourceValuation M P)
    (step : forall {J} (j : Slot P J) env r,
      Body.evaluate M (fun j env => ((inv j).toFun env).predicate.toFun) (b j) env r -> ((inv j).toFun env).predicate.toFun r) :
    Kernel.Predicate.Family.Below M (familyLeast M b) inv := familyLeastInduction M b inv step

-- Migration from the previous kernel preserves proof mode and substitution.
example (a : Kernel.Formula S N G) (sigma : Substitution S G H) :
    Single.embed (Kernel.substituteFormula sigma a) = substituteFormula sigma (Single.embed a) := Single.embedSubstitution a sigma
example (a : Kernel.Body S N K G) (inv : Kernel.Formula S N K) :
    Single.embed (a.fill inv) = (Single.embedBody a).fill (Single.singleAssignment (Single.embed inv)) := Single.embedFill a inv
example (g : Kernel.Context S N G) (c : Kernel.Formula S N G) (p : Kernel.CutFree w g c) :
    CutFree w (Single.embedContext g) (Single.embed c) := Single.embedDerivation p
example (g : Kernel.Context S N G) (c : Kernel.Formula S N G) (p : Kernel.Provable w g c) :
    Provable w (Single.embedContext g) (Single.embed c) := Single.embedDerivation p
example (g : Scoped.Context S N G) (c : Scoped.Formula S N G) :
    Provable w (embedContext g) (embed c) <-> Equational.Provable w g c := coreConservative

-- Cross-component construction, induction and use with repeated resources.
example (a : Formula S N K) : CutFree w [substituteFormula args a] (.mu (seedCycle a) .here args) := seedFirst a w args
example (a : Formula S N K) : CutFree w [substituteFormula args a] (.mu (seedCycle a) (.there .here) args) := seedSecond a w args
example (a : Formula S N K) (j : Slot [K,K] K) :
    CutFree w [.mu (seedCycle a) j args] (substituteFormula args a) := seedEliminate a w args j
example (a c : Formula S N K) :
    CutFree w [substituteFormula args a, substituteFormula args c, substituteFormula args c]
      (.tensor (substituteFormula args a) (.tensor (substituteFormula args c) (substituteFormula args c))) := seedUse a c w args
example (a c : Formula S N K) :
    CutFree w [substituteFormula args c, substituteFormula args a, substituteFormula args c]
      (.tensor (substituteFormula args a) (.tensor (substituteFormula args c) (substituteFormula args c))) :=
  .exchange (.swap _ _ _) (seedUse a c w args)
example (j : Slot [K,K] K) : CutFree w [.mu (seedCycle (.zero : Formula S N K)) j args] .zero := emptyCycle w args j
example (hist : Scoped.History S N G) (j : Slot [K,K] K) :
    Not (Provable (World.base hist) [] (.mu (seedCycle (.zero : Formula S N K)) j args)) := noEmptyCycle hist args j
example (a : Formula S N K) (n : Nat) :
    CutFree w (pairs (substituteFormula args a) n) (.mu (parity a) .here args) := (parityBuild a w args n).left
example (a : Formula S N K) (n : Nat) :
    CutFree w (substituteFormula args a :: pairs (substituteFormula args a) n) (.mu (parity a) (.there .here) args) :=
  (parityBuild a w args n).right
example (a : Formula S N G) (n : Nat) : (pairs a n).length = 2 * n := pairsLength a n
example (a : Formula S N K) : CutFree w [substituteFormula args a, substituteFormula args a]
    (.mu (parity a) .here args) := (parityBuild a w args 1).left
example (s : Ty S.arity) (test : Formula S N [s]) (actual : Substitution S [s] G) :
    CutFree w [substituteFormula actual test] (.mu (heterogeneous s test) (.there .here) actual) := heterogeneousStep s test w actual
example : CutFree w [.mu (seedCycle (definition b i)) (.there .here) args] (.mu b i args) := nestedSeed b i w args
example (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree w [.mu (genericLoop s allowed) .here args] .zero := genericLoopEmpty w s allowed args
example (s : Ty S.arity) : CutFree w [.mu (existentialLoop s) .here args] .zero := existentialLoopEmpty w s args

-- A single component's valid step cannot replace all simultaneous obligations.
example : CutFree w [] (.mu (reachUnit : Family S N [K,K]) .here args) := reachUnitBuild w args
example : CutFree (parameterWorld K) [((reachUnit : Family S N [K,K]) .here).fill zeroInvariant] .zero := reachUnitFirstStep
example : Not (forall {J} (j : Slot [K,K] J), CutFree (parameterWorld J)
    [((reachUnit : Family S N [K,K]) j).fill zeroInvariant] (zeroInvariant j)) := reachUnitMissingStep
example (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [.mu (reachUnit : Family S N [K,K]) .here args] .zero) := reachUnitNotZero hist args
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [] (.zero : Formula S N G)) := consistency hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] .one) := noDiscard hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] (.tensor token token)) := noDuplication hist
example (n : Nat) : Not (Provable (S := S) (N := N) (World.base .empty)
    [embed (Equational.embedPropositional (.conj .one (.atom n)))]
    (embed (Equational.embedPropositional (.bang (.atom n))))) := noBangFromWith n
example : Not (forall {J} (hist : Scoped.History S N J) (g : Context S N J) (c : Formula S N J),
    Valid (World.base hist) g c -> Provable (World.base hist) g c) := supportedResourceIncomplete
end Logic.HigherOrder.Nominal.Inductive.Mutual.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Regression
open Equational
open Kernel.Predicate (Slot)
variable {S : Signature} {N K G H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}
variable (b : Family S N (P ++ Q)) (i : Assignment S N P) (j : Assignment S N Q)
variable (w : World S N G) (args : Substitution S K G)

-- Capture is typed, substitutes arguments, and commutes with term binders.
example (a : Body S N (P ++ Q) K) : (a.bind (capture i)).fill j = a.fill (Slots.join i j) := fillCapture a i j
example (a : Body S N (P ++ Q) G) (sigma : Substitution S G H) :
    (a.bind (capture i)).substitute sigma = (a.substitute sigma).bind (capture i) := substituteCapture a i sigma
example (k : Slot P K) : Slots.join i j (Slots.left Q k) = i k := Slots.joinLeft i j k
example (k : Slot Q K) : Slots.join i j (Slots.right P k) = j k := Slots.joinRight i j k
example : @Eq (Assignment S N (P ++ Q)) (Slots.join (outer b) (jointInner b)) (definition b) := joinDefinition b
example : Not (Slots.left [K] (.here : Slot [K] K) = Slots.right [K] (.here : Slot [K] K)) := by
  intro h
  cases h
example (s : Ty S.arity) (a : Body S N (P ++ Q) (s :: G)) :
    ((Body.all s a).bind (capture i)).fill j =
      (Body.all s a).fill (Slots.join i j) := fillCapture _ i j
example (s : Ty S.arity) (allowed : List.Mem s N) (a : Body S N (P ++ Q) (s :: G)) :
    ((Body.nabla s allowed a).bind (capture i)).fill j =
      (Body.nabla s allowed a).fill (Slots.join i j) := fillCapture _ i j
example (s : Ty S.arity) (a : Body S N (P ++ Q) (s :: G)) :
    ((Body.ex s a).bind (capture i)).fill j = (Body.ex s a).fill (Slots.join i j) := fillCapture _ i j

-- Both Bekic directions are actual cut-free derivations.
example : Entails (inner b (outer b)) (jointInner b) := innerToJoint b
example : Entails (jointInner b) (inner b (outer b)) := jointToInner b
example (i' : Assignment S N P) (h : Entails i i') : Entails (inner b i) (inner b i') := innerMonotone b h
example (k : Slot P K) : CutFree w
    [substituteFormula args ((b (Slots.left Q k)).fill (Slots.join (outer b) (inner b (outer b))))]
    (substituteFormula args (outer b k)) := outerFoldAt b k w args
example (k : Slot P K) : CutFree w [substituteFormula args (outer b k)]
    (substituteFormula args ((b (Slots.left Q k)).fill (Slots.join (outer b) (inner b (outer b))))) := outerUnfoldAt b k w args
example (k : Slot Q K) : CutFree w [substituteFormula args (inner b (outer b) k)]
    (substituteFormula args (jointInner b k)) := innerToJointAt b k w args
example (k : Slot Q K) : CutFree w [substituteFormula args (jointInner b k)]
    (substituteFormula args (inner b (outer b) k)) := jointToInnerAt b k w args
example (steps : forall {J} (k : Slot P J), CutFree (parameterWorld J)
    [(b (Slots.left Q k)).fill (Slots.join i (inner b i))] (i k)) : Entails (outer b) i := outerInduction b i steps
example (k : Slot P K) (args' : Substitution S K G) (eq : SubstitutionsEqual w args args')
    (steps : forall {J} (j : Slot P J), Provable (parameterWorld J)
      [(b (Slots.left Q j)).fill (Slots.join i (inner b i))] (i j))
    (d : Context S N G) (c : Formula S N G) (client : Provable w (substituteFormula args' (i k) :: d) c) :
    CutFree w (substituteFormula args (outer b k) :: d) c := outerEliminate b i k steps eq client

-- Arbitrarily many blocks, empty groups, and regrouping are covered.
example (h : Hierarchy (P ++ Q)) : Entails (solve h b) (definition b) := solveToJoint h b
example (h : Hierarchy (P ++ Q)) : Entails (definition b) (solve h b) := jointToSolve h b
example (h k : Hierarchy (P ++ Q)) : Entails (solve h b) (solve k b) := regroup h k b
example (h : Hierarchy Q) (k : Slot P K) : CutFree (parameterWorld K)
    [(b (Slots.left Q k)).fill (Slots.join (outer b) (solve h (innerFamily b (outer b))))] (outer b k) := hierarchyFold h b k
example (h : Hierarchy Q) (k : Slot P K) : CutFree (parameterWorld K) [outer b k]
    ((b (Slots.left Q k)).fill (Slots.join (outer b) (solve h (innerFamily b (outer b))))) := hierarchyUnfold h b k
example (h : Hierarchy Q) (steps : forall {J} (k : Slot P J), CutFree (parameterWorld J)
    [(b (Slots.left Q k)).fill (Slots.join i (solve h (innerFamily b i)))] (i k)) :
    Entails (outer b) i := hierarchyInduction h b i steps
example (a : Family S N []) : Entails (solve (.block [] .nil) a) (definition a) := solveToJoint _ a
example (a : Family S N P) (h : Hierarchy P) : Entails (solve (.block [] h) a) (solve h a) := regroup _ _ a

-- Resource semantics quantifies over arbitrary supported valuations.
example (M : Scoped.SupportedModel S N) : @Eq (ResourceValuation M P)
    (assignmentMeaning M (outer b)) (Kernel.Predicate.Family.least M (Resource.outerOperator M (familyOperator M b))) := outerMeaning M b
example (M : Scoped.SupportedModel S N) : @Eq (ResourceValuation M Q)
    (assignmentMeaning M (inner b i)) ((Resource.innerMap M (familyOperator M b)).toFun (assignmentMeaning M i)) := innerMeaning M b i
example (M : Scoped.SupportedModel S N) : @Eq (ResourceValuation M Q)
    (assignmentMeaning M (jointInner b)) (assignmentMeaning M (inner b (outer b))) := jointInnerMeaning M b
example (M : Scoped.SupportedModel S N) (h : Hierarchy (P ++ Q)) :
    @Eq (ResourceValuation M (P ++ Q)) (assignmentMeaning M (solve h b)) (familyLeast M b) := solveMeaning M h b
example (M : Scoped.SupportedModel S N) (h k : Hierarchy (P ++ Q)) :
    @Eq (ResourceValuation M (P ++ Q)) (assignmentMeaning M (solve h b)) (assignmentMeaning M (solve k b)) := regroupMeaning M h k b
example (M : Scoped.SupportedModel S N) (a : Body S N (P ++ Q) K) (q : ResourceValuation M Q) (env : Environment M.toModel K) :
    Body.evaluate M (fun j env => ((q j).toFun env).predicate.toFun) (a.bind (capture i)) env =
    Body.evaluate M (fun j env => ((Slots.join (assignmentMeaning M i) q j).toFun env).predicate.toFun) a env := captureEvaluation M a i q env
example (M : Scoped.SupportedModel S N) : @Eq (ResourceValuation M (P ++ Q))
    (familyLeast M b) (Resource.nestedLeast M (familyOperator M b)) := Resource.decomposition M _ (familyOperatorMonotone M b)

-- Three dependent levels and an inner definition with its own recursive call.
example (a : Formula S N K) : CutFree w [substituteFormula args a]
    (substituteFormula args (solve (threeBlocks K) (triple a) (.there (.there .here)))) := tripleNestedBuild a _ w args _
example (a : Formula S N K) : CutFree w
    [substituteFormula args (solve (threeBlocks K) (triple a) (.there (.there .here)))] (substituteFormula args a) := tripleNestedEliminate a _ w args _
example (a c : Formula S N K) : CutFree w
    [substituteFormula args a, substituteFormula args c, substituteFormula args c]
    (.tensor (substituteFormula args a) (.tensor (substituteFormula args c) (substituteFormula args c))) := tripleUse a c w args
example (a c : Formula S N K) : CutFree w
    [substituteFormula args c, substituteFormula args a, substituteFormula args c]
    (.tensor (substituteFormula args a) (.tensor (substituteFormula args c) (substituteFormula args c))) := .exchange (.swap _ _ _) (tripleUse a c w args)
example (a : Formula S N K) (n : Nat) : CutFree w (chain (substituteFormula args a) n)
    (substituteFormula args (inner (P := [K]) (Q := [K]) (recursiveInner a) (outer (P := [K]) (Q := [K]) (recursiveInner a)) .here)) := recursiveNestedBuild a w args n
example (a : Formula S N G) (n : Nat) : (chain a n).length = n := chainLength a n
example (s : Ty S.arity) (a : Formula S N [s]) (actual : Substitution S [s] G) : CutFree w
    [substituteFormula actual a]
    (substituteFormula actual (solve (.block [[]] (.block [[s]] .nil)) (heterogeneous s a) (.there .here))) := by
  have h := instantiateProof (jointToSolve (.block [[]] (.block [[s]] .nil)) (heterogeneous s a) (.there .here)) w actual
  exact compose (heterogeneousStep s a w actual) h

-- Nested definitions do not license weakening, contraction, or unseeded cycles.
example (hist : Scoped.History S N G) : Not (Provable (World.base hist)
    [solve (threeBlocks G) (triple token) (.there (.there .here))] .one) := tripleNoDiscard hist _ _
example (hist : Scoped.History S N G) : Not (Provable (World.base hist)
    [solve (threeBlocks G) (triple token) (.there (.there .here))]
    (.tensor (solve (threeBlocks G) (triple token) (.there (.there .here)))
      (solve (threeBlocks G) (triple token) (.there (.there .here))))) := tripleNoDuplication hist _ _
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) []
    (substituteFormula args (solve (threeBlocks K) (triple .zero) (.there (.there .here))))) := tripleEmpty hist _ args _
end Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Template.Regression
open Equational
open Kernel.Predicate (Slot)
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}
variable (rho eta : Assignment S N P) (w : World S N G)

example (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    instantiate rho (a.substitute sigma) = substituteFormula sigma (instantiate rho a) := instantiateSubstitution a rho sigma
example (b : Kernel.Predicate.Definition S N P K G) (sigma : Substitution S G H) :
    instantiateBody rho (b.substitute sigma) = (instantiateBody rho b).substitute sigma := instantiateBodySubstitution b rho sigma
example (a : Kernel.Predicate.Template S N P G) (theta : Kernel.Predicate.Replacement S N P Q) (q : Assignment S N Q) :
    instantiate q (a.bind theta) = instantiate (fun i => instantiate q (theta i)) a := instantiateBind a theta q
example (b : Kernel.Predicate.Definition S N P K G) (theta : Kernel.Predicate.Replacement S N P Q) (q : Assignment S N Q) :
    instantiateBody q (b.bind theta) = instantiateBody (fun i => instantiate q (theta i)) b := instantiateBodyBind b theta q
example (a : Kernel.Predicate.Template S N P G) (old : Kernel.Predicate.Assignment S N P) :
    instantiate (fun i => Single.embed (old i)) a = Single.embed (a.instantiate old) := instantiateEmbed a old
example (b : Kernel.Predicate.Definition S N P K G) (old : Kernel.Predicate.Assignment S N P) :
    instantiateBody (fun i => Single.embed (old i)) b = Single.embedBody (b.instantiate old) := instantiateBodyEmbed b old

-- Arbitrary simultaneous/nested invariants, including negative occurrences.
example (a : Kernel.Predicate.Template S N P G) (related : Related a rho eta) :
    CutFree w [instantiate rho a] (instantiate eta a) := mapProof a related w
example (b : Kernel.Predicate.Definition S N P K G) (related : BodyRelated b rho eta)
    (x y : Formula S N K) (xy : CutFree (parameterWorld K) [x] y) :
    CutFree w [(instantiateBody rho b).fill (Single.singleAssignment x)]
      ((instantiateBody eta b).fill (Single.singleAssignment y)) := bodyMapProof b related xy w
example (a : Kernel.Predicate.Template S N P G) (signs : Kernel.Predicate.Directions P)
    (checked : a.checkVariance signs true = true) (h : Directed signs rho eta) :
    CutFree w [instantiate rho a] (instantiate eta a) := varianceMap a signs checked h w
example (a : Kernel.Predicate.Template S N P G) (checked : a.checkVariance (fun _ => true) true = true)
    (h : Nested.Entails rho eta) : CutFree w [instantiate rho a] (instantiate eta a) := positiveMap a checked h w
example (a : Kernel.Predicate.Template S N P G) (forward : Nested.Entails rho eta) (backward : Nested.Entails eta rho) :
    CutFree w [instantiate rho a] (instantiate eta a) /\ CutFree w [instantiate eta a] (instantiate rho a) := congruent a forward backward w
example (a : Kernel.Predicate.Template S N P G) (related : Related a rho eta) (g d : Context S N G)
    (c : Formula S N G) (producer : Provable w g (instantiate rho a))
    (client : Provable w (instantiate eta a :: d) c) : CutFree w (g ++ d) c := applyTemplate a related producer client
example (a : Kernel.Predicate.Template S N P G) (h k : Nested.Hierarchy P) (b : Family S N P) :
    CutFree w [instantiate (Nested.solve h b) a] (instantiate (Nested.solve k b) a) :=
  (congruent a (Nested.regroup h k b) (Nested.regroup k h b) w).left
example (a : Kernel.Predicate.Template S N P G) (b : Family S N P) (h : Nested.Hierarchy P) :
    CutFree w [instantiate (definition b) a] (instantiate (Nested.solve h b) a) :=
  (congruent a (Nested.jointToSolve h b) (Nested.solveToJoint h b) w).left

-- Concrete variance tests distinguish monotonicity from arbitrary replacement.
example : (Kernel.Predicate.Template.lolli
    (.hole (.here : Slot [K] K) (identitySubstitution K)) (.fixed (.zero : Kernel.Formula S N K))).checkVariance
      (fun _ => true) true = false := rfl
example : (Kernel.Predicate.Template.lolli
    (.lolli (.hole (.here : Slot [K] K) (identitySubstitution K)) (.fixed (.zero : Kernel.Formula S N K))) (.fixed .zero)).checkVariance
      (fun _ => true) true = true := rfl
example (x y : Formula S N G) (xy : CutFree (parameterWorld G) [x] y) :
    CutFree w [.lolli y .zero] (.lolli x .zero) := by
  have h : Related (Kernel.Predicate.Template.lolli
      (.hole (.here : Slot [G] G) (identitySubstitution G)) (.fixed .zero))
      (Single.singleAssignment y) (Single.singleAssignment x) := .intro xy True.intro
  have hx : Single.singleAssignment x .here = x := rfl
  have hy : Single.singleAssignment y .here = y := rfl
  simpa only [instantiate, substituteFormulaIdentity, Single.embed, hx, hy] using mapProof _ h w
example (x y : Formula S N G) (xy : CutFree (parameterWorld G) [x] y) :
    CutFree w [.lolli (.lolli x .zero) .zero] (.lolli (.lolli y .zero) .zero) := by
  have h : Related (Kernel.Predicate.Template.lolli
      (.lolli (.hole (.here : Slot [G] G) (identitySubstitution G)) (.fixed .zero)) (.fixed .zero))
      (Single.singleAssignment x) (Single.singleAssignment y) := .intro (.intro xy True.intro) True.intro
  have hx : Single.singleAssignment x .here = x := rfl
  have hy : Single.singleAssignment y .here = y := rfl
  simpa only [instantiate, substituteFormulaIdentity, Single.embed, hx, hy] using mapProof _ h w

-- Compatibility holds for every supported model and local least fixed point.
example (M : Scoped.SupportedModel S N) (a : Kernel.Formula S N G) (env : Environment M.toModel G) :
    interp M (Single.embed a) env = Kernel.interp M a env := embedInterp M a env
example (M : Scoped.SupportedModel S N) (a : Kernel.Predicate.Template S N P G) (env : Environment M.toModel G) :
    interp M (instantiate rho a) env = a.interp M (Nested.assignmentMeaning M rho) env := instantiateInterp M a rho env
example (M : Scoped.SupportedModel S N) (b : Kernel.Predicate.Definition S N P K G)
    (v : ResourceValuation M [K]) (env : Environment M.toModel G) :
    Body.evaluate M (fun j env => ((v j).toFun env).predicate.toFun) (instantiateBody rho b) env =
      Kernel.Predicate.Definition.evaluate M (Nested.assignmentMeaning M rho)
        (fun env => ((v .here).toFun env).predicate.toFun) b env := instantiateBodyEvaluation M b rho v env
example (M : Scoped.SupportedModel S N) (a : Kernel.Predicate.Template S N P G) (signs : Kernel.Predicate.Directions P)
    (checked : a.checkVariance signs true = true)
    (related : Kernel.Predicate.SemanticDirected M signs (Nested.assignmentMeaning M rho) (Nested.assignmentMeaning M eta)) :
    forall env r, interp M (instantiate rho a) env r -> interp M (instantiate eta a) env r := semanticVariance M a signs checked related

-- A local fixed point takes the newly available nested formulas as parameters.
example (a : Formula S N K) (args : Substitution S K G) :
    CutFree w
      [instantiate (Nested.solve (Nested.threeBlocks K) (Nested.triple a))
        (Kernel.Predicate.Template.mu (.plus (.fixed (.hole (.there (.there .here)) (identitySubstitution K))) (.recur (identitySubstitution K))) args)]
      (instantiate (definition (Nested.triple a))
        (Kernel.Predicate.Template.mu (.plus (.fixed (.hole (.there (.there .here)) (identitySubstitution K))) (.recur (identitySubstitution K))) args)) :=
  (congruent _ (Nested.solveToJoint _ _) (Nested.jointToSolve _ _) w).left
example (hist : Scoped.History S N G) : Not (Provable (World.base hist)
    [instantiate (Nested.solve (Nested.threeBlocks G) (Nested.triple token))
      (.hole (.there (.there .here)) (identitySubstitution G))] .one) := by
  simpa only [instantiate, substituteFormulaIdentity] using
    Nested.tripleNoDiscard hist (Nested.threeBlocks G) (.there (.there .here))
end Logic.HigherOrder.Nominal.Inductive.Mutual.Template.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Regression
open Equational
open Kernel.Predicate (Slot)
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K J G H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

-- Direct compilation is total as an Option and exact on every success.
example (a : Kernel.Predicate.Template S N P G) (b : Body S N P G) (ok : compile a = some b)
    (rho : Assignment S N P) : b.fill rho = Template.instantiate rho a := compileCorrect ok rho
example (a : Kernel.Predicate.Template S N P G) : compile a = none <-> accepted a = false := compileNone a
example (a : Kernel.Predicate.Template S N P G) (ok : accepted a = true) :
    a.checkVariance (fun _ => true) true = true := acceptedPositive a ok
example (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    compile (a.substitute sigma) = (compile a).map (Body.substitute sigma) := compileSubstitution a sigma
example (a : Kernel.Predicate.Template S N P G) (ok : closed a = true) (theta : Kernel.Predicate.Replacement S N P P) :
    a.bind theta = a := closedBind a ok theta
example (a : Kernel.Predicate.Template S N P G) (ok : accepted a = true)
    (M : Scoped.SupportedModel S N) (rho : ResourceValuation M P) (env : Environment M.toModel G) :
    Body.evaluate M (fun i e => ((rho i).toFun e).predicate.toFun) (lower a ok) env = a.interp M rho env :=
  lowerEvaluation M a ok rho env
example (f : Kernel.Predicate.Family.System S N P) (b : Family S N P) (ok : compileFamily f = some (@b))
    (M : Scoped.SupportedModel S N) : @Eq (ResourceValuation M P) (familyLeast M b) (f.meaning M) :=
  compileFamilyMeaning M f b ok

-- A positive variance test alone does not certify direct representability.
example : (doubleNegative : Kernel.Predicate.Template S N [K] K).checkVariance (fun _ => true) true = true := doubleNegativePositive
example : compile (doubleNegative : Kernel.Predicate.Template S N [K] K) = none := doubleNegativeRejected
example : Not (exists b : Body S N [K] K, forall rho : Assignment S N [K],
    b.fill rho = Template.instantiate rho doubleNegative) := noExactDoubleNegative
example : accepted ((unsupportedTail : Kernel.Predicate.Family.System S N [K,K]).body .here) = true := unsupportedTailSelected
example : compileFamily (unsupportedTail : Kernel.Predicate.Family.System S N [K,K]) = none := unsupportedTailRejected
example : compileFamily (Kernel.Predicate.Family.nested : Kernel.Predicate.Family.System S N [K]) = none := capturedLocalRejected
example (a : Kernel.Formula S N K) :
    compileFamily (Kernel.Predicate.Family.seedCycle a) = some (@seedCycle S N K (Single.embed a)) := seedCompiled a
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)]
      (.mu (lowerFamily (Kernel.Predicate.Family.seedCycle a) (seedAccepted a)) (.there .here) args) := seedConstruct a w args

-- Ordinary and nominal binders retain typed environments and support tests.
example (s : Ty S.arity) (allowed : List.Mem s N) :
    accepted (Kernel.Predicate.Template.nabla s allowed
      (.all s (.ex s (.bang (.hole (.here : Slot [(s :: s :: s :: G)] (s :: s :: s :: G))
        (identitySubstitution (s :: s :: s :: G))))))) = true := rfl
example (a : Kernel.Formula S N G) : accepted
    (Kernel.Predicate.Template.lolli (.fixed a) (.hole (.here : Slot [G] G) (identitySubstitution G))) = true := rfl
example : accepted (Kernel.Predicate.Template.lolli
    (.hole (.here : Slot [G] G) (identitySubstitution G)) (.fixed (.one : Kernel.Formula S N G))) = false := rfl
example : accepted (Kernel.Predicate.Template.mu
    (.plus (.fixed (.fixed (.one : Kernel.Formula S N K))) (.recur (identitySubstitution K)))
    (identitySubstitution K) : Kernel.Predicate.Template S N P K) = true := rfl

-- Supplied predicates stay parameters; they are not solved as least cycles.
example (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (n : Nat) :
    CutFree w (Nested.chain (substituteFormula args a) n) (.mu (listFamily a) .here args) := listBuild a w args n
example (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [] (.mu (listFamily a) .here args) := listNil a w args
example (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a, .mu (listFamily a) .here args] (.mu (listFamily a) .here args) := listCons a w args
example (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (n : Nat) :
    CutFree w (Nested.chain (substituteFormula args (Nested.solve (Nested.threeBlocks K) (Nested.triple a) (.there (.there .here)))) n)
      (.mu (listFamily (Nested.solve (Nested.threeBlocks K) (Nested.triple a) (.there (.there .here)))) .here args) := nestedListBuild a w args n
example (w : World S N G) (args : Substitution S K G) :
    CutFree w [] (.mu (identityFamily (.one : Formula S N K)) .here args) := identityUnitBuild w args
example (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [.mu (identityFamily token) .here (identitySubstitution G)] .one) := identityNoDiscard hist
example (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [.mu (identityFamily token) .here (identitySubstitution G)]
      (.tensor (.mu (identityFamily token) .here (identitySubstitution G)) (.mu (identityFamily token) .here (identitySubstitution G)))) := identityNoDuplication hist
example (src : Parameterized.Source S N Q P) (ok : Parameterized.check src = true)
    {a b : Assignment S N Q} (ab : Nested.Entails a b) :
    Nested.Entails (definition (Parameterized.family src ok a)) (definition (Parameterized.family src ok b)) :=
  Parameterized.parameterMonotone src ok ab
example (src : Parameterized.Source S N Q P) (ok : Parameterized.check src = true) (params : Assignment S N Q)
    (M : Scoped.SupportedModel S N) : @Eq (ResourceValuation M P) (familyLeast M (Parameterized.family src ok params))
      (Parameterized.meaning M src ok (Nested.assignmentMeaning M params)) := Parameterized.familyMeaning M src ok params

-- Captured local recursion is lifted to a joint family by a separate pass.
example (b : Kernel.Predicate.Definition S N [K] J J) (h : NestedRoot.acceptedBody b = true)
    (args : Substitution S J K) :
    CutFree (parameterWorld K)
      [Template.instantiate (Nested.outer (P := [K]) (Q := [J]) (NestedRoot.joint b h args)) (.mu b args)]
      (NestedRoot.result b h args) := NestedRoot.sourceFold b h args
example (b : Kernel.Predicate.Definition S N [K] J J) (h : NestedRoot.acceptedBody b = true)
    (args : Substitution S J K) :
    CutFree (parameterWorld K) [NestedRoot.result b h args]
      (Template.instantiate (Nested.outer (P := [K]) (Q := [J]) (NestedRoot.joint b h args)) (.mu b args)) := NestedRoot.sourceUnfold b h args
example (b : Kernel.Predicate.Definition S N [K] J J) (h : NestedRoot.acceptedBody b = true)
    (args : Substitution S J K) (inv : Formula S N K)
    (step : CutFree (parameterWorld K) [Template.instantiate (Single.singleAssignment inv) (.mu b args)] inv) :
    CutFree (parameterWorld K) [NestedRoot.result b h args] inv := NestedRoot.sourceInduction b h args inv step
example (M : Scoped.SupportedModel S N) (b : Kernel.Predicate.Definition S N [K] J J)
    (h : NestedRoot.acceptedBody b = true) (args : Substitution S J K) :
    Formula.meaning M (NestedRoot.result b h args) = (NestedRoot.source b h args).meaning M .here := NestedRoot.resultMeaning M b h args
example (a : Kernel.Formula S N K) :
    NestedRoot.compile (NestedRoot.seeded a) (identitySubstitution K) = some (NestedRoot.seededResult a) := NestedRoot.seededCompiled a
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (NestedRoot.seededResult a)) := NestedRoot.seededBuild a w args
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (NestedRoot.seededResult a)] (substituteFormula args (Single.embed a)) := NestedRoot.seededEliminate a w args
example (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [NestedRoot.seededResult a, c, c] (.tensor (Single.embed a) (.tensor c c)) := NestedRoot.seededUse a c
example (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [c, NestedRoot.seededResult a, c] (.tensor (Single.embed a) (.tensor c c)) :=
  .exchange (.swap _ _ _) (NestedRoot.seededUse a c)
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [NestedRoot.seededResult Kernel.token] .one) := NestedRoot.seededNoDiscard hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [NestedRoot.seededResult Kernel.token]
    (.tensor (NestedRoot.seededResult Kernel.token) (NestedRoot.seededResult Kernel.token))) := NestedRoot.seededNoDuplication hist
example (M : Scoped.SupportedModel S N) (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    Not (interp M (NestedRoot.result NestedRoot.unseeded NestedRoot.unseededAccepted (identitySubstitution K)) env r) := NestedRoot.unseededEmpty M env r
example (s : Ty S.arity) (a : Kernel.Formula S N []) :
    CutFree (parameterWorld [s]) [substituteFormula (show Substitution S [] [s] from fun v => nomatch v) (Single.embed a)]
      (NestedRoot.result (NestedRoot.heterogeneousBody s a) (NestedRoot.heterogeneousAccepted s a) (fun v => nomatch v)) := NestedRoot.heterogeneousBuild s a

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0

-- Run the compiler, not merely the checker. These are execution smoke tests;
-- the theorems above establish correctness for every successful result.
#guard (compileFamily (Kernel.Predicate.Family.seedCycle (.one : Kernel.Formula sample [] []))).isSome
#guard (compileFamily (unsupportedTail : Kernel.Predicate.Family.System sample [] [[],[]])).isNone
#guard (compile (doubleNegative : Kernel.Predicate.Template sample [] [[]] [])).isNone
#guard (Parameterized.compile (listSource : Parameterized.Source sample [] [[]] [[]])
  (Single.singleAssignment (.one : Formula sample [] []))).isSome
#guard (NestedRoot.compile (NestedRoot.seeded (.one : Kernel.Formula sample [] [])) (identitySubstitution [])).isSome
#guard (NestedRoot.compile (NestedRoot.heterogeneousBody (.base 0) (.one : Kernel.Formula sample [] []))
  (show Substitution sample [] [.base 0] from fun v => nomatch v)).isSome
#guard (NestedRoot.compile (Kernel.Predicate.Definition.fixed (doubleNegative : Kernel.Predicate.Template sample [] [[]] []))
  (identitySubstitution [])).isNone
end Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Regression
open Kernel.Predicate (Slot)
open Nested
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}
variable (s : Specification S N P Q) (h : check s = true)

example (a : Assignment S N P) : compile s = some (@a) <->
    exists ok : check s = true, @Eq (Assignment S N P) (result s ok) a := compileSome s a
example : compile s = none <-> check s = false := compileNone s
example (rho : Assignment S N P) (i : Slot P K) :
    Template.instantiate rho ((source s h).body i) = Template.instantiate (Slots.join rho (locals s rho)) (s.context i) := sourceFill s h rho i
example (rho : Assignment S N P) (eta : Assignment S N Q) (j : Slot Q K) :
    (innerFamily (joint s h) rho j).fill eta =
      (Template.instantiateBody rho (s.localBody j)).fill (Single.singleAssignment (eta j)) := innerFill s h rho eta j
example (rho : Assignment S N P) : Nested.Entails (inner (joint s h) rho) (locals s rho) := innerToLocals s h rho
example (rho : Assignment S N P) : Nested.Entails (locals s rho) (inner (joint s h) rho) := localsToInner s h rho
example (i : Slot P K) : CutFree (parameterWorld K)
    [Template.instantiate (result s h) ((source s h).body i)] (result s h i) := sourceFold s h i
example (i : Slot P K) : CutFree (parameterWorld K) [result s h i]
    (Template.instantiate (result s h) ((source s h).body i)) := sourceUnfold s h i
example (inv : Assignment S N P)
    (steps : forall {J} (j : Slot P J), CutFree (parameterWorld J) [Template.instantiate inv ((source s h).body j)] (inv j)) :
    Nested.Entails (result s h) inv := sourceInduction s h inv steps
example (inv : Assignment S N P) {l m n} (i : Slot P K) (w : World S N G)
    (args args' : Substitution S K G) (gamma delta : Context S N G) (c : Formula S N G)
    (producer : Derives l w gamma (substituteFormula args (result s h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv ((source s h).body j)] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c := sourceApply s h inv i producer steps equal client

-- Semantic correspondence holds at arbitrary supported valuations.
example (M : Scoped.SupportedModel S N) (rho : ResourceValuation M P) (eta : ResourceValuation M Q)
    (j : Slot Q K) (env : Environment M.toModel K) :
    Body.evaluate M (fun i e => ((Slots.join rho eta i).toFun e).predicate.toFun) (localTarget s h j) env =
      Kernel.Predicate.Definition.evaluate M rho (fun e => ((eta j).toFun e).predicate.toFun) (s.localBody j) env := localEvaluation M s h rho eta j env
example (M : Scoped.SupportedModel S N) (rho : ResourceValuation M P) (j : Slot Q K) :
    (Resource.innerMap M (familyOperator M (joint s h))).toFun rho j =
      Kernel.Predicate.Definition.least M rho (s.localBody j) := innerProjection M s h rho j
example (M : Scoped.SupportedModel S N) :
    Resource.outerOperator M (familyOperator M (joint s h)) = (source s h).operator M := outerOperatorAgreement M s h
example (M : Scoped.SupportedModel S N) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (result s h)) ((source s h).meaning M) := resultMeaning M s h
example (M : Scoped.SupportedModel S N) (a : Assignment S N P) (ok : compile s = some (@a)) :
    exists accepted : check s = true, @Eq (ResourceValuation M P) (assignmentMeaning M a) ((source s accepted).meaning M) := compileMeaning M s a ok

-- Two local definitions below tensor, with equal arities but distinct slots.
example (a : Kernel.Formula S N K) : check (paired a) = true := pairedAccepted a
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (pairedResult a)) := pairedBuild a w args
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (pairedResult a)] (substituteFormula args (Single.embed a)) := pairedEliminate a w args
example (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [pairedResult a, c, c] (.tensor (Single.embed a) (.tensor c c)) := pairedUse a c
example (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [c, pairedResult a, c] (.tensor (Single.embed a) (.tensor c c)) := .exchange (.swap _ _ _) (pairedUse a c)
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [pairedResult Kernel.token] .one) := pairedNoDiscard hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [pairedResult Kernel.token]
    (.tensor (pairedResult Kernel.token) (pairedResult Kernel.token))) := pairedNoDuplication hist

-- Different arities and placement below existential and generic binders.
example (t : Ty S.arity) (a : Kernel.Formula S N []) : check (heterogeneous t a) = true := heterogeneousAccepted t a
example (t : Ty S.arity) (a : Kernel.Formula S N []) (w : World S N G) (args : Substitution S [] G) :
    CutFree w [substituteFormula args (Single.embed a)]
      (substituteFormula args (result (heterogeneous t a) (heterogeneousAccepted t a) .here)) := heterogeneousBuild t a w args
example (t : Ty S.arity) (allowed : List.Mem t N) : check (generic t allowed) = true := genericAccepted t allowed
example (t : Ty S.arity) (allowed : List.Mem t N) (M : Scoped.SupportedModel S N) :
    @Eq (ResourceValuation M [[]]) (assignmentMeaning M (result (generic t allowed) (genericAccepted t allowed)))
      ((source (generic t allowed) (genericAccepted t allowed)).meaning M) := resultMeaning M _ _
example : check (empty : Specification S N [] []) = true := emptyAccepted
example : check (rejectedLocal : Specification S N [K] [K,K]) = false := rejectedLocalCheck
example : compile (rejectedLocal : Specification S N [K] [K,K]) = none := rejectedLocalCompile
example : compile (rejectedContext : Specification S N [K] []) = none := rejectedContextCompile

-- Multiple outer equations require every source invariant step.
example (a : Kernel.Formula S N K) : check (mutualPair a) = true := mutualPairAccepted a
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)]
      (substituteFormula args (result (mutualPair a) (mutualPairAccepted a) (.there .here))) := mutualPairBuild a w args
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) (i : Slot [K,K] K) :
    CutFree w [substituteFormula args (result (mutualPair a) (mutualPairAccepted a) i)]
      (substituteFormula args (Single.embed a)) := mutualPairEliminate a w args i

-- Presentation comparison preserves proofs and independent resource meaning.
example {R} (t : Specification S N P R) (k : check t = true)
    (step : forall (rho : Assignment S N P) {J} (i : Slot P J), CutFree (parameterWorld J)
      [Template.instantiate rho ((source s h).body i)] (Template.instantiate rho ((source t k).body i))) :
    Nested.Entails (result s h) (result t k) := refinement s h t k step
example {R} (t : Specification S N P R) (k : check t = true)
    (same : forall {J} (i : Slot P J), (source s h).body i = (source t k).body i) :
    Nested.Entails (result s h) (result t k) /\ Nested.Entails (result t k) (result s h) := equivalent s h t k same
example (a : Kernel.Formula S N K) :
    Nested.Entails (result (paired a) (pairedAccepted a)) (result (reorderedPair a) (reorderedAccepted a)) /\
      Nested.Entails (result (reorderedPair a) (reorderedAccepted a)) (result (paired a) (pairedAccepted a)) := reorderedEquivalent a
example (M : Scoped.SupportedModel S N) (a : Kernel.Formula S N K) :
    @Eq (ResourceValuation M [K]) (assignmentMeaning M (result (paired a) (pairedAccepted a)))
      (assignmentMeaning M (result (reorderedPair a) (reorderedAccepted a))) := reorderedMeaning M a

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
#guard (compile (paired (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (mutualPair (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (heterogeneous (.base 0) (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (generic (S := sample) (N := [.base 0]) (.base 0) (.head []))).isSome
#guard (compile (empty : Specification sample [] [] [])).isSome
#guard (compile (rejectedLocal : Specification sample [] [[]] [[],[]])).isNone
#guard (compile (rejectedContext : Specification sample [] [[]] [])).isNone
#guard (compile (reorderedPair (.one : Kernel.Formula sample [] []))).isSome
end Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Regression
open Kernel.Predicate (Slot)
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

-- The algorithm returns a checked context and an exact source reconstruction.
example (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    expand (prepare a h).catalogue (prepare a h).context = a := reconstruct a h
example (a : Kernel.Predicate.Template S N P G) : (extract a).isSome = supported a := extractSuccess a
example (a : Kernel.Predicate.Template S N P G) : extract a = none <-> supported a = false := extractNone a
example (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    a.checkVariance (fun _ => true) true = true := supportedPositive a h
example (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    (prepare a h).signature.length = localCount a := preparedCount a h
example (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    supported (a.substitute sigma) = supported a := supportedSubstitution a sigma
example (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) : supported a = true := directSupported a h
example (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) : check f = true := directFamilySupported f h
example (f : Kernel.Predicate.Family.System S N P) : (compile f).isSome = check f := compileSuccess f
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (i : Slot P K) :
    (Extraction.source (plan f h).specification (plan f h).accepted).body i = f.body i := sourceBody f h i

-- Source obligations refer to the original input family, including cutful clients.
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate (result f h) (f.body i)] (result f h i) := sourceFold f h i
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (i : Slot P K) :
    CutFree (parameterWorld K) [result f h i] (Template.instantiate (result f h) (f.body i)) := sourceUnfold f h i
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (inv : Assignment S N P)
    (steps : forall {J} (j : Slot P J), CutFree (parameterWorld J) [Template.instantiate inv (f.body j)] (inv j)) :
    Nested.Entails (result f h) inv := sourceInduction f h inv steps
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (inv : Assignment S N P)
    {l m n} (i : Slot P K) (w : World S N G) (args args' : Substitution S K G) (gamma delta : Context S N G) (c : Formula S N G)
    (producer : Derives l w gamma (substituteFormula args (result f h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv (f.body j)] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c := sourceApply f h inv i producer steps equal client

-- Semantic correctness concerns all supported models and the original source.
example (M : Scoped.SupportedModel S N) (f : Kernel.Predicate.Family.System S N P) (h : check f = true) :
    @Eq (ResourceValuation M P) (Nested.assignmentMeaning M (result f h)) (f.meaning M) := resultMeaning M f h
example (M : Scoped.SupportedModel S N) (f : Kernel.Predicate.Family.System S N P) (a : Assignment S N P)
    (ok : compile f = some (@a)) :
    @Eq (ResourceValuation M P) (Nested.assignmentMeaning M a) (f.meaning M) := compileMeaning M f a ok
example (s : Extraction.Specification S N P Q) (h : Extraction.check s = true) (ok : check (Extraction.source s h) = true) :
    Nested.Entails (result (Extraction.source s h) ok) (Extraction.result s h) /\
      Nested.Entails (Extraction.result s h) (result (Extraction.source s h) ok) := manualEquivalent s h ok
example (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) :
    Nested.Entails (result f (directFamilySupported f h)) (definition (lowerFamily f h)) /\
      Nested.Entails (definition (lowerFamily f h)) (result f (directFamilySupported f h)) := directEquivalent f h

-- Local discovery crosses equation boundaries and binder scopes.
example (a : Kernel.Formula S N K) : (plan (pairedSource a) (pairedAccepted a)).signature.length = 2 := pairedCount a
example (a : Kernel.Formula S N K) : (plan (mutualSource a) (mutualAccepted a)).signature.length = 2 := mutualCount a
example (s : Ty S.arity) (allowed : List.Mem s N) :
    (plan (quantifiedSource s allowed) (quantifiedAccepted s allowed)).signature = [[s,s,s]] := quantifiedSignature s allowed
example : (prepare (repeated : Kernel.Predicate.Template S N [K] K) repeatedAccepted).signature = [K,K] := repeatedSignature
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (pairedResult a)) := pairedBuild a w args
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (pairedResult a)] (substituteFormula args (Single.embed a)) := pairedEliminate a w args
example (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [pairedResult a, c, c] (.tensor (Single.embed a) (.tensor c c)) := pairedUse a c
example (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [c, pairedResult a, c] (.tensor (Single.embed a) (.tensor c c)) := .exchange (.swap _ _ _) (pairedUse a c)
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [pairedResult Kernel.token] .one) := pairedNoDiscard hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [pairedResult Kernel.token]
    (.tensor (pairedResult Kernel.token) (pairedResult Kernel.token))) := pairedNoDuplication hist

-- Closed implication domains are preserved rather than negatively extracted.
example : supported (Kernel.Predicate.Template.lolli
    (.mu (.plus (.fixed (.fixed (.one : Kernel.Formula S N K))) (.recur (identitySubstitution K))) (identitySubstitution K))
    (.mu (.fixed (.hole (.here : Slot [K] K) (identitySubstitution K))) (identitySubstitution K))) = true := rfl
example : supported (Kernel.Predicate.Template.conj
    (.plus (.hole (.here : Slot [K] K) (identitySubstitution K)) (.fixed (.zero : Kernel.Formula S N K)))
    (.bang (.mu (.fixed (.hole .here (identitySubstitution K))) (identitySubstitution K)))) = true := rfl
example : (deeper : Kernel.Predicate.Template S N [K] K).checkVariance (fun _ => true) true = true := deeperPositive
example : extract (deeper : Kernel.Predicate.Template S N [K] K) = none := deeperRejected
example : extract (doubleNegative : Kernel.Predicate.Template S N [K] K) = none := doubleNegativeRejected
example : compile (unsupportedTail : Kernel.Predicate.Family.System S N [K,K]) = none := unsupportedTailRejected
example : (plan (empty : Kernel.Predicate.Family.System S N []) emptyAccepted).signature = [] := emptyCount

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
#guard (compile (pairedSource (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (mutualSource (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (quantifiedSource (S := sample) (N := [.base 0]) (.base 0) (.head []))).isSome
#guard (compile (Kernel.Predicate.Family.seedCycle (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (empty : Kernel.Predicate.Family.System sample [] [])).isSome
#guard (extract (repeated : Kernel.Predicate.Template sample [] [[]] [])).isSome
#guard (extract (deeper : Kernel.Predicate.Template sample [] [[]] [])).isNone
#guard (extract (doubleNegative : Kernel.Predicate.Template sample [] [[]] [])).isNone
#guard (compile (unsupportedTail : Kernel.Predicate.Family.System sample [] [[],[]])).isNone
end Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Regression
open Kernel.Predicate (Slot)
open Nested
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

-- Arbitrarily long typed dependency chains have source fold and leastness.
example (c : Chain S N P Q) (rho : Assignment S N P) (i : Slot Q K) :
    CutFree (parameterWorld K) [(bodies c i).fill (Slots.join rho (formulas c rho))] (formulas c rho i) := foldSteps c rho i
example (c : Chain S N P Q) (rho : Assignment S N P) (out : Assignment S N Q)
    (steps : forall {J} (i : Slot Q J), CutFree (parameterWorld J) [(bodies c i).fill (Slots.join rho out)] (out i)) :
    Nested.Entails (formulas c rho) out := least c rho out steps
example (c : Chain S N P Q) (rho : Assignment S N P) :
    Nested.Entails (inner (joint c) rho) (formulas c rho) := innerToFormulas c rho
example (c : Chain S N P Q) (rho : Assignment S N P) :
    Nested.Entails (formulas c rho) (inner (joint c) rho) := formulasToInner c rho
example (c : Chain S N P Q) (rho : Assignment S N P) (i : Slot Q K) :
    Template.instantiate rho (templates c i) = formulas c rho i := templatesInstantiate c rho i
example (c : Chain S N P Q) (i : Slot Q K) :
    (templates c i).checkVariance (fun _ => true) true = true := templatesPositive c i

-- The semantic leastness proof is about arbitrary supported valuations.
example (M : Scoped.SupportedModel S N) (c : Chain S N P Q) (rho : ResourceValuation M P) :
    @Eq (ResourceValuation M Q) ((Resource.innerMap M (familyOperator M (joint c))).toFun rho) (meaning M c rho) := innerMeaning M c rho
example (M : Scoped.SupportedModel S N) (c : Chain S N P Q) (rho : ResourceValuation M P) (i : Slot Q K) :
    (templates c i).meaning M rho = meaning M c rho i := templatesMeaning M c rho i
example (M : Scoped.SupportedModel S N) (c : Chain S N P Q) (rho : ResourceValuation M P) (eta : ResourceValuation M Q)
    (steps : forall {J} (i : Slot Q J) env r,
      Body.evaluate M (fun j e => ((Slots.join rho eta j).toFun e).predicate.toFun) (bodies c i) env r ->
      ((eta i).toFun env).predicate.toFun r) : Kernel.Predicate.Family.Below M (meaning M c rho) eta := semanticLeast M c rho eta steps

-- Enclosing equations use the expanded nested source, with exact contexts.
example (s : Specification S N P Q) (h : check s = true) (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate (result s h) ((source s h).body i)] (result s h i) := sourceFold s h i
example (s : Specification S N P Q) (h : check s = true) (i : Slot P K) :
    CutFree (parameterWorld K) [result s h i] (Template.instantiate (result s h) ((source s h).body i)) := sourceUnfold s h i
example (s : Specification S N P Q) (h : check s = true) (inv : Assignment S N P)
    (steps : forall {J} (i : Slot P J), CutFree (parameterWorld J) [Template.instantiate inv ((source s h).body i)] (inv i)) :
    Nested.Entails (result s h) inv := sourceInduction s h inv steps
example (s : Specification S N P Q) (h : check s = true) (inv : Assignment S N P)
    {l m n} (i : Slot P K) (w : World S N G) (args args' : Substitution S K G) (gamma delta : Context S N G) (c : Formula S N G)
    (producer : Derives l w gamma (substituteFormula args (result s h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv ((source s h).body j)] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c := sourceApply s h inv i producer steps equal client
example (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (h : check s = true) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (result s h)) ((source s h).meaning M) := resultMeaning M s h
example (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (a : Assignment S N P) (ok : compile s = some (@a)) :
    exists h : check s = true, @Eq (ResourceValuation M P) (assignmentMeaning M a) ((source s h).meaning M) := compileMeaning M s a ok

-- The old positive-but-rejected double nesting has an exact source expansion.
example : (source (deeper : Specification S N [K] [K,K]) deeperAccepted).body .here = Automatic.deeper := deeperSource
example : Automatic.extract ((source (deeper : Specification S N [K] [K,K]) deeperAccepted).body .here) = none := deeperStillRejectedByOldPass
example (a : Formula S N K) : CutFree (parameterWorld K)
    [Template.instantiate (Single.singleAssignment a) (Automatic.deeper : Kernel.Predicate.Template S N [K] K)] a := doubleEliminate a
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (seededResult a)) := seededBuild a w args
example (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (seededResult a)] (substituteFormula args (Single.embed a)) := seededEliminate a w args
example (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [seededResult a, c, c] (.tensor (Single.embed a) (.tensor c c)) := seededUse a c
example (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [c, seededResult a, c] (.tensor (Single.embed a) (.tensor c c)) := .exchange (.swap _ _ _) (seededUse a c)
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [seededResult Kernel.token] .one) := seededNoDiscard hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [seededResult Kernel.token]
    (.tensor (seededResult Kernel.token) (seededResult Kernel.token))) := seededNoDuplication hist
example (n : Nat) : check (towerSpec (S := S) (N := N) (K := K) n) = true := towerAccepted n
example (n : Nat) (M : Scoped.SupportedModel S N) (rho : ResourceValuation M [K]) :
    @Eq (ResourceValuation M (List.replicate (n + 1) K))
      ((Resource.innerMap M (familyOperator M (joint (tower n)))).toFun rho) (meaning M (tower n) rho) := innerMeaning M _ rho
example (t : Ty S.arity) (M : Scoped.SupportedModel S N) (rho : ResourceValuation M [[]]) :
    @Eq (ResourceValuation M [[],[t]]) ((Resource.innerMap M (familyOperator M (joint (heterogeneous t)))).toFun rho)
      (meaning M (heterogeneous t) rho) := innerMeaning M _ rho
example : compile (rejected : Specification S N [K] [K,K]) = none := rejectedCompile
example : check (empty : Specification S N [] []) = true := emptyAccepted

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
#guard (compile (deeper : Specification sample [] [[]] [[],[]])).isSome
#guard (compile (seeded (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (towerSpec (S := sample) (N := []) (K := []) 0)).isSome
#guard (compile (towerSpec (S := sample) (N := []) (K := []) 8)).isSome
#guard (compile (empty : Specification sample [] [] [])).isSome
#guard (compile (rejected : Specification sample [] [[]] [[],[]])).isNone
end Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Regression
open Kernel.Predicate (Slot)
open Equational
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

-- The algorithm returns a checked context and an exact source reconstruction.
example (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    expand (prepare a h).chain (prepare a h).context = a := reconstruct a h
example (a : Kernel.Predicate.Template S N P G) : (extract a).isSome = supported a := extractSuccess a
example (a : Kernel.Predicate.Template S N P G) : extract a = none <-> supported a = false := extractNone a
example (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    a.checkVariance (fun _ => true) true = true := supportedPositive a h
example (a : Kernel.Predicate.Template S N P G) (h : supported a = true) :
    (prepare a h).signature.length = localCount a := preparedCount a h
example (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    supported (a.substitute sigma) = supported a := supportedSubstitution a sigma
example (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) : supported a = true := directSupported a h
example (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) : check f = true := directFamilySupported f h
example (f : Kernel.Predicate.Family.System S N P) : (compile f).isSome = check f := compileSuccess f
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (i : Slot P K) :
    (Dependent.source (plan f h).specification (plan f h).accepted).body i = f.body i := sourceBody f h i

-- Source obligations refer to the original input family, including cutful clients.
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate (result f h) (f.body i)] (result f h i) := sourceFold f h i
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (i : Slot P K) :
    CutFree (parameterWorld K) [result f h i] (Template.instantiate (result f h) (f.body i)) := sourceUnfold f h i
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (inv : Assignment S N P)
    (steps : forall {J} (j : Slot P J), CutFree (parameterWorld J) [Template.instantiate inv (f.body j)] (inv j)) :
    Nested.Entails (result f h) inv := sourceInduction f h inv steps
example (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (inv : Assignment S N P)
    {l m n} (i : Slot P K) (w : World S N G) (args args' : Substitution S K G) (gamma delta : Context S N G) (c : Formula S N G)
    (producer : Derives l w gamma (substituteFormula args (result f h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv (f.body j)] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c := sourceApply f h inv i producer steps equal client

-- Semantic correctness concerns all supported models and the original source.
example (M : Scoped.SupportedModel S N) (f : Kernel.Predicate.Family.System S N P) (h : check f = true) :
    @Eq (ResourceValuation M P) (Nested.assignmentMeaning M (result f h)) (f.meaning M) := resultMeaning M f h
example (M : Scoped.SupportedModel S N) (f : Kernel.Predicate.Family.System S N P) (a : Assignment S N P)
    (ok : compile f = some (@a)) :
    @Eq (ResourceValuation M P) (Nested.assignmentMeaning M a) (f.meaning M) := compileMeaning M f a ok
example (s : Dependent.Specification S N P Q) (h : Dependent.check s = true) (ok : check (Dependent.source s h) = true) :
    Nested.Entails (result (Dependent.source s h) ok) (Dependent.result s h) /\
      Nested.Entails (Dependent.result s h) (result (Dependent.source s h) ok) := manualEquivalent s h ok
example (f : Kernel.Predicate.Family.System S N P) (h : Automatic.check f = true) :
    Nested.Entails (result f (automaticFamilySupported f h)) (Automatic.result f h) /\
      Nested.Entails (Automatic.result f h) (result f (automaticFamilySupported f h)) := automaticEquivalent f h

-- Body compilation recurses through captured local definitions.
example (b : Kernel.Predicate.Definition S N P K G) (h : bodySupported b = true) :
    expandBody (prepareBody b h).chain (prepareBody b h).context = b := reconstructBody b h
example (b : Kernel.Predicate.Definition S N P K G) : (extractBody b).isSome = bodySupported b := extractBodySuccess b
example (b : Kernel.Predicate.Definition S N P K G) : extractBody b = none <-> bodySupported b = false := extractBodyNone b
example (b : Kernel.Predicate.Definition S N P K G) (h : bodySupported b = true) :
    b.checkVariance (fun _ => true) true = true := bodySupportedPositive b h
example (b : Kernel.Predicate.Definition S N P K G) (h : bodySupported b = true) :
    (prepareBody b h).signature.length = bodyCount b := preparedBodyCount b h
example (a : Kernel.Predicate.Template S N P G) (h : Automatic.supported a = true) : supported a = true := automaticSupported a h
example (b : Kernel.Predicate.Definition S N P K G) (h : NestedRoot.acceptedBody b = true) : bodySupported b = true := localSupported b h

-- No fixed depth bound, including recurrence at each local level.
example (n : Nat) : supported (tower (S := S) (N := N) (K := K) n) = true := towerSupported n
example (n : Nat) : (prepare (tower (S := S) (N := N) (K := K) n) (towerSupported n)).signature.length = n := towerPreparedCount n
example (n : Nat) (a : Kernel.Formula S N K) : check (towerSource n a) = true := towerAccepted n a
example (n : Nat) (a : Kernel.Formula S N K) (M : Scoped.SupportedModel S N) :
    @Eq (ResourceValuation M [K]) (Nested.assignmentMeaning M (result (towerSource n a) (towerAccepted n a)))
      ((towerSource n a).meaning M) := resultMeaning M _ _
example (n : Nat) (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (towerResult n a)) := towerBuild n a w args
example (n : Nat) (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (towerResult n a)] (substituteFormula args (Single.embed a)) := towerResultEliminate n a w args
example (n : Nat) (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [towerResult n a, c, c] (.tensor (Single.embed a) (.tensor c c)) := towerUse n a c
example (n : Nat) (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [c, towerResult n a, c] (.tensor (Single.embed a) (.tensor c c)) := .exchange (.swap _ _ _) (towerUse n a c)
example (n : Nat) (hist : Scoped.History S N G) : Not (Provable (World.base hist) [towerResult n Kernel.token] .one) := towerNoDiscard n hist
example (n : Nat) (hist : Scoped.History S N G) : Not (Provable (World.base hist) [towerResult n Kernel.token]
    (.tensor (towerResult n Kernel.token) (towerResult n Kernel.token))) := towerNoDuplication n hist
example (s : Ty S.arity) (allowed : List.Mem s N) :
    (plan (heterogeneous s allowed) (heterogeneousAccepted s allowed)).signature = [[],[s,s,s]] := heterogeneousSignature s allowed
example : (prepare (Automatic.deeper : Kernel.Predicate.Template S N [K] K) deeperAccepted).signature = [K,K] := deeperSignature
example : (prepare (branching : Kernel.Predicate.Template S N [K] K) branchingAccepted).signature = [K,K,K,K,K] := branchingSignature
example : extract (nestedNegative : Kernel.Predicate.Template S N [K] K) = none := nestedNegativeRejected
example : extract (doubleNegative : Kernel.Predicate.Template S N [K] K) = none := doubleNegativeRejected
example : compile (unsupportedTail : Kernel.Predicate.Family.System S N [K,K]) = none := unsupportedTailRejected

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
#guard (extract (Automatic.deeper : Kernel.Predicate.Template sample [] [[]] [])).isSome
#guard (extract (branching : Kernel.Predicate.Template sample [] [[]] [])).isSome
#guard (compile (towerSource 0 (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (towerSource 8 (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (towerSource 16 (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (Automatic.pairedSource (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (Automatic.mutualSource (.one : Kernel.Formula sample [] []))).isSome
#guard (compile (Automatic.empty : Kernel.Predicate.Family.System sample [] [])).isSome
#guard (compile (heterogeneous (S := sample) (N := [.base 0]) (.base 0) (.head []))).isSome
#guard (extract (nestedNegative : Kernel.Predicate.Template sample [] [[]] [])).isNone
#guard (extract (doubleNegative : Kernel.Predicate.Template sample [] [[]] [])).isNone
#guard (compile (unsupportedTail : Kernel.Predicate.Family.System sample [] [[],[]])).isNone
end Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Positive.Regression
open Equational
open Kernel.Predicate (Slot)
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

-- Principal metatheorems concern the extended proof judgment.
example {w : World S N G} {g c} (p : Provable w g c) : CutFree w g c := cutElimination p
example {w : World S N G} {g d a c} (p : CutFree w g a) (q : CutFree w (a :: d) c) :
    CutFree w (g ++ d) c := cutAdmissible p q
example {m} {w : World S N G} {g c} (p : Derives m w g c) : Valid w g c := soundness p
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [] .zero) := consistency hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] .one) := noDiscard hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] (.tensor token token)) := noDuplication hist
example (i : Nat) : Not (Provable (S := S) (N := N) (World.base .empty)
    [embed (Equational.embedPropositional (.conj .one (.atom i)))]
    (embed (Equational.embedPropositional (.bang (.atom i))))) := noBangFromWith i
example {w : World S N G} {g c} : Provable w (embedContext g) (embed c) <-> Equational.Provable w g c := coreConservative

-- Polarity is part of object syntax, with exact substitution and binding laws.
example {sign} (b : Pattern S N P sign K) (rho : Assignment S N P) (sigma : Substitution S K G) :
    (b.substitute sigma).fill rho = substituteFormula sigma (b.fill rho) := b.fillSubstitution sigma rho
example {sign} (b : Pattern S N P sign K) (rho : {J : List (Ty S.arity)} -> Slot P J -> Body S N Q J) (eta : Assignment S N Q) :
    (b.bind rho).fill eta = b.fill (fun j => (rho j).fill eta) := b.fillBind rho eta
example (b : Body S N P G) (rho eta : Assignment S N P)
    (h : forall {J} (i : Slot P J), CutFree (parameterWorld J) [rho i] (eta i)) (w : World S N G) :
    CutFree w [b.fill rho] (b.fill eta) := b.mapProof h w
example (b : Pattern S N P false G) (rho eta : Assignment S N P)
    (h : forall {J} (i : Slot P J), CutFree (parameterWorld J) [rho i] (eta i)) (w : World S N G) :
    CutFree w [b.fill eta] (b.fill rho) := b.mapProof h w
example (M : Scoped.SupportedModel S N) (b : Family S N P) :
    @Eq (ResourceValuation M P) ((familyOperator M b).toFun (familyLeast M b)) (familyLeast M b) := familyLeastFixed M b
example (b : Family S N P) : Phase.Represents (definition b) (Phase.least (Phase.interpretFamily b)) := Phase.familyCandidate b
example (b : Family S N P) : Phase.Below (Phase.least (Phase.interpretFamily b))
    (Phase.interpretFamily b (Phase.least (Phase.interpretFamily b))) := Phase.familyUnfold b

-- Existing strict proofs embed in either mode, independently of model meaning.
example {m} {w : World S N G} {g c} (p : Mutual.Derives m w g c) :
    Derives m w (Strict.embedContext g) (Strict.embed c) := Strict.embedDerivation p
example (M : Scoped.SupportedModel S N) (a : Mutual.Formula S N G) (env : Environment M.toModel G) :
    interp M (Strict.embed a) env = Mutual.interp M a env := Strict.embedInterp M a env
example (M : Scoped.SupportedModel S N) (b : Mutual.Family S N P) :
    @Eq (ResourceValuation M P) (familyLeast M (fun j => Strict.embedBody (b j))) (Mutual.familyLeast M b) := Strict.embedFamilyLeast M b

-- Positive-expression elaboration has exact, two-direction coverage.
example (a : Expression S N P G) (sign : Bool) :
    a.check sign = true <-> exists b : Pattern S N P sign G, Expression.erase b = a := a.checkIffRepresentable sign
example (a : Expression S N P G) (sign : Bool) (h : a.check sign = true) :
    Expression.erase (a.prepare sign h) = a := a.erasePrepare sign h
example (a : Expression S N P G) (sign : Bool) (h : a.check sign = true) (rho : Assignment S N P) :
    (a.prepare sign h).fill rho = a.fill rho := a.prepareFill sign h rho
example (a : Expression S N P G) (sign : Bool) : (a.compile sign).isSome = a.check sign := a.compileSuccess sign
example (a : Expression S N P G) (sign : Bool) : a.compile sign = none <-> a.check sign = false := a.compileNone sign
example (a : Expression S N P G) (sign : Bool) (b : Pattern S N P sign G) (h : a.compile sign = some b) :
    Expression.erase b = a := a.compileReconstruct sign b h
example (M : Scoped.SupportedModel S N) (a : Expression S N P G) (sign : Bool) (h : a.check sign = true) :
    Pattern.meaning M (a.prepare sign h) = a.meaning M := a.prepareMeaning M sign h

-- The compiler checks every source equation, with rules at the original body.
example (f : Specification.Equations S N P) : (Specification.compile f).isSome = Specification.check f := Specification.compileSuccess f
example (f : Specification.Equations S N P) (h : Specification.check f = true) (i : Slot P K) :
    Expression.erase (Specification.prepare f h i) = f i := Specification.reconstruct f h i
example (f : Specification.Equations S N P) (h : Specification.check f = true) (i : Slot P K) :
    CutFree (parameterWorld K) [(f i).fill (Specification.result f h)] (Specification.result f h i) := Specification.sourceFold f h i
example (f : Specification.Equations S N P) (h : Specification.check f = true) (i : Slot P K) :
    CutFree (parameterWorld K) [Specification.result f h i] ((f i).fill (Specification.result f h)) := Specification.sourceUnfold f h i
example (f : Specification.Equations S N P) (h : Specification.check f = true) (inv : Assignment S N P)
    (steps : forall {J} (i : Slot P J), CutFree (parameterWorld J) [(f i).fill inv] (inv i)) :
    forall {J} (i : Slot P J), CutFree (parameterWorld J) [Specification.result f h i] (inv i) := Specification.sourceInduction f h inv steps
example (M : Scoped.SupportedModel S N) (f : Specification.Equations S N P) (h : Specification.check f = true) :
    @Eq (ResourceValuation M P) (familyLeast M (Specification.prepare f h)) (Specification.meaning M f) := Specification.prepareMeaning M f h
example (M : Scoped.SupportedModel S N) (f : Specification.Equations S N P) (b : Family S N P)
    (h : Specification.compile f = some (@b)) :
    @Eq (ResourceValuation M P) (familyLeast M b) (Specification.meaning M f) := Specification.compileMeaning M f b h
example (f : Specification.Equations S N P) (h : Specification.check f = true) (inv : Assignment S N P)
    {l m n} (i : Slot P K) (w : World S N G) (args args' : Substitution S K G) (gamma delta : Context S N G) (c : Formula S N G)
    (producer : Derives l w gamma (substituteFormula args (Specification.result f h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [(f j).fill inv] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c := Specification.sourceApply f h inv i producer steps equal client

-- Non-strict recursion is exercised by construction, induction and cut.
example (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a] (substituteFormula args (continuationResult a)) := continuationBuild a w args
example (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (continuationResult a)] (substituteFormula args a) := continuationEliminate a w args
example (a c : Formula S N K) : CutFree (parameterWorld K) [a,c,c] (.tensor a (.tensor c c)) := continuationUse a c
example (a c : Formula S N K) : CutFree (parameterWorld K) [c,a,c] (.tensor a (.tensor c c)) := .exchange (.swap _ _ _) (continuationUse a c)
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [continuationResult token] .one) := continuationNoDiscard hist
example (hist : Scoped.History S N G) : Not (Provable (World.base hist) [continuationResult token]
    (.tensor (continuationResult token) (continuationResult token))) := continuationNoDuplication hist
example (hist : Scoped.History S N G) (args : Substitution S K G) :
    Not (Provable (World.base hist) [] (.mu emptyContinuation .here args)) := emptyContinuationUnprovable hist args
example (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (i : Slot [K,K] K) :
    CutFree w [.mu (continuationCycle a) i args] (substituteFormula args (cycleInvariant a i)) := cycleEliminate a w args i

-- Dependent block hierarchies now include signed positive recursive bodies.
example (h k : Mutual.Nested.Hierarchy P) (b : Family S N P) :
    Nested.Entails (Nested.solve h b) (Nested.solve k b) := Nested.regroup h k b
example (M : Scoped.SupportedModel S N) (h : Mutual.Nested.Hierarchy P) (b : Family S N P) :
    @Eq (ResourceValuation M P) (Nested.assignmentMeaning M (Nested.solve h b)) (familyLeast M b) := Nested.solveMeaning M h b
example (a : Formula S N K) : Nested.Entails (Nested.solve Examples.twoBlocks (continuationCycle a))
    (Nested.solve Examples.oneBlock (continuationCycle a)) := Examples.continuationRegroup a
example (a : Formula S N K) (i : Slot [K,K] K) :
    CutFree (parameterWorld K) [Nested.solve Examples.twoBlocks (continuationCycle a) i] (cycleInvariant a i) := Examples.continuationNestedEliminate a i
example (M : Scoped.SupportedModel S N) (a : Formula S N K) :
    @Eq (ResourceValuation M [K,K]) (Nested.assignmentMeaning M (Nested.solve Examples.twoBlocks (continuationCycle a)))
      (familyLeast M (continuationCycle a)) := Examples.continuationNestedMeaning M a

example : (Examples.doubleNegative : Expression S N [K] K).check true = true := Examples.doubleNegativeAccepted
example (n : Nat) : (Examples.tower (S := S) (N := N) (K := K) n).check true = true := Examples.towerAccepted n
example : Not (exists b : Body S N [K] K, Expression.erase b = Examples.negative) := Examples.negativeNotRepresentable
example : Specification.compile (Examples.badTail : Specification.Equations S N [K,K]) = none := Examples.badTailRejected
example (s : Ty S.arity) (allowed : List.Mem s N) : Specification.check (Examples.heterogeneous s allowed) = true := Examples.heterogeneousAccepted s allowed

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
#guard ((Examples.doubleNegative : Expression sample [] [[]] []).compile true).isSome
#guard ((Examples.doubleNegative : Expression sample [] [[]] []).compile false).isNone
#guard ((Examples.negative : Expression sample [] [[]] []).compile true).isNone
#guard ((Examples.negative : Expression sample [] [[]] []).compile false).isSome
#guard ((Examples.tower (S := sample) (N := []) (K := []) 16).compile true).isSome
#guard (Specification.compile (Examples.badTail : Specification.Equations sample [] [[],[]])).isNone
#guard (Specification.compile (Examples.heterogeneous (S := sample) (N := [.base 0]) (.base 0) (.head []))).isSome
#guard (Specification.compile (P := []) (S := sample) (N := []) (fun i => nomatch i)).isSome
#guard ((Expression.bang (.conj (.fixed .one) Examples.doubleNegative) : Expression sample [] [[]] []).compile true).isSome
end Logic.HigherOrder.Nominal.Inductive.Positive.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Regression
open Logic.Nominal (Name Bag Outside Cofinite)
open Logic.Nominal.Sets
open Logic.HigherOrder.Nominal.Inductive (predicateSpace)
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Valuation valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)}

example (M : Scoped.SupportedModel S N) (h : History S N P G)
    (rho : Valuation M P) (env : Environment M.toModel G) (legal : Legal M h rho env) :
    Scoped.History.Legal M.toScopedModel h.terms env := legalTerms M h rho env legal
example (M : Scoped.SupportedModel S N) (h : History S N P G) :
    Preserves M h h (Map.identity _) := identityPreserves M h
example (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) (hf : Preserves M h k f) (K : List (Ty S.arity)) :
    Preserves M (.predicate K h) (.predicate K k) (liftPredicate M K f) := predicateLiftPreserves M K hf
example (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (s : Ty S.arity) (allowed : List.Mem s N)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) (hf : Preserves M h k f)
    (support : (functionAction (environmentSpace M Q H) (environmentSpace M P G)).Supports M.parameters f.toFun) :
    Preserves M (.fresh s allowed h) (.fresh s allowed k) (liftTerm M s f) := freshLiftPreserves M s allowed hf support
example (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (s : Ty S.arity) (allowed : List.Mem s N) (f : Map (environmentSpace M Q H) (environmentSpace M P G))
    (hf : Preserves M h k f) (rho : Valuation M Q) (env : Environment M.toModel H) (legal : Legal M k rho env) :
    Cofinite (fun a => Legal M (.fresh s allowed k) rho ((M.domain s allowed).atom a,env) /\
      Legal M (.fresh s allowed h) (f.toFun (rho,env)).1 ((M.domain s allowed).atom a,(f.toFun (rho,env)).2)) :=
  cofiniteLift M s allowed f hf rho env legal
example (M : Scoped.SupportedModel S N) (h : History S N P G) (rho : Valuation M P)
    (env : Environment M.toModel G) (p : Permutation) (fixed : p.Fixes M.parameters) :
    Legal M h ((valuationSpace M P).action.act p rho) ((M.toModel.envSpace G).action.act p env) <->
      Legal M h rho env := legalPermuteIff M h rho env p fixed
example (h : History S N P G) : exists rho env, Legal (scopedBagModel S N) h rho env := historyInhabited h
example (a : Name) : Not (Fresh BagModel.resources.assertions a (BagModel.owns a)) := ownershipNotFresh a
example (a : Name) : Not (Fresh (predicateSpace (scopedBagModel S N) []) a (ownedPredicate S N a)) := ownedPredicateNotFresh a
example (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) :
    forall v : (predicateSpace M K).Carrier, Cofinite (fun a => Fresh (predicateSpace M K) a v) := eachPredicateCofinite M K
example : Not (Cofinite (fun a => forall v : (predicateSpace (scopedBagModel S N) []).Carrier,
    Fresh (predicateSpace (scopedBagModel S N) []) a v)) := notUniformlyFresh
example (s : Ty S.arity) (allowed : List.Mem s N) :
    (History.fresh s allowed (.predicate [] .empty)).terms =
      (History.predicate [] (.fresh s allowed .empty)).terms := rfl
example (s : Ty S.arity) (allowed : List.Mem s N) (a : Name) :
    Not (Legal (scopedBagModel S N) (.fresh s allowed (.predicate [] .empty))
      (cons (ownedPredicate S N a) (emptyValuation _))
      (((scopedBagModel S N).domain s allowed).atom a,PUnit.unit)) := earlierOwnedPredicateIllegal s allowed a
example (s : Ty S.arity) (allowed : List.Mem s N) (a : Name) (ha : Outside a (scopedBagModel S N).parameters) :
    Legal (scopedBagModel S N) (.predicate [] (.fresh s allowed .empty))
      (cons (ownedPredicate S N a) (emptyValuation _))
      (((scopedBagModel S N).domain s allowed).atom a,PUnit.unit) := laterOwnedPredicateLegal s allowed a ha
example (a : Name) : Preserves (scopedBagModel S N) (.predicate [] .empty) .empty (ownershipAssignment S N a) :=
  ownershipAssignmentPreserves a
example (s : Ty S.arity) (allowed : List.Mem s N) (a : Name) (ha : Outside a (scopedBagModel S N).parameters) :
    Not (Preserves (scopedBagModel S N) (.fresh s allowed (.predicate [] .empty))
      (.fresh s allowed .empty) (liftTerm _ s (ownershipAssignment S N a))) := unrestrictedFreshLiftFails s allowed a ha
example : (allThenGeneric (scopedBagModel S N) []).predicate.toFun Bag.empty := allThenGenericHolds (scopedBagModel S N) [] Bag.empty rfl
example (r : Bag) : Not ((genericThenAll (scopedBagModel S N) []).predicate.toFun r) := genericThenAllFails r
example : Not (allThenGeneric (scopedBagModel S N) [] = genericThenAll (scopedBagModel S N) []) := predicateGenericDoNotCommute

example (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) :
    allPredicate M K (body.compose (liftPredicate M K f)) = (allPredicate M K body).compose f := allPredicateSubstitution M K body f
example (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (body : Map (environmentSpace M (K :: P) G) M.action.assertions)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) :
    existsPredicate M K (body.compose (liftPredicate M K f)) = (existsPredicate M K body).compose f := existsPredicateSubstitution M K body f
example (M : Scoped.SupportedModel S N) (h : History S N P G) (K : List (Ty S.arity))
    (a : Map (environmentSpace M P G) M.action.assertions)
    (b : Map (environmentSpace M (K :: P) G) M.action.assertions) :
    Entails M h a (allPredicate M K b) <-> Entails M (.predicate K h) (a.compose (dropPredicate M K)) b := entailsAllIff M h K a b
example (M : Scoped.SupportedModel S N) (h : History S N P G) (K : List (Ty S.arity))
    (a : Map (environmentSpace M P G) M.action.assertions)
    (b : Map (environmentSpace M (K :: P) G) M.action.assertions) :
    Entails M h (existsPredicate M K b) a <-> Entails M (.predicate K h) b (a.compose (dropPredicate M K)) := existsEntailsIff M h K b a

-- Actual semantic predicate binding, with an ownership witness.
private def nullaryBody (M : Scoped.SupportedModel S N) :
    Map (environmentSpace M [[]] []) M.action.assertions :=
  (Map.application (M.toModel.envSpace []) M.action.assertions).compose
    ((headPredicate M []).pair (Map.constant _ PUnit.unit))
example (M : Scoped.SupportedModel S N) (r : M.resources.pcm.Resource) :
    Not (((allPredicate M [] (nullaryBody M)).toFun (emptyValuation M,PUnit.unit)).predicate.toFun r) := by
  intro h
  exact h (Map.constant _ M.action.zero)
example (a : Name) :
    (((existsPredicate (scopedBagModel S N) [] (nullaryBody _)).toFun (emptyValuation _,PUnit.unit)).predicate.toFun (Bag.single a)) :=
  .intro (ownedPredicate S N a) rfl

-- A concrete name outside the model's signature support gives both outcomes.
private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
example : Legal (scopedBagModel sample [.base 0]) (.predicate [] (.fresh (.base 0) (.head []) .empty))
    (cons (ownedPredicate sample [.base 0] 1) (emptyValuation _)) (nameValue (S := sample) 1 (.base 0),PUnit.unit) := by
  exact laterOwnedPredicateLegal (.base 0) (.head []) 1 (by change Not (List.Mem 1 [0]); intro h; exact Nat.noConfusion (List.mem_singleton.mp h))
example : Not (Legal (scopedBagModel sample [.base 0]) (.fresh (.base 0) (.head []) (.predicate [] .empty))
    (cons (ownedPredicate sample [.base 0] 1) (emptyValuation _)) (nameValue (S := sample) 1 (.base 0),PUnit.unit)) := earlierOwnedPredicateIllegal (.base 0) (.head []) 1
end Logic.HigherOrder.Nominal.PredicateWorld.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Regression
open Logic.Nominal.Sets
open Logic.Nominal (Name Outside Bag)
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot Valuation)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q R : List (List (Ty S.arity))} {G H J : List (Ty S.arity)}

example (S : Signature) (N : List (Ty S.arity)) : PredicateParameters (scopedBagModel S N) := bagPredicateParameters S N
example (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) (a : Inductive.Positive.Formula S N G) :
    SupportedBy M.parameters (a.meaning M) := formulaSupported M symbols a
example (a : Name) (outside : Outside a [0]) : Not (PredicateParameters (hiddenNameModel S N a)) := hiddenSignatureFails a outside
example (a : Name) : Not (Fresh (hiddenNameModel S N a).action.assertions a
    (((closedObservation S N).meaning (hiddenNameModel S N a)).toFun PUnit.unit)) := closedObservationNotFresh a
example (a : Formula S N P G) : a.rename (fun i => i) = a := a.renameIdentity
example (a : Formula S N P G) (r : Renaming P Q) (q : Renaming Q R) :
    (a.rename r).rename q = a.rename (fun i => q (r i)) := a.renameComposition r q
example (a : Formula S N P G) (s : Substitution S G H) (t : Substitution S H J) :
    (a.substitute s).substitute t = a.substitute (Logic.HigherOrder.Quantified.composeSubstitution s t) := a.substituteComposition s t
example (a : Formula S N P G) (r : Renaming P Q) (s : Substitution S G H) :
    (a.rename r).substitute s = (a.substitute s).rename r := a.renameSubstitute r s
example (a : Formula S N P G) : a.replace (Replacement.identity P G) = a := a.replaceIdentity
example (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) (a : Formula S N P G) :
    SupportedBy M.parameters (a.meaning M) := a.supported M symbols
example (M : Scoped.SupportedModel S N) (a : Formula S N P G) (rho : Valuation M P) (env : Environment M.toModel G) :
    ((a.meaning M).toFun (rho,env)).predicate.toFun = a.interp M rho env := a.agreement M rho env
example (M : Scoped.SupportedModel S N) (a : Formula S N P G) (r : Replacement S N P Q G)
    (rho : Valuation M Q) (env : Environment M.toModel G) :
    (a.replace r).interp M rho env = a.interp M (r.valuation M rho env) env := Formula.interpReplace M a r rho env
example (M : Scoped.SupportedModel S N) {K} (a : Formula S N (K :: P) G) (v : Formula S N P (K ++ G))
    (rho : Valuation M P) (env : Environment M.toModel G) :
    (a.instantiatePredicate v).interp M rho env = a.interp M (cons ((v.abstract M).toFun (rho,env)) rho) env :=
  Formula.interpInstantiatePredicate M a v rho env
example (M : Scoped.SupportedModel S N) {K} (a : Formula S N (K :: P) G) (v : Formula S N P (K ++ G))
    (rho : Valuation M P) (env : Environment M.toModel G) (r : M.resources.pcm.Resource)
    (h : (Formula.allPred K a).interp M rho env r) : (a.instantiatePredicate v).interp M rho env r := Formula.allPredEliminate M a v rho env r h
example (M : Scoped.SupportedModel S N) {K} (a : Formula S N (K :: P) G) (v : Formula S N P (K ++ G))
    (rho : Valuation M P) (env : Environment M.toModel G) (r : M.resources.pcm.Resource)
    (h : (a.instantiatePredicate v).interp M rho env r) : (Formula.exPred K a).interp M rho env r := Formula.exPredIntroduce M a v rho env r h
example (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) : Preserves M h k (m.meaning M) := m.preserves M symbols
example (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H} (m : WorldMap h k) (a : Formula S N P G) :
    (m.apply a).meaning M = (a.meaning M).compose (m.meaning M) := m.applyMap M a
example (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : WorldMap h k) (n : WorldMap k l) (a : Formula S N P G) :
    ((m.compose n).apply a).meaning M = (n.apply (m.apply a)).meaning M := m.applyComposeMeaning M n a
example (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) {a b : Formula S N P G} (e : Entails M h (a.meaning M) (b.meaning M)) :
    Entails M k ((m.apply a).meaning M) ((m.apply b).meaning M) := m.applyEntails M symbols e
example {h : History S N P G} (a : Formula S N P G) : (WorldMap.identity h).apply a = a := WorldMap.applyIdentity a
example (s : Ty S.arity) :
    (Formula.all s (Examples.nullary .here : Formula S N [[]] [s,.base 0])).instantiatePredicate (Examples.captureName S N) =
      .all s (.fixed (.atom (.mk 0 1 (fun _ => .base 0)) (fun _ => .var (.there .here)))) := Examples.termCaptureAvoided s
example (v : Formula S N [] []) :
    (Formula.allPred [] (.tensor (Examples.nullary .here) (Examples.nullary (.there .here))) : Formula S N [[]] []).instantiatePredicate v =
      .allPred [] (.tensor (Examples.nullary .here) (v.rename (fun i => .there i))) := Examples.predicateCaptureAvoided v
example (allowed : List.Mem (TypeExpr.base 0) N) :
    Preserves (scopedBagModel S N) (.predicate [] (.fresh (.base 0) allowed .empty)) (.fresh (.base 0) allowed .empty)
      ((Examples.captureMap (S := S) allowed).meaning (scopedBagModel S N)) := Examples.captureMapLegal allowed
example (s : Ty S.arity) (allowed : List.Mem s N) (a : Name) (outside : Outside a [0]) :
    Not (Preserves (hiddenNameModel S N a) (.fresh s allowed (.predicate [] .empty)) (.fresh s allowed .empty)
      ((WorldMap.liftFresh s allowed (Examples.hiddenMap S N)).meaning (hiddenNameModel S N a))) := Examples.hiddenMapFreshFails s allowed a outside
example (M : Scoped.SupportedModel S N) (r : M.resources.pcm.Resource) :
    Not ((Formula.allPred [] (Examples.nullary .here) : Formula S N [] []).interp M (emptyValuation _) PUnit.unit r) := Examples.allPredicateFalse M r
example (a : Name) :
    (Formula.exPred [] (Examples.nullary .here) : Formula S N [] []).interp (scopedBagModel S N) (emptyValuation _) PUnit.unit (Bag.single a) :=
  Examples.existentialOwnership a
example (a : Name) : Not (forall r, (Examples.nullary .here : Formula S N [[]] []).interp (scopedBagModel S N)
    (cons (ownedPredicate S N a) (emptyValuation _)) PUnit.unit r ->
    (Formula.tensor (Examples.nullary .here) (Examples.nullary .here) : Formula S N [[]] []).interp (scopedBagModel S N)
      (cons (ownedPredicate S N a) (emptyValuation _)) PUnit.unit r) := Examples.duplicatedNullaryFails a

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
private def variableDepth {G : List (Ty sample.arity)} {s : Ty sample.arity} : Var G s -> Nat
  | .here => 0
  | .there v => variableDepth v + 1
#guard match (Formula.all (.base 0) (Examples.nullary .here : Formula sample [] [[]] [.base 0,.base 0])).instantiatePredicate
    (Examples.captureName sample []) with
  | .all _ (.fixed (.atom (.mk _ (Nat.succ _) _) args)) => match args 0 with | .var v => variableDepth v == 1 | _ => false
  | _ => false
#guard match (Formula.allPred [] (.tensor (Examples.nullary .here) (Examples.nullary (.there .here))) : Formula sample [] [[]] []).instantiatePredicate
    (.fixed .one) with
  | .allPred [] (.tensor (.pred .here _) (.fixed .one)) => true
  | _ => false
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.CompositionRegression
open Logic.HigherOrder.Quantified (composeSubstitution weakeningSubstitution)
open CompositionExamples
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q R T : List (List (Ty S.arity))} {G H J L K : List (Ty S.arity)}

-- General equations cover every constructor, including both predicate binders.
example (a : Formula S N P G) (r : Replacement S N P Q G) (q : Replacement S N Q R G) :
    (a.replace r).replace q = a.replace (Replacement.bind r q) := a.replaceComposition r q
example (a : Formula S N P G) (r : Replacement S N P Q G) (sigma : Substitution S G H) :
    (a.replace r).substitute sigma = (a.substitute sigma).replace (r.mapTerms sigma) := a.replaceSubstitute r sigma
example (a : Formula S N P G) (rho : Renaming P Q) (r : Replacement S N Q R G) :
    (a.rename rho).replace r = a.replace (Replacement.precompose rho r) := a.renameReplace rho r
example (a : Formula S N P G) (r : Replacement S N P Q G) (rho : Renaming Q R) :
    (a.replace r).rename rho = a.replace (Replacement.rename rho r) := a.replaceRename r rho
example (a : Formula S N P (K ++ G)) (args : Substitution S K G) (r : Replacement S N P Q G) :
    (a.openArguments args).replace r =
      (a.replace (r.mapTerms (captureArguments K G))).openArguments args := a.openReplace args r
example (a : Formula S N P G) (sigma : Substitution S G H) (r : Replacement S N P Q H)
    (tau : Substitution S H J) (q : Replacement S N Q R J) :
    (((a.substitute sigma).replace r).substitute tau).replace q =
      (a.substitute (composeSubstitution sigma tau)).replace (Replacement.compose r tau q) :=
  a.actionComposition sigma r tau q
example (r : Replacement S N P Q G) (q : Replacement S N Q R G) (u : Replacement S N R T G) :
    @Eq (Replacement S N P T G) (Replacement.bind (Replacement.bind r q) u)
      (Replacement.bind r (Replacement.bind q u)) := Replacement.bindAssociative r q u
example (r : Replacement S N P Q G) :
    @Eq (Replacement S N P Q G) (Replacement.bind (Replacement.identity P G) r) r := Replacement.bindLeftIdentity r
example (r : Replacement S N P Q G) :
    @Eq (Replacement S N P Q G) (Replacement.bind r (Replacement.identity Q G)) r := Replacement.bindRightIdentity r
example {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : WorldMap h k) (n : WorldMap k l) (a : Formula S N P G) :
    n.apply (m.apply a) = (m.compose n).apply a := m.applyComposition n a
example {h : History S N P G} {k : History S N Q H} {l : History S N R J} {v : History S N T L}
    (m : WorldMap h k) (n : WorldMap k l) (u : WorldMap l v) :
    ((m.compose n).compose u).SameSubstitution (m.compose (n.compose u)) := m.composeAssociative n u
example {h : History S N P G} {k : History S N Q H} (m : WorldMap h k) :
    ((WorldMap.identity h).compose m).SameSubstitution m := m.composeLeftIdentity
example {h : History S N P G} {k : History S N Q H} (m : WorldMap h k) :
    (m.compose (WorldMap.identity k)).SameSubstitution m := m.composeRightIdentity
example {h : History S N P G} {k : History S N Q H} {m n : WorldMap h k}
    (eq : m.SameSubstitution n) (a : Formula S N P G) : m.apply a = n.apply a := eq.apply a
example {h : History S N P G} {k : History S N Q H} (m : WorldMap h k)
    (a : Formula S N (K :: P) G) (value : Formula S N P (K ++ G)) :
    m.apply (a.instantiatePredicate value) =
      ((WorldMap.liftPredicate K m).apply a).instantiatePredicate ((m.liftArguments K).apply value) :=
  m.applyInstantiatePredicate a value
example {h : History S N P G} {k : History S N Q H} (m : WorldMap h k)
    (a : Formula S N P (K ++ G)) (args : Substitution S K G) :
    m.apply (a.openArguments args) =
      ((m.liftArguments K).apply a).openArguments (composeSubstitution args m.terms) := m.applyOpenArguments a args
example {h : History S N P G} {k : History S N Q H} {s} (m : WorldMap h k)
    (a : Formula S N P (s :: G)) (t : Term S G s) :
    m.apply (a.instantiateTerm t) = ((WorldMap.liftOrdinary s m).apply a).instantiateTerm (subst m.terms t) :=
  m.applyInstantiateTerm a t
example {h : History S N P G} {k : History S N Q H} {s} (m : WorldMap h k) (allowed : List.Mem s N)
    (a : Formula S N P G) :
    (WorldMap.liftFresh s allowed m).apply (a.substitute (weakeningSubstitution s)) =
      (m.apply a).substitute (weakeningSubstitution s) := m.applyLiftFresh s allowed a
example {h : History S N P G} {k : History S N Q H} (m : WorldMap h k) (a : Formula S N P G) :
    (WorldMap.liftPredicate K m).apply (a.rename (fun i => .there i)) =
      (m.apply a).rename (fun i => .there i) := m.applyLiftPredicate K a
example (a : Formula S N P G) (value : Formula S N P (K ++ G)) :
    (a.rename (fun i => .there i)).instantiatePredicate value = a := a.instantiatePredicateWeaken value
example {s} (a : Formula S N P G) (t : Term S G s) :
    (a.substitute (weakeningSubstitution s)).instantiateTerm t = a := a.instantiateTermWeaken t
example (s : Ty S.arity) :
    (Formula.pred .here (oneArgument (.var (.there .here))) : Formula S N [[s]] [s,s]).instantiatePredicate
      (mixedClosure S N s) = .all s (.allPred [] (.tensor (.pred .here noArguments)
        (.fixed (.equal (.var (.there (.there .here))) (.var (.there .here)))))) := mixedCapture s
example (s : Ty S.arity) :
    (Formula.pred .here (oneArgument (.var .here)) : Formula S N [[s]] [s]).instantiatePredicate
      (.fixed (.equal (.var .here) (.var .here))) = .fixed (.equal (.var .here) (.var .here)) := repeatedArgument s

private def sample : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
private def depth {G : List (Ty sample.arity)} {s : Ty sample.arity} : Var G s -> Nat
  | .here => 0
  | .there i => depth i + 1

-- A formal argument and a captured variable must remain distinct after both
-- kinds of binder; the inner predicate slot must remain the inner slot.
#guard match (Formula.pred .here (oneArgument (.var (.there .here))) : Formula sample [] [[.base 0]] [.base 0,.base 0]).instantiatePredicate
    (mixedClosure sample [] (.base 0)) with
  | .all _ (.allPred [] (.tensor (.pred .here _) (.fixed (.equal (.var a) (.var b))))) => depth a == 2 && depth b == 1
  | _ => false

-- Sequential predicate instantiation crosses both term and predicate binders.
private def outer : Formula sample [] [[]] [.base 0,.base 0] :=
  .all (.base 0) (.allPred [] (.tensor (.pred (.there .here) noArguments) (.pred .here noArguments)))
private def relay : Formula sample [] [[.base 0]] [.base 0,.base 0] :=
  .pred .here (oneArgument (.var (.there .here)))
private def relayMap : Replacement sample [] [[]] [[.base 0]] [.base 0,.base 0] :=
  fun i => match i with | .here => relay | .there j => nomatch j
private def closureMap : Replacement sample [] [[.base 0]] [] [.base 0,.base 0] :=
  fun i => match i with | .here => mixedClosure sample [] (.base 0) | .there j => nomatch j
private def observed : Formula sample [] [] [.base 0,.base 0] -> Bool
  | .all _ (.allPred [] (.tensor
      (.all _ (.allPred [] (.tensor (.pred .here _) (.fixed (.equal (.var a) (.var b))))))
      (.pred .here _))) => depth a == 3 && depth b == 2
  | _ => false
#guard observed ((outer.replace relayMap).replace closureMap)
#guard observed (outer.replace (Replacement.bind relayMap closureMap))
#guard match (Formula.pred .here (oneArgument (.var .here)) : Formula sample [] [[.base 0]] [.base 0]).instantiatePredicate
    (.fixed (.equal (.var .here) (.var .here))) with
  | .fixed (.equal (.var a) (.var b)) => depth a == 0 && depth b == 0
  | _ => false
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.CompositionRegression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Regression
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q R : List (List (Ty S.arity))} {G H J K : List (Ty S.arity)}

example {mode : Mode} {h : History S N P G} {g c} (p : Derives mode h g c) : Valid h g c := soundness p
example {h : History S N P G} {k : History S N Q H} {g c} (p : CutFree h g c) (m : WorldMap h k) :
    CutFree k (mapContext m g) (m.apply c) := p.substitute m
example {h : History S N P G} {k : History S N Q H} {g c} (p : CutFree h g c) (m : Action h k) :
    CutFree k (m.context g) (m.apply c) := p.action m
example {h : History S N P G} {g c} (p : CutFree h g c) : Provable h g c := p.ofCutFree .full
example (h : History S N P G) (a : Formula S N (K :: P) G) :
    CutFree h [] (.allPred K (.lolli a a)) := Examples.polymorphicIdentity h a
example (h : History S N P G) (a : Formula S N (K :: P) G) (value : Formula S N P (K ++ G)) :
    CutFree h [.allPred K a] (a.instantiatePredicate value) := Examples.universalElimination h a value
example (h : History S N P G) (a : Formula S N (K :: P) G) (value : Formula S N P (K ++ G)) :
    CutFree h [a.instantiatePredicate value] (.exPred K a) := Examples.existentialIntroduction h a value
example {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
    (p : CutFree (.predicate K h) (weakenPredicate K g) a) (value : Formula S N P (K ++ G)) :
    CutFree h g (a.instantiatePredicate value) := universalInstance p value
example {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} {c : Formula S N P G}
    (p : CutFree (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i)))
    (value : Formula S N P (K ++ G)) : CutFree h (a.instantiatePredicate value :: g) c := existentialInstance p value
example : CutFree (S := S) (N := N) .empty [Examples.polyIdentity S N]
    (.lolli (Examples.polyIdentity S N) (Examples.polyIdentity S N)) := Examples.impredicativeSelfInstance
example : Provable (S := S) (N := N) .empty []
    (.lolli (Examples.polyIdentity S N) (Examples.polyIdentity S N)) := Examples.impredicativeCut
example : CutFree (S := S) (N := N) .empty []
    (.lolli (Examples.polyIdentity S N) (Examples.polyIdentity S N)) := Examples.impredicativeCutFree
example : Not (Provable (S := S) (N := N) .empty [] (.fixed .zero)) := Examples.consistency
example : Not (Provable (S := S) (N := N) .empty [] (.allPred [] (Binding.Examples.nullary .here))) := Examples.noUniversalResource
example : Not (Provable (S := S) (N := N) (.predicate [] .empty) [Binding.Examples.nullary .here]
    (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := Examples.noDuplication
example : Not (Provable (S := S) (N := N) (.predicate [] .empty) [Binding.Examples.nullary .here] (.fixed .one)) := Examples.noDiscard

-- Term quantifiers retain their eigenvariable and witness rules in the new
-- judgment; arbitrary predicate instantiation has not restricted those rules.
example {s} (h : History S N P G) (a : Formula S N P (s :: G)) : CutFree h [] (.all s (.lolli a a)) := .allR (.lolliR .id)
example {s} (h : History S N P G) (a : Formula S N P (s :: G)) (t : Term S G s) :
    CutFree h [.all s a] (a.instantiateTerm t) := .allL t .id
example {s} (h : History S N P G) (a : Formula S N P (s :: G)) (t : Term S G s) :
    CutFree h [a.instantiateTerm t] (.ex s a) := .exR t .id
example {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : Action h k) (n : Action k l) (a : Formula S N P G) : n.apply (m.apply a) = (m.compose n).apply a :=
  m.applyComposition n a
example {h : History S N P G} (a : Formula S N P G) :
    Candidates.Represents (h := h) a (Candidates.proofCandidate a) := Candidates.proofRepresents a
example {h : History S N P G} (x : Candidates.Predicate h) : Candidates.Closed (Candidates.close x) := Candidates.closeClosed x
example {h : History S N P G} {I : Sort _} (x : I -> Candidates.Saturated h) :
    Candidates.Closed (Candidates.Saturated.intersection x).predicate := (Candidates.Saturated.intersection x).closed
example {h : History S N P G} {k : History S N Q H} {a : Formula S N P G} {x : Candidates.Saturated h}
    (represents : Candidates.Represents a x) (m : Action h k) :
    Candidates.Represents (m.apply a) (x.reindex m) := represents.reindex m
example (h : History S N P G) (r : Replacement S N Q P G) :
    Candidates.RepresentsReplacement r (Candidates.proofValuation h r) := Candidates.proofValuationRepresents h r
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutRegression
variable {S : Signature} {N : List (Ty S.arity)} {P Q G H K} {h : History S N P G}
example {g c} (p : Provable h g c) : CutFree h g c := cutElimination p
example {g d a c} (p : CutFree h g a) (q : CutFree h (a :: d) c) : CutFree h (g ++ d) c := cutAdmissible p q
example {g c} : Provable h g c <-> CutFree h g c := provableIffCutFree
example : CutFree (S := S) (N := N) .empty []
    (.lolli (Examples.polyIdentity S N) (Examples.polyIdentity S N)) := CutExamples.impredicative
example {g d a c} (value : Formula S N P (K ++ G))
    (p : CutFree (.predicate K h) (weakenPredicate K g) a)
    (q : CutFree h (a.instantiatePredicate value :: d) c) : CutFree h (g ++ d) c := CutExamples.universal value p q
example {g d a c} (value : Formula S N P (K ++ G)) (p : CutFree h g (a.instantiatePredicate value))
    (q : CutFree (.predicate K h) (a :: weakenPredicate K d) (c.rename (fun i => .there i))) :
    CutFree h (g ++ d) c := CutExamples.existential value p q
example {s g d a c} (t : Term S G s) (p : CutFree (.ordinary s h) (weakenTerm s g) a)
    (q : CutFree h (a.instantiateTerm t :: d) c) : CutFree h (g ++ d) c := CutExamples.termUniversal t p q
example {s g d a c} (t : Term S G s) (p : CutFree h g (a.instantiateTerm t))
    (q : CutFree (.ordinary s h) (a :: weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))) : CutFree h (g ++ d) c := CutExamples.termExistential t p q
example {g d a c} (p : CutFree h g (.bang a)) (q : CutFree h (.bang a :: .bang a :: d) c) :
    CutFree h (g ++ d) c := CutExamples.exponentialContraction p q
example {g a} (p : CutFree h g a) : CutFree h (g ++ [a]) (.tensor a a) := CutExamples.preserveSecondOccurrence p
example {k : History S N Q H} {g c} (p : Provable h g c) (m : Action h k) :
    CutFree k (m.context g) (m.apply c) := CutExamples.eliminateCutsAfterAction p m
example {k : History S N Q H} (a : Formula S N P G) (e : Candidates.Assignment k P G) (he : e.Represented) :
    Candidates.Represents (e.apply a) ((Candidates.interpretation a).eval e) := Candidates.interpretationRepresents a e he
example {T} {k : History S N Q H} (a : Formula S N P G) (r : Replacement S N P T G) (e : Candidates.Assignment k T G) :
    (Candidates.interpretation (a.replace r)).eval e = (Candidates.interpretation a).eval (e.replacement r) := Candidates.interpretationReplace a r e
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutRegression


namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.GenericRegression
open Logic.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {s : Ty S.arity}
variable {h : History S N P G} {allowed : List.Mem s N}
example (a b : Formula S N P (s :: G)) :
    CutFree h [.nabla s allowed (.lolli a b), .nabla s allowed a] (.nabla s allowed b) :=
  GenericExamples.sharedApplication a b
example (a b : Formula S N P (s :: G)) :
    CutFree h [.nabla s allowed a, .nabla s allowed b] (.nabla s allowed (.tensor a b)) :=
  GenericExamples.sharedTensor a b
example (a : Formula S N P (s :: G)) :
    CutFree h [] (.nabla s allowed (.lolli a a)) := GenericExamples.genericIdentity a
example (a : Formula S N P (s :: G)) :
    CutFree h [.nabla s allowed (.bang a)] (.nabla s allowed (.tensor a a)) := GenericExamples.sharedContraction a
example (a b : Formula S N P (s :: G)) :
    CutFree h [.nabla s allowed (.lolli a b), .nabla s allowed a, .nabla s allowed b]
      (.nabla s allowed (.tensor b b)) := GenericExamples.sharedCut a b
example {bodies : Context S N P (s :: G)} {g d : Context S N P G} {a c}
    (p : CutFree (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : CutFree (.fresh s allowed h) (a :: weakenTerm s d) (c.substitute (weakeningSubstitution s))) :
    CutFree h ((bodies.map (.nabla s allowed) ++ g) ++ d) c := GenericExamples.principalBlockCut p q
example (a : Formula S N P G) :
    CutFree h [a] (.nabla s allowed (a.substitute (weakeningSubstitution s))) := Derives.genericVacuousRight a
example (a : Formula S N P G) :
    CutFree h [.nabla s allowed (a.substitute (weakeningSubstitution s))] a := Derives.genericVacuousLeft a
example (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree (S := S) (N := N) .empty [Examples.polyIdentity S N]
      (.lolli (.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s)))
        (.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s)))) :=
  GenericExamples.impredicativeGenericInstance s allowed
example (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree (S := S) (N := N) .empty []
      (.lolli (.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s)))
        (.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s)))) :=
  GenericExamples.impredicativeGenericCut s allowed
example (s : Ty S.arity) (allowed : List.Mem s N) :
    Not (Provable (S := S) (N := N) (.predicate [] .empty)
      [.nabla s allowed ((Binding.Examples.nullary .here).substitute (weakeningSubstitution s))]
      (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := GenericExamples.noGenericDuplication s allowed
example (s : Ty S.arity) (allowed : List.Mem s N) :
    Not (Provable (S := S) (N := N) (.predicate [] .empty)
      [.nabla s allowed ((Binding.Examples.nullary .here).substitute (weakeningSubstitution s))] (.fixed .one)) :=
  GenericExamples.noGenericDiscard s allowed
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.GenericRegression


namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactRegression
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}
example {s} (t : Term S G s) : CutFree h [] (.fact (.equal t t)) := FactExamples.equality t
example {s} {t u : Term S G s} (p : Convert t u) : CutFree h [] (.fact (.equal t u)) := FactExamples.conversion p
example {s t} (allowed : List.Mem s N) (value : Term S G t) :
    CutFree (.fresh s allowed h) [] (.fact (.fresh allowed (.var .here) (weaken s value))) :=
  FactExamples.freshEarlier allowed value
example (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree h [] (.all s (.nabla s allowed (.fact (.fresh allowed (.var .here) (.var (.there .here)))))) :=
  FactExamples.allThenNabla s allowed
example (s : Ty S.arity) (allowed : List.Mem s N) :
    Not (Provable h [] (.nabla s allowed (.all s (.fact (.fresh allowed (.var (.there .here)) (.var .here)))))) :=
  FactExamples.nablaThenAllFails s allowed
example {s} (allowed : List.Mem s N) (t : Term S G s) :
    Not (Provable h [] (.fact (.fresh allowed t t))) := FactExamples.noSelfFreshness allowed t
example (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree h [] (.nabla s allowed (.ex s (.fact (.equal (.var .here) (.var (.there .here)))))) :=
  FactExamples.laterAlias s allowed
example (f : Equational.Fact S N G) (pf : HistoryProves h f) {g d c}
    (p : CutFree h g (.fixed .one)) (q : CutFree h d c) : CutFree h (g ++ d) c := FactExamples.factCut f pf p q
example {s} (t : Term S G s) :
    CutFree h [.allPred [] (Binding.Examples.nullary .here)] (.fact (.equal t t)) := FactExamples.quantifiedFactInstance t
example (s : Ty S.arity) :
    Not (Provable (S := S) (N := N) (.ordinary s (.predicate [] .empty))
      [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here]
      (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := FactExamples.noDuplicationFromEquality s
example {mode : Mode} {g c} (p : Derives mode h g c) : Candidates.Realizes h g c := candidateFundamental p
example {Q H} {k : History S N Q H} {e : Candidates.Assignment k P G}
    (admissible : e.Admissible h) {f : Equational.Fact S N G} (pf : HistoryProves h f) :
    HistoryProves k (f.substitute e.terms) := admissible.fact pf
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactRegression


namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFactRegression
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}
example {s} (t u : Term S G s) :
    CutFree h [.fact (.equal t u)] (.fact (.equal u t)) := by
  exact AssumedFactExamples.symmetry t u
example {s} (t u v : Term S G s) :
    CutFree h [.fact (.equal t u), .fact (.equal u v)] (.fact (.equal t v)) := by
  exact AssumedFactExamples.transitivity t u v
example {s t} (body : Term S (s :: G) t) (a b : Term S G s) :
    CutFree h [.fact (.equal a b)] (.fact (.equal (instantiate body a) (instantiate body b))) := by
  exact AssumedFactExamples.termCongruence body a b
example {s t} (allowed : List.Mem s N) (n : Term S G s) (a b : Term S G t) :
    CutFree h [.fact (.equal a b), .fact (.fresh allowed n a)] (.fact (.fresh allowed n b)) := by
  exact AssumedFactExamples.freshnessCongruence allowed n a b
example {s} (allowed : List.Mem s N) (a b : Term S G s)
    (g : Context S N P G) (c : Formula S N P G) :
    CutFree h (.fact (.equal a b) :: .fact (.fresh allowed a b) :: g) c := by
  exact AssumedFactExamples.conflict allowed a b g c
example (f : Equational.Fact S N G) : CutFree h [.fact f] (.tensor (.fact f) (.fact f)) := by
  exact AssumedFactExamples.copyFact f
example (f : Equational.Fact S N G) : CutFree h [.fact f] (.bang (.fact f)) := by
  exact AssumedFactExamples.promoteFact f
example {s} (a b : Term S G s) (p : Formula S N P G) :
    CutFree h [.fact (.equal a b), p] (.tensor (.fact (.equal b a)) p) := by
  exact AssumedFactExamples.retainResource a b p
example {s} (a b c : Term S G s) :
    CutFree h [.fact (.equal a b), .fact (.equal b c)]
      (.bang (.tensor (.fact (.equal a c)) (.fact (.equal a c)))) := by
  exact AssumedFactExamples.eliminateFactCut a b c
example {s} (a b : Term S G s) :
    CutFree h [.fact (.equal a b)] (.exPred [] (Binding.Examples.nullary .here)) := by
  exact AssumedFactExamples.predicateWitness a b
example {s t} (allowed : List.Mem s N) (a b : Term S (s :: G) t) :
    CutFree h [.nabla s allowed (.fact (.equal a b))] (.nabla s allowed (.fact (.equal b a))) := by
  exact AssumedFactExamples.genericSymmetry allowed a b
example (s : Ty S.arity) :
    Not (Provable (S := S) (N := N) (.ordinary s (.predicate [] .empty))
      [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here]
      (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := by
  exact AssumedFactExamples.noResourceCopy s
example (s : Ty S.arity) :
    Not (Provable (S := S) (N := N) (.ordinary s (.predicate [] .empty))
      [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here]
      (.bang (Binding.Examples.nullary .here))) := by
  exact AssumedFactExamples.noResourcePromotion s
example {s} (a b c : Term S G s) :
    AssumedFacts.CutFree (.mk h [.equal a b, .equal b c]) [] (.fact (.equal c a)) := by
  exact AssumedFactExamples.sideFactTransport a b c
example {s} (a b : Term S G s) :
    AssumedFacts.CutFree (AssumedFacts.World.base h) [.fact (.equal a b)] (.fact (.equal b a)) := by
  exact AssumedFactExamples.sideFactDischarge a b
example (w : AssumedFacts.World S N P G) {g d : Context S N P G} {a c}
    (p : AssumedFacts.CutFree w g a) (q : AssumedFacts.CutFree w (a :: d) c) :
    AssumedFacts.CutFree w (g ++ d) c := by
  exact AssumedFactExamples.sideFactCut w p q
example :
    Not (AssumedFacts.Provable (S := S) (N := N) (AssumedFacts.World.base .empty) [] (.fixed .zero)) := by
  exact AssumedFactExamples.sideFactConsistency
example {mode : Mode} {w : AssumedFacts.World S N P G} {g c}
    (p : AssumedFacts.Derives mode w g c) : AssumedFacts.Valid w g c := AssumedFacts.soundness p
example {w : AssumedFacts.World S N P G} {g c}
    (p : AssumedFacts.Provable w g c) : AssumedFacts.CutFree w g c := AssumedFacts.cutElimination p
example {Q H R J} {w : AssumedFacts.World S N P G} {v : AssumedFacts.World S N Q H}
    {u : AssumedFacts.World S N R J} (m : AssumedFacts.World.Map w v) (n : AssumedFacts.World.Map v u)
    {f : Equational.Fact S N G} (pf : w.Proves f) : u.Proves (f.substitute (m.compose n).scope.terms) :=
  (m.compose n).proves pf
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFactRegression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.EqualityRegression
open EqualityExamples (unaryArgs)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

example {s} (i : Inductive.Kernel.Predicate.Slot P [s]) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), .pred i (unaryArgs t)] (.pred i (unaryArgs u)) := by
  apply EqualityExamples.predicateRewrite <;> assumption

example {s} (i : Inductive.Kernel.Predicate.Slot P [s,s]) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), .pred i (Binding.appendSubstitution (unaryArgs t) (unaryArgs t))]
      (.pred i (Binding.appendSubstitution (unaryArgs u) (unaryArgs u))) := by
  apply EqualityExamples.repeatedArguments <;> assumption

example {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), body.instantiateTerm t] (body.instantiateTerm u) := by
  apply EqualityExamples.arbitraryContext <;> assumption

example {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), body.instantiateTerm u] (body.instantiateTerm t) := by
  apply EqualityExamples.reverseContext <;> assumption

example {s} (body : Formula S N P (s :: G)) {t u : Term S G s} (eq : Convert t u) :
    CutFree h [body.instantiateTerm t] (body.instantiateTerm u) := by
  apply EqualityExamples.conversion <;> assumption

example {s K} (body : Formula S N (K :: P) (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), (Formula.allPred K body).instantiateTerm t]
      ((Formula.allPred K body).instantiateTerm u) := by
  apply EqualityExamples.underPredicateBinder <;> assumption

example {s v} (body : Formula S N P (v :: s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), (Formula.all v body).instantiateTerm t]
      ((Formula.all v body).instantiateTerm u) := by
  apply EqualityExamples.underTermBinder <;> assumption

example {s v} (allowed : List.Mem v N) (body : Formula S N P (v :: s :: G))
    (t u : Term S G s) :
    CutFree h [.fact (.equal t u), (Formula.nabla v allowed body).instantiateTerm t]
      ((Formula.nabla v allowed body).instantiateTerm u) := by
  apply EqualityExamples.underGenericBinder <;> assumption

example {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), body.instantiateTerm t]
      (.tensor (body.instantiateTerm u) (.fixed .one)) := by
  apply EqualityExamples.eliminateRewriteCut <;> assumption

example {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal u t), body.instantiateTerm t] (body.instantiateTerm u) := by
  apply EqualityExamples.eliminateFactCutIntoRewrite <;> assumption

example {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    AssumedFacts.CutFree (.mk h [.equal t u]) [body.instantiateTerm t] (body.instantiateTerm u) := by
  apply EqualityExamples.sideWorldRewrite <;> assumption

example {s} (body : Formula S N P (s :: G)) (t u : Term S G s)
    {Q H} {k : History S N Q H} (m : WorldMap h k) :
    CutFree k (mapContext m [.fact (.equal t u), body.instantiateTerm t]) (m.apply (body.instantiateTerm u)) := by
  apply EqualityExamples.transportedRewrite <;> assumption

example (s : Ty S.arity) :
    Not (Provable (S := S) (N := N) (.ordinary s (.predicate [] .empty))
      [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here]
      (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := by
  apply EqualityExamples.noResourceCopy <;> assumption

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.EqualityRegression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Regression
open Inductive.Kernel.Predicate (Slot)
open EqualityExamples (unaryArgs)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Examples
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

example (i : Slot P []) : Positive (chainBody (S := S) (N := N) (G := G) i) := by
  apply Examples.chainPositive <;> assumption

example (a : Formula S N P G) : a.openArguments (K := []) noArgs = a := by
  apply Examples.openNil <;> assumption

example (i : Slot P []) (value : Formula S N P G) :
    fill (chainBody i) value = .plus (.fixed .one) (.tensor (.pred i noArgs) value) := by
  apply Examples.chainFill <;> assumption

example (i : Slot P []) : CutFree h [] (chain i) := by
  apply Examples.chainEmpty <;> assumption

example (i : Slot P []) : least (chainBody (S := S) (N := N) (G := G) i) = chain i := by
  apply Examples.chainLeast <;> assumption

example (i : Slot P []) : CutFree h [.pred i noArgs, chain i] (chain i) := by
  apply Examples.chainCons <;> assumption

example (i : Slot P []) (value : Formula S N P G)
    (base : CutFree h [] value) (next : CutFree h [.pred i noArgs, value] value) :
    CutFree h [chain i] value := by
  apply Examples.chainInduction <;> assumption

example (i : Slot P []) (value : Formula S N P G) {d : Context S N P G}
    (reuse : Reusable d) (base : CutFree h d value)
    (next : CutFree h (d ++ [.pred i noArgs, value]) value) :
    CutFree h (d ++ [chain i]) value := by
  apply Examples.chainInductionUnder <;> assumption

example : Positive (doubleNegative (S := S) (N := N) (P := P) (G := G)) := by
  apply Examples.doubleNegativePositive <;> assumption

example {mask : Mask P} {K} (i : Slot P K) (args : Substitution S K G)
    (active : mask i = true) : Not (@Variance S N P G @mask false (@Formula.pred S N P G K i @args)) := by
  apply Examples.negativeSlot <;> assumption

example {mask : Mask P} {K} (i : Slot P K) (args : Substitution S K G)
    (active : mask i = true) : Not (@Variance S N P G @mask true (.lolli (@Formula.pred S N P G K i @args) (.fixed .one))) := by
  apply Examples.negativeLolli <;> assumption

example : Not (Positive (Formula.lolli (.pred .here noArgs) (.fixed .one) : Operator S N P G [])) := by
  apply Examples.negativeRejected <;> assumption

example : Positive (quantifiedBody (S := S) (N := N) (P := P) (G := G)) := by
  apply Examples.quantifiedPositive <;> assumption

example {s} (allowed : List.Mem s N) : Positive (genericBody (S := S) (P := P) (G := G) allowed) := by
  apply Examples.genericPositive <;> assumption

example (s : Ty S.arity) : Positive (pathBody (S := S) (N := N) s) := by
  apply Examples.pathPositive <;> assumption

example (s : Ty S.arity) (k : History S N [[s,s]] [s]) (t : Term S [s] s) :
    CutFree k [(fill (pathBody s) (least (pathBody s))).openArguments (unaryArgs t)]
      (leastAt (pathBody s) (unaryArgs t)) /\
    CutFree k [leastAt (pathBody s) (unaryArgs t)]
      ((fill (pathBody s) (least (pathBody s))).openArguments (unaryArgs t)) := by
  apply Examples.pathFixedPoint <;> assumption

example (s : Ty S.arity) (k : History S N [[s,s]] [s]) :
    CutFree k [] (leastAt (pathBody s) (unaryArgs (.var .here))) := by
  apply Examples.pathEmpty <;> assumption

example {s} (value : Formula S N [[s,s]] [s,s]) (t u : Term S [s] s) :
    ((((value.substitute (underArguments [s] (captureArguments [s] [s]))).substitute
      (underArguments [s] (Logic.HigherOrder.Quantified.weakeningSubstitution s))).openArguments
        (unaryArgs (.var .here))).substitute
      (Logic.HigherOrder.Quantified.liftSubstitution s (appendSubstitution (unaryArgs t) Term.var))).substitute
        (Substitution.single u) = value.openArguments (unaryArgs u) := by
  apply Examples.pathRecursiveInstance <;> assumption

example {a b : Formula S N P G} (eq : a = b) : CutFree h [a] b := by
  apply Examples.identityOfEqual <;> assumption

example (s : Ty S.arity) (k : History S N [[s,s]] [s]) (t u : Term S [s] s) :
    CutFree k [edge t u, leastAt (pathBody s) (unaryArgs u)] (leastAt (pathBody s) (unaryArgs t)) := by
  apply Examples.pathCons <;> assumption

example : Positive (nestedBody (S := S) (N := N) (P := P) (G := G)) := by
  apply Examples.nestedPositive <;> assumption

example :
    CutFree h [(fill (nestedBody (S := S) (N := N) (P := P) (G := G)) (least nestedBody)).openArguments noArgs]
      (leastAt nestedBody noArgs) /\
    CutFree h [leastAt (nestedBody (S := S) (N := N) (P := P) (G := G)) noArgs]
      ((fill nestedBody (least nestedBody)).openArguments noArgs) := by
  apply Examples.nestedFixedPoint <;> assumption

example (i : Slot P []) : Positive (constantBody (S := S) (N := N) (G := G) i) := by
  apply Examples.constantPositive <;> assumption

example (i : Slot P []) (value : Formula S N P G) : fill (constantBody i) value = .pred i noArgs := by
  apply Examples.constantFill <;> assumption

example (i : Slot P []) : CutFree h [.pred i noArgs] (wrapped i) := by
  apply Examples.wrap <;> assumption

example (i : Slot P []) : CutFree h [wrapped i] (.pred i noArgs) := by
  apply Examples.unwrap <;> assumption

example : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [wrapped .here] (.fixed .one)) := by
  apply Examples.noInductiveDiscard <;> assumption

example : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [wrapped .here] (.tensor (wrapped .here) (wrapped .here))) := by
  apply Examples.noInductiveDuplication <;> assumption

example (i : Slot P []) : CutFree h [.pred i noArgs] (.pred i noArgs) := by
  apply Examples.eliminateInductiveCut <;> assumption

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Regression
open Inductive.Kernel.Predicate (Slot)
open Induction.Examples (noArgs openNil)
open EqualityExamples (unaryArgs)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Examples
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

example : Positive (seeded (S := S) (N := N) (P := P) (G := G)) := by
  apply Examples.seededPositive <;> assumption

example (values : Replacement S N [[], []] P G) :
    fill seeded values .here = values (.there .here) := by
  apply Examples.seededFillHead <;> assumption

example : CutFree h [] (leastAt seeded (.there .here) noArgs) := by
  apply Examples.seededTail <;> assumption

example : CutFree h [] (leastAt seeded .here noArgs) := by
  apply Examples.seededHead <;> assumption

example : Not (Provable (S := S) (N := N) .empty
    [leastAt seeded .here noArgs] (.fixed .zero)) := by
  apply Examples.noPartialFamilyInduction <;> assumption

example : Positive (cycle (S := S) (N := N) (P := P) (G := G)) := by
  apply Examples.cyclePositive <;> assumption

example {K} (i : Slot [[], []] K) (args : Substitution S K G) :
    CutFree h [leastAt cycle i args] (.fixed .zero) := by
  apply Examples.cycleZero <;> assumption

example : Not (Provable (S := S) (N := N) .empty [] (leastAt cycle .here noArgs)) := by
  apply Examples.noUnfoundedCycle <;> assumption

example (s : Ty S.arity) : Positive (heterogeneous (S := S) (N := N) s) := by
  apply Examples.heterogeneousPositive <;> assumption

example (s : Ty S.arity) (k : History S N [[]] [s]) (t : Term S [s] s) :
    CutFree k [(fill (heterogeneous s) (least (heterogeneous s)) (.there .here)).openArguments (unaryArgs t)]
      (leastAt (heterogeneous s) (.there .here) (unaryArgs t)) /\
    CutFree k [leastAt (heterogeneous s) (.there .here) (unaryArgs t)]
      ((fill (heterogeneous s) (least (heterogeneous s)) (.there .here)).openArguments (unaryArgs t)) := by
  apply Examples.heterogeneousFixedPoint <;> assumption

example (s : Ty S.arity) (k : History S N [[]] [s]) :
    CutFree k [] (leastAt (heterogeneous s) .here noArgs) := by
  apply Examples.heterogeneousEmpty <;> assumption

example : Positive (quantified (S := S) (N := N) (P := P) (G := G)) := by
  apply Examples.quantifiedPositive <;> assumption

example :
    CutFree h [(fill (quantified (S := S) (N := N) (P := P) (G := G)) (least quantified) .here).openArguments noArgs]
      (leastAt quantified .here noArgs) /\
    CutFree h [leastAt (quantified (S := S) (N := N) (P := P) (G := G)) .here noArgs]
      ((fill quantified (least quantified) .here).openArguments noArgs) := by
  apply Examples.quantifiedFixedPoint <;> assumption

example : CutFree h [] (leastAt seeded .here noArgs) := by
  apply Examples.eliminateFamilyCut <;> assumption

example : Positive (resource (S := S) (N := N) (G := G)) := by
  apply Examples.resourcePositive <;> assumption

example (values : Replacement S N [[], []] [[]] G) :
    fill resource values .here = .pred .here noArgs := by
  apply Examples.resourceFillHead <;> assumption

example (values : Replacement S N [[], []] [[]] G) :
    fill resource values (.there .here) = values .here := by
  apply Examples.resourceFillTail <;> assumption

example (k : History S N [[]] G) :
    CutFree k [.pred .here noArgs] (leastAt resource (.there .here) noArgs) := by
  apply Examples.wrapResource <;> assumption

example (k : History S N [[]] G) :
    CutFree k [leastAt resource (.there .here) noArgs] (.pred .here noArgs) := by
  apply Examples.unwrapResource <;> assumption

example : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [leastAt resource (.there .here) noArgs] (.fixed .one)) := by
  apply Examples.noFamilyDiscard <;> assumption

example : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [leastAt resource (.there .here) noArgs]
    (.tensor (leastAt resource (.there .here) noArgs) (leastAt resource (.there .here) noArgs))) := by
  apply Examples.noFamilyDuplication <;> assumption

example {s} (allowed : List.Mem s N) : Positive (generic (S := S) (P := P) (G := G) allowed) := by
  apply Examples.genericPositive <;> assumption

example {s} (allowed : List.Mem s N) :
    CutFree h [leastAt (generic allowed) .here noArgs]
      ((fill (generic allowed) (least (generic allowed)) .here).openArguments noArgs) := by
  apply Examples.genericUnfold <;> assumption

example : Positive (inner (S := S) (N := N) (P := P) (G := G)) := by
  apply Examples.innerPositive <;> assumption

example : Induction.Positive (nested (S := S) (N := N) (P := P) (G := G)) := by
  apply Examples.nestedPositive <;> assumption

example : CutFree h [(Induction.fill nested (Induction.least nested)).openArguments noArgs]
    (Induction.leastAt nested noArgs) := by
  apply Examples.nestedConstructor <;> assumption

example {R K} (b : Inductive.Positive.Family S N R) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [(fill (Legacy.translate b) (least (Legacy.translate b)) i).openArguments args]
      (leastAt (Legacy.translate b) i args) /\
    CutFree h [leastAt (Legacy.translate b) i args]
      ((fill (Legacy.translate b) (least (Legacy.translate b)) i).openArguments args) := by
  apply Examples.legacyFixedPoint <;> assumption

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Regression
open Inductive.Kernel.Predicate (Slot Valuation)
open Logic.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

example (w : Equational.World S N G) (a : Inductive.Positive.Formula S N G) :
    AssumedFacts.CutFree (world w) [embed a] (embed a) := by
  apply Examples.explicitCut <;> assumption

example (w : Equational.World S N G) (a c : Inductive.Positive.Formula S N G) :
    AssumedFacts.CutFree (world w) [embed a, embed c, embed c] (.tensor (embed a) (.tensor (embed c) (embed c))) := by
  apply Examples.multiplicity <;> assumption

example (w : Equational.World S N G) (s : Ty S.arity) (a : Inductive.Positive.Formula S N (s :: G)) :
    AssumedFacts.CutFree (world w) [] (.all s (.lolli (embed a) (embed a))) := by
  apply Examples.termUniversal <;> assumption

example (w : Equational.World S N G) (s : Ty S.arity) :
    AssumedFacts.CutFree (world w) [embed (.ex s .one)] (embed .one) := by
  apply Examples.existentialLeft <;> assumption

example (w : Equational.World S N G) {s} (allowed : List.Mem s N)
    (a b : Inductive.Positive.Formula S N (s :: G)) :
    AssumedFacts.CutFree (world w) [embed (.nabla s allowed a), embed (.nabla s allowed b)]
      (embed (.nabla s allowed (.tensor a b))) := by
  apply Examples.genericShared <;> assumption

example (w : Equational.World S N G) {s} (t u : Term S G s) :
    AssumedFacts.CutFree (world w) [embed (.equal t u)] (embed (.equal u t)) := by
  apply Examples.assumedEquality <;> assumption

example (w : Equational.World S N G) (p : Scoped.PredicateSymbol S)
    (args other : (i : Fin p.arity) -> Term S G (p.domain i))
    (eq : forall i, w.Proves (.equal (args i) (other i))) :
    AssumedFacts.CutFree (world w) [embed (.atom p args)] (embed (.atom p other)) := by
  apply Examples.atomicEquality <;> assumption

example (a : Inductive.Positive.Formula S N K) (w : Equational.World S N G) (args : Substitution S K G) :
    AssumedFacts.CutFree (world w) [embed (Inductive.Positive.substituteFormula args a)]
      (embed (Inductive.Positive.substituteFormula args (Inductive.Positive.continuationResult a))) := by
  apply Examples.continuationConstructor <;> assumption

example (a : Inductive.Positive.Formula S N K) (h : History S N P G) (args : Substitution S K G) :
    CutFree h [embed (.mu (Inductive.Positive.continuationFamily a) .here args)]
      (embed (Inductive.Positive.substituteFormula args a)) := by
  apply Examples.continuationInduction <;> assumption

example (a : Inductive.Positive.Formula S N K) (h : History S N P G) (args : Substitution S K G) :
    CutFree h [embed (.mu (Inductive.Positive.continuationFamily (Inductive.Positive.continuationResult a)) .here args)]
      (embed (Inductive.Positive.substituteFormula args (Inductive.Positive.continuationResult a))) := by
  apply Examples.nestedInduction <;> assumption

example (a : Inductive.Positive.Formula S N K) (h : History S N P G)
    (args : Substitution S K G) (i : Slot [K,K] K) :
    CutFree h [embed (.mu (Inductive.Positive.continuationCycle a) i args)]
      (embed (Inductive.Positive.substituteFormula args (Inductive.Positive.cycleInvariant a i))) := by
  apply Examples.simultaneousInduction <;> assumption

example : Not (Provable (S := S) (N := N) .empty [embed Inductive.Positive.token] (embed .one)) := by
  apply Examples.noDiscard <;> assumption

example : Not (Provable (S := S) (N := N) .empty [embed Inductive.Positive.token]
    (embed (.tensor Inductive.Positive.token Inductive.Positive.token))) := by
  apply Examples.noDuplication <;> assumption

example : Not (Provable (S := S) (N := N) .empty
    [embed (Inductive.Positive.continuationResult Inductive.Positive.token)] (embed .one)) := by
  apply Examples.noInductiveDiscard <;> assumption

example : Not (Provable (S := S) (N := N) .empty []
    (embed (.mu Inductive.Positive.emptyContinuation .here (identitySubstitution [])))) := by
  apply Examples.noUnfoundedInduction <;> assumption

example (n : Nat) (a : Inductive.Kernel.Formula S N K) :
    (Compiler.compile (P := P) (Inductive.Mutual.Lowering.Deep.towerSource n a)).isSome = true := by
  apply Examples.compilerTower <;> assumption

example : Not (Provable (S := S) (N := N) .empty
    [embed (Inductive.Positive.continuationResult Inductive.Positive.token)]
    (embed (.tensor (Inductive.Positive.continuationResult Inductive.Positive.token)
      (Inductive.Positive.continuationResult Inductive.Positive.token)))) := by
  apply Examples.noInductiveDuplication <;> assumption

example (a : Inductive.Positive.Formula S N K) (w : Equational.World S N G)
    (args other : Substitution S K G) (eq : Equational.SubstitutionsEqual w args other) :
    AssumedFacts.CutFree (world w) [embed (.mu (Inductive.Positive.continuationFamily a) .here args)]
      (embed (Inductive.Positive.substituteFormula other a)) := by
  apply Examples.inductionEqualArguments <;> assumption

example (s : Ty S.arity) (allowed : List.Mem s N) :
    (Compiler.compile (P := P) (Inductive.Mutual.Lowering.Deep.heterogeneous s allowed)).isSome = true := by
  apply Examples.compilerHeterogeneous <;> assumption

example : Compiler.compile (P := P)
    (Inductive.Mutual.Lowering.unsupportedTail : Inductive.Kernel.Predicate.Family.System S N [K,K]) = none := by
  apply Examples.compilerRejects <;> assumption

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.IntegrationRegression
open Inductive.Kernel.Predicate (Slot Valuation)
variable {S : Signature} {N : List (Ty S.arity)} {R P Q : List (List (Ty S.arity))}
variable {G H K : List (Ty S.arity)}

example (a : Inductive.Positive.Formula S N G) : Expanded (embed (P := P) a) := embedExpanded a

example (a : Inductive.Positive.Formula S N G) (sigma : Substitution S G H) :
    embed (P := P) (Inductive.Positive.substituteFormula sigma a) = (embed a).substitute sigma := embedSubstitution a sigma

example (a : Inductive.Positive.Formula S N G) (r : Replacement S N P Q G) :
    (embed a).replace r = embed a := embedReplace a r

example {sign} (a : Inductive.Positive.Pattern S N R sign G) (v : Inductive.Positive.Assignment S N R) :
    embed (P := P) (a.fill v) = (pattern a).replace (instantiate (values v)) := patternFill a v

example (b : Inductive.Positive.Family S N R) : Positive (bodies (P := P) (G := G) b) := bodiesPositive b

example {mode : Mode} {w : Equational.World S N G} {g c} (p : Inductive.Positive.Derives mode w g c) :
    AssumedFacts.CutFree (world w) (context g) (embed c) := derivation p

example {mode : Mode} {w : Equational.World S N G} {g c} (p : Inductive.Positive.Derives mode w g c) :
    AssumedFacts.Derives mode (world w) (context g) (embed c) := derivationMode p

example (M : Scoped.SupportedModel S N) (a : Inductive.Positive.Formula S N G)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    (embed a).interp M rho env = Inductive.Positive.interp M a env := embedMeaning M a rho env

example (M : Scoped.SupportedModel S N) (b : Inductive.Positive.Family S N R)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    @Eq (Valuation M R) (semanticLeast M rho env (bodies b)) (Inductive.Positive.familyLeast M b) := leastAgreement M b rho env

example (f : Inductive.Kernel.Predicate.Family.System S N R) (a : Compiler.Output S N R P)
    (compiled : Compiler.compile f = some (@a)) (i : Slot R K) : Expanded (a i) := Compiler.compileExpanded f a compiled i

example (M : Scoped.SupportedModel S N) (f : Inductive.Kernel.Predicate.Family.System S N R)
    (a : Compiler.Output S N R P) (compiled : Compiler.compile f = some (@a))
    (rho : Valuation M P) (i : Slot R K) (env : Environment M.toModel K) :
    (a i).interp M rho env = ((f.meaning M i).toFun env).predicate.toFun := Compiler.compileMeaning M f a compiled rho i env

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.IntegrationRegression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.ValidityRegression
variable {S : Signature} {N G : List (Ty S.arity)} {mode : Mode}
variable {w : Equational.World S N G} {g : Inductive.Positive.Context S N G} {c : Inductive.Positive.Formula S N G}

example (p : AssumedFacts.Derives mode (world w) (context g) (embed c))
    (M : Scoped.SupportedModel S N) (env : Environment M.toModel G)
    (legal : Equational.World.Legal M.toScopedModel w env) :
    forall r, Inductive.Positive.interpContext M g env r -> Inductive.Positive.interp M c env r :=
  translatedSoundness p M env legal

example (p : Inductive.Positive.Derives mode w g c)
    (M : Scoped.SupportedModel S N) (env : Environment M.toModel G)
    (legal : Equational.World.Legal M.toScopedModel w env) :
    forall r, Inductive.Positive.interpContext M g env r -> Inductive.Positive.interp M c env r :=
  sourceSoundness p M env legal

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.ValidityRegression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Regression
open Inductive.Kernel.Predicate (Slot Template Definition Valuation)
open Logic.HigherOrder.Quantified (identitySubstitution)
open Induction.Examples (noArgs openNil)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Examples
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

example (a : Inductive.Kernel.Formula S N K) : check (continuation a) = true := by
  apply Examples.continuationAccepted <;> assumption

example : (compile (P := P) (G := G)
    (Inductive.Mutual.Lowering.unsupportedTail : Inductive.Kernel.Predicate.Family.System S N [K,K]).body).isSome = true := by
  apply Examples.oldTailNowAccepted <;> assumption

example (n : Nat) :
    (signedTower (S := S) (N := N) (K := K) n).checkVariance (fun _ => true) true = true := by
  apply Examples.signedTowerPositive <;> assumption

example (n : Nat) : check (towerFamily (S := S) (N := N) (K := K) n) = true := by
  apply Examples.towerAccepted <;> assumption

example (n : Nat) : (compile (P := P) (G := G) (towerFamily (S := S) (N := N) (K := K) n)).isSome = true := by
  apply Examples.towerCompiled <;> assumption

example : Inductive.Mutual.Lowering.Deep.supported (signedTower (S := S) (N := N) (K := K) 1) = false := by
  apply Examples.oldRejectsSignedTower <;> assumption

example (n : Nat) (h : History S N P G) :
    CutFree h [] (call (towerFamily (K := []) n) .here noArgs) := by
  apply Examples.towerConstructor <;> assumption

example : compile (P := P) (G := G) (negative (S := S) (N := N) (K := K)) = none := by
  apply Examples.negativeRejected <;> assumption

example : compile (P := P) (G := G) (badTail (S := S) (N := N) (K := K)) = none := by
  apply Examples.badTailRejected <;> assumption

example : compile (P := P) (G := G) (badNested (S := S) (N := N) (K := K)) = none := by
  apply Examples.badNestedRejected <;> assumption

example (s : Ty S.arity) (allowed : List.Mem s N) :
    (compile (P := P) (G := G) (Inductive.Mutual.Lowering.Deep.heterogeneous s allowed).body).isSome = true := by
  apply Examples.heterogeneousCompiled <;> assumption

example : (compile (S := S) (N := N) (P := P) (G := G)
    (fun {J} (i : Slot [] J) => nomatch i)).isSome = true := by
  apply Examples.emptyCompiled <;> assumption

example (sigma : Substitution S [] []) :
    @Eq (Substitution S [] []) sigma (identitySubstitution []) := by
  apply Examples.emptySubstitution <;> assumption

example (h : History S N P []) : CutFree h [closed Inductive.Kernel.token] (call owned .here noArgs) := by
  apply Examples.ownedBuild <;> assumption

example (h : History S N P []) : CutFree h [call owned .here noArgs] (closed Inductive.Kernel.token) := by
  apply Examples.ownedEliminate <;> assumption

example : Not (Provable (S := S) (N := N) .empty [call owned .here noArgs] (.fixed .one)) := by
  apply Examples.ownedNoDiscard <;> assumption

example : Not (Provable (S := S) (N := N) .empty [call owned .here noArgs]
    (.tensor (call owned .here noArgs) (call owned .here noArgs))) := by
  apply Examples.ownedNoDuplication <;> assumption

example (h : History S N P []) : CutFree h [closed Inductive.Kernel.token] (closed Inductive.Kernel.token) := by
  apply Examples.ownedCut <;> assumption

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.CheckRegression
open Inductive.Kernel.Predicate (Slot)
open Induction.Examples (noArgs)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.CheckExamples
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

example : checkPositive (quantifiedBody (S := S) (N := N) (P := P) (G := G)) = true := by
  apply CheckExamples.quantifiedAccepted <;> assumption

example : checkPositive (negativeQuantifiedBody (S := S) (N := N) (P := P) (G := G)) = false := by
  apply CheckExamples.negativeQuantifiedRejected <;> assumption

example : Not (Positive (negativeQuantifiedBody (S := S) (N := N) (P := P) (G := G))) := by
  apply CheckExamples.negativeQuantifiedNoCertificate <;> assumption

example : checkPositive (localBody (S := S) (N := N) (P := P) (G := G)) = true := by
  apply CheckExamples.localAccepted <;> assumption

example (h : History S N P G) :
    CutFree h [(fill localBody (least localBody)).openArguments noArgs] (leastAt localBody noArgs) := by
  apply CheckExamples.localFold <;> assumption

example (i : Slot P []) : checkPositive (captured (S := S) (N := N) (G := G) i) = true := by
  apply CheckExamples.capturedAccepted <;> assumption

example : (Family.compile (familyBody (S := S) (N := N) (P := P) (G := G))).isSome = true := by
  apply CheckExamples.familyAccepted <;> assumption

example : Family.compile (badFamily (S := S) (N := N) (P := P) (G := G)) = none := by
  apply CheckExamples.badLaterEquationRejected <;> assumption

example : Not (Family.Positive (badFamily (S := S) (N := N) (P := P) (G := G))) := by
  apply CheckExamples.badLaterEquationNoCertificate <;> assumption

example (f : Inductive.Kernel.Predicate.Family.System S N P) :
    (Family.compile (Source.bodies (P := []) (G := G) f.body)).isSome = true := by
  apply CheckExamples.oldSourceAccepted <;> assumption

example (h : History S N P G) : CutFree h [Family.leastAt familyBody .here noArgs]
    (Family.leastAt familyBody .here noArgs) := by
  apply CheckExamples.checkedBodyCut <;> assumption

example (e : Source.Equations S N P) :
    Family.compile (Source.bodies (P := []) (G := G) e) = Source.compile e := by
  apply CheckExamples.sourceRoutesAgree <;> assumption

example (n : Nat) :
    Family.compile (Source.bodies (P := P) (G := G) (Source.Examples.towerFamily (S := S) (N := N) (K := K) n)) =
      some (Source.result (Source.Examples.towerFamily n) : Replacement S N [K] P G) := by
  apply CheckExamples.nonStrictTowerRoutes <;> assumption

example (s : Ty S.arity) (allowed : List.Mem s N) :
    checkPositive (allBinders (P := P) (G := G) s allowed) = true := by
  apply CheckExamples.allBindersAccepted <;> assumption

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.CheckRegression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Regression
open Inductive.Kernel.Predicate (Slot)
open Quantified.Induction
open Induction.Examples (noArgs)
variable {S : Signature} {N : List (Ty S.arity)} {R P G K}

example (h : History S N P G) (g : Context S N P G) (c : Formula S N P G)
    (valid : forall M : Model S N, M.toBase.Valid h g c) : CutFree h g c := by
  apply Examples.arbitrarySequent <;> assumption

example (h : History S N P G) (g : Context S N P G) (c : Formula S N P G)
    (valid : (Canonical.model S N).toBase.Valid h g c) : Provable h g c := by
  apply Examples.canonicalReflection <;> assumption

example (h : History S N P G) (a : Formula S N (K :: P) G) :
    Valid h [] (.allPred K (.lolli a a)) := by
  apply Examples.polymorphicIdentity <;> assumption

example : Valid (S := S) (N := N) .empty [Quantified.Examples.polyIdentity S N]
    (.lolli (Quantified.Examples.polyIdentity S N) (Quantified.Examples.polyIdentity S N)) := by
  apply Examples.impredicativeInstance <;> assumption

example (h : History S N P G) s (allowed : List.Mem s N) (a b : Formula S N P (s :: G)) :
    Valid h [.nabla s allowed a, .nabla s allowed b] (.nabla s allowed (.tensor a b)) := by
  apply Examples.sharedGeneric <;> assumption

example (h : History S N P G) (a b : Formula S N P G) :
    Valid h [a,b,b] (.tensor a (.tensor b b)) := by
  apply Examples.multiplicity <;> assumption

example (h : History S N P G) {s t} (allowed : List.Mem t N)
    (a : Formula S N (K :: P) (t :: s :: G)) (x y : Term S G s) :
    Valid h [.fact (.equal x y), (Formula.allPred K (.nabla t allowed a)).instantiateTerm x]
      ((Formula.allPred K (.nabla t allowed a)).instantiateTerm y) := by
  apply Examples.rewritingUnderBinders <;> assumption

example (M : Model S N) {Q H} {h : History S N P G} {k : History S N Q H} (m n : Action h k)
    (same : @Eq (Replacement S N P Q H) m.predicates n.predicates)
    (eq : forall {s} (v : Var G s), Convert (m.terms v) (n.terms v)) (x : (M.fiber h).Carrier) :
    (M.reindex m).map x = (M.reindex n).map x := by
  apply Examples.betaEtaReindexing <;> assumption

example (w : AssumedFacts.World S N P G) (g : Context S N P G) (c : Formula S N P G)
    (valid : SideValid w g c) : AssumedFacts.CutFree w g c := by
  apply Examples.sideWorld <;> assumption

example (M : Model S N) (h : History S N P G) (b : Family.Bodies S N R P G)
    (positive : Family.Positive b) (i : Slot R K) (args : Substitution S K G) :
    M.toBase.interp h (Family.leastAt b i args) = M.toBase.interp h ((Family.fill b (Family.least b) i).openArguments args) := by
  apply Examples.familyEquation <;> assumption

example (M : Model S N) (h : History S N P G) (b : Family.Bodies S N R P G)
    (v : Replacement S N R P G) (closed : M.FamilyClosed h b v) (i : Slot R K) (args : Substitution S K G) :
    (M.fiber h).le (M.toBase.interp h (Family.leastAt b i args)) (M.toBase.interp h ((v i).openArguments args)) := by
  apply Examples.localSemanticInduction <;> assumption

example (n : Nat) (h : History S N P G) :
    Valid h [] (Source.call (Source.Examples.towerFamily (K := []) n) .here noArgs) := by
  apply Examples.signedSourceTower <;> assumption

example : Not ((Canonical.model S N).toBase.Valid .empty [] (.fixed .zero)) := by
  apply Examples.bottomCountermodel <;> assumption

example : Not ((Canonical.model S N).toBase.Valid .empty []
    (.allPred [] (Binding.Examples.nullary .here))) := by
  apply Examples.universalCountermodel <;> assumption

example : Not ((Canonical.model S N).toBase.Valid (.predicate [] .empty)
    [Binding.Examples.nullary .here] (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := by
  apply Examples.duplicationCountermodel <;> assumption

example : Not ((Canonical.model S N).toBase.Valid (.predicate [] .empty)
    [Binding.Examples.nullary .here] (.fixed .one)) := by
  apply Examples.discardCountermodel <;> assumption

example (s : Ty S.arity) : Not ((Canonical.model S N).toBase.Valid (.ordinary s (.predicate [] .empty))
    [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here] (.bang (Binding.Examples.nullary .here))) := by
  apply Examples.pureFactCannotPromote <;> assumption

example : Not ((Canonical.model S N).toBase.Valid .empty
    [Source.call Source.Examples.owned .here noArgs]
    (.tensor (Source.call Source.Examples.owned .here noArgs) (Source.call Source.Examples.owned .here noArgs))) := by
  apply Examples.inductiveResourceCountermodel <;> assumption

example : Not ((Canonical.fiber (History.empty (S := S) (N := N))).unit =
    (Canonical.fiber (History.empty (S := S) (N := N))).least) := by
  apply Examples.canonicalNontrivial <;> assumption

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Regression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.ConservativityBoundary.Regression
variable {S : Signature} {N : List (Ty S.arity)}
variable {P : List (List (Ty S.arity))} {G : List (Ty S.arity)}

example (a : Inductive.Positive.Formula S N G) :
    Not (embed (P := P) a = witness) := witnessNotImage a

example (a : Inductive.Positive.Formula S N G) :
    Not (embed (P := P) a = unitInstance) := unitInstanceNotImage a

example (h : History S N P G) :
    CutFree h [.fixed .one] witness := witnessFromOne h

example (h : History S N P G) :
    CutFree h [witness] (.fixed .one) := witnessToOne h

example (h : History S N P G) :
    CutFree h [unitInstance] (.fixed .one) := unitInstanceProof h

example (h : History S N P G) :
    CutFree h [embed unitPoint] (embed Inductive.Positive.Formula.one) := translatedUnitViaWitness h

example (w : Equational.World S N G) :
    Inductive.Positive.CutFree w [unitPoint] .one := oldUnit w

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.ConservativityBoundary.Regression

namespace Logic.HigherOrder.Nominal.Inductive.Positive.Phase.UnrestrictedRegression
open Equational
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

example (b : Family S N P) :
    @Eq (Valuation S N P) (interpretFamily b (unrestrictedLeast (interpretFamily b)))
      (unrestrictedLeast (interpretFamily b)) := unrestrictedFamilyFixed b

example (b : Family S N P) {K G} (i : Slot P K) (w : World S N G)
    (args : Substitution S K G) (g : Context S N G)
    (member : unrestrictedLeast (interpretFamily b) i w args g) :
    CutFree w g (.mu b i args) := unrestrictedFamilyReflects b i w args g member

example (v : Assignment S N P) {K G} (i : Slot P K) (w : World S N G)
    (args : Substitution S K G) :
    unrestrictedLeast (interpretFamily (constantFamily v)) i w args
      [.mu (constantFamily v) i args] := unrestrictedConstantIdentity v i w args

example (v : Assignment S N P) : Stable (fun i => equalProof (v i)) := proofFamilyStable v

example (x : Valuation S N P) (hx : Stable x) :
    Below (unrestrictedLeast (fun _ => x)) x /\ Below x (unrestrictedLeast (fun _ => x)) :=
  unrestrictedConstant hx

end Logic.HigherOrder.Nominal.Inductive.Positive.Phase.UnrestrictedRegression

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tests
open Logic.HigherOrder.Examples
open Inductive.Kernel.Predicate (Slot)

private def nilArgs {G} : Substitution signature [] G := fun v => nomatch v
private def atom {G} : Formula signature [nat] [[]] G := .pred .here nilArgs
private def history : History signature [nat] [[]] [] := .predicate [] .empty
private theorem allowed : List.Mem nat [nat] := .head _
private def unit {P G} : Formula signature [nat] P G := .fixed .one

private def identity : Tree .free history [atom] atom := .id
private def duplicateContext : Tree .free history [atom, atom] (.tensor atom atom) := .tensorR .id .id
private def reordered : Tree .free history [atom, unit, atom] (.tensor atom atom) :=
  .exchange (.swap atom unit [atom]) (.oneL duplicateContext)
private def badPromotion : Tree .free history [atom] (.bang atom) := .promote .id
private def badWithPromotion : Tree .free history [.conj unit atom] (.bang atom) :=
  .promote (.withL2 .id)
private def goodPromotion : Tree .free history [.bang atom] (.bang atom) :=
  .promote (.derelict .id)
private def fullCut : Tree .full history [atom] atom := .cut .id .id
private def forbiddenCut : Tree .free history [atom] atom := .cut .id .id

example : identity.check = true := rfl
example : duplicateContext.check = true := rfl
example : reordered.check = true := rfl
example : badPromotion.check = false := rfl
example : badWithPromotion.check = false := rfl
example : goodPromotion.check = true := rfl
example : fullCut.check = true := rfl
example : fullCut.hasCut = true := rfl
example : forbiddenCut.check = false := rfl
example : forbiddenCut.hasCut = true := rfl
example : Exists fun q : Tree .free history [atom] atom => q.check = true /\ q.hasCut = false :=
  fullCut.cutFreeExists rfl

private def genericBody : Formula signature [nat] [[]] [nat] := atom
private def generic : Formula signature [nat] [[]] [] := .nabla nat allowed genericBody
private def sharedGeneric : Tree .free history [generic, generic] (.nabla nat allowed (.tensor atom atom)) :=
  .blockR (bodies := [genericBody, genericBody]) (g := []) (.tensorR (Gamma := [genericBody]) (Delta := [genericBody]) .id .id)
example : sharedGeneric.check = true := rfl
example : CutFree history [generic, generic] (.nabla nat allowed (.tensor atom atom)) := sharedGeneric.sound rfl

private def predicateIdentity : Formula signature [nat] [] [] :=
  .allPred [] (.lolli atom atom)
private def predicateIntroduction : Tree .free (.empty : History signature [nat] [] []) [] predicateIdentity :=
  .allPredR (.lolliR .id)
private def predicateInstance : Tree .free (.empty : History signature [nat] [] [])
    [predicateIdentity] (.lolli unit unit) := .allPredL unit .id
example : predicateIntroduction.check = true := rfl
example : predicateInstance.check = true := rfl

private def termIntroduction : Tree .free history [] (.all nat (.lolli atom atom)) := .allR (.lolliR .id)
private def termInstance : Tree .free history [.all nat unit] unit := .allL (numeral 0) .id
private def existsTerm : Tree .free history [] (.ex nat unit) := .exR (numeral 0) .oneR
example : termIntroduction.check = true := rfl
example : termInstance.check = true := rfl
example : existsTerm.check = true := rfl

private def x : Term signature [nat] nat := .var .here
private def freshHistory : History signature [nat] [] [nat] := .fresh nat allowed .empty
private def freshEvidence : FactTree freshHistory.terms [] (.fresh allowed x (weaken nat (numeral 0))) :=
  .history (.newest allowed .empty (numeral 0))
private def freshProof : Tree .free freshHistory [] (.fact (.fresh allowed x (weaken nat (numeral 0)))) :=
  .factR freshEvidence .oneR
example : freshProof.check = true := rfl

private def etaFunction : Term signature [.arrow nat nat] (.arrow nat nat) := .var .here
private def etaExpansion : Term signature [.arrow nat nat] (.arrow nat nat) :=
  .lam (.app (weaken nat etaFunction) (.var .here))
private def etaHistory : History signature [nat] [] [.arrow nat nat] := .ordinary (.arrow nat nat) .empty
private def etaProof : Tree .free etaHistory [] (.fact (.equal etaExpansion etaFunction)) :=
  .factR (.convert etaExpansion etaFunction) .oneR
example : etaProof.check = true := by
  change checkBetaEta etaExpansion etaFunction && true = true
  have eq : checkBetaEta etaExpansion etaFunction = true :=
    (checkBetaEta_iff etaExpansion etaFunction).mpr (Convert.eta (A := nat) (B := nat) etaFunction)
  rw [eq]
  rfl

private def badEquality : FactTree (S := signature) (N := [nat]) (.empty : Scoped.History _ _ []) []
    (.equal (numeral 0) (numeral 1)) := .convert _ _
private def badFact : Tree .free (.empty : History signature [nat] [] []) []
    (.fact (.equal (numeral 0) (numeral 1))) := .factR badEquality .oneR
example : badEquality.check = false :=
  (checkBetaEtaRejects _ _).mpr (numeralSeparation (by decide))

-- Pure equality assumptions can contradict freshness. This certificate
-- records the witness; it does not decide arbitrary theory consistency.
private def badFacts : List (Equational.Fact signature [nat] [nat]) :=
  [.equal x (numeral 0), .fresh allowed x (numeral 0)]
private def conflict : ConflictTree freshHistory.terms badFacts :=
  { sort := nat, allowed := allowed, term := x,
    evidence := .freshCongr (.convert x x) (.symm (.hyp .head)) (.hyp (.tail .head)) }
private def explosion : Tree .free freshHistory (badFacts.map Formula.fact) (.fixed .zero) :=
  .absurdFacts (g := []) conflict
private theorem conflictAccepted : conflict.check = true := by
  have reflexive : checkBetaEta x x = true := (checkBetaEta_iff x x).mpr (.refl x)
  simp only [ConflictTree.check, conflict, FactTree.check, reflexive, Bool.true_and]

-- Constructor adequacy holds for every saturated candidate and arbitrary
-- linear resources, not only for the cut-free or maximal candidate.
private def sideExplosion : Tree .full freshHistory (badFacts.map Formula.fact ++ [unit]) unit :=
  .absurdFacts (g := [unit]) conflict
example (candidate : Candidates.Saturated freshHistory unit) :
    candidate.predicate sideExplosion :=
  Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates.absurdFactsMember
    candidate conflict conflictAccepted
private def purePromotion : Tree .free freshHistory [Formula.fact (.equal x x)]
    (.bang (Formula.fact (.equal x x))) := .promote .id
example : purePromotion.check = true := rfl

-- Rewriting checks every source variable and retains the exact linear context.
private def rewriteBody : Formula signature [nat] [] [nat] := .fixed (.equal x x)
private def leftSub : Substitution signature [nat] [] := Substitution.single (numeral 0)
private def rightSub : Substitution signature [nat] [] := Substitution.single (numeral 1)
private def noPredicates : Replacement signature [nat] [] [] [] := fun i => nomatch i
private def rewriteFacts : List (Equational.Fact signature [nat] []) := [.equal (numeral 0) (numeral 1)]
private def rewriteEvidence : InstanceTree (.empty : History signature [nat] [] []) rewriteFacts
    ((rewriteBody.substitute leftSub).replace noPredicates)
    ((rewriteBody.substitute rightSub).replace noPredicates) :=
  .substitute rewriteBody leftSub rightSub noPredicates (fun v => match v with
    | .here => .hyp .head
    | .there no => nomatch no)
private def rewriteProof : Tree .free (.empty : History signature [nat] [] [])
    (rewriteFacts.map Formula.fact ++ [((rewriteBody.substitute leftSub).replace noPredicates)])
    ((rewriteBody.substitute rightSub).replace noPredicates) := .rewrite rewriteEvidence .id
example : rewriteEvidence.check = true := rfl
example : rewriteProof.check = true := rfl

-- Arbitrary malformed conversion claims are representable and rejected.
-- Rejection of one certificate does not refute other proofs of its sequent.
private def hiddenBadRewrite : InstanceTree (.empty : History signature [nat] [] []) [] unit unit :=
  .substitute (Formula.fixed (P := []) (G := [nat]) .one) leftSub rightSub noPredicates
    (fun v => match v with | .here => .convert _ _ | .there no => nomatch no)
private def badProofOfUnit : Tree .free (.empty : History signature [nat] [] []) [] unit :=
  .rewrite hiddenBadRewrite .oneR

example {S N m P G} {h : History S N P G} {g c} (p : Derives m h g c) :
    Exists fun q : Tree m h g c => q.check = true := complete p
example {S N P G} {h : History S N P G} {g c} (p : Tree .free h g c) (ok : p.check = true) :
    p.hasCut = false := p.freeHasNoCut ok

#eval do
  let accepted := [identity.check, duplicateContext.check, reordered.check, goodPromotion.check,
    fullCut.check, sharedGeneric.check, predicateIntroduction.check, predicateInstance.check,
    termIntroduction.check, termInstance.check, existsTerm.check, freshProof.check, etaProof.check,
    explosion.check, purePromotion.check, rewriteProof.check]
  unless accepted.all id do
    throw (IO.userError "quantified certificate rejected a valid regression")
  let rejected := [badPromotion.check, badWithPromotion.check, forbiddenCut.check,
    badFact.check, badProofOfUnit.check]
  if rejected.any id then
    throw (IO.userError "quantified certificate accepted an invalid regression")
  unless fullCut.hasCut && forbiddenCut.hasCut && !sharedGeneric.hasCut do
    throw (IO.userError "quantified certificate cut inspection failed")
  IO.println "Full typed quantified certificates passed 16 acceptance and 5 rejection cases."

-- Executable transport and reductions. The quantified witness deliberately
-- contains another predicate binder, so this is not first-order replacement.
private def predicateCut : Tree .full (.empty : History signature [nat] [] []) []
    ((Formula.lolli (atom (G := [])) atom).instantiatePredicate predicateIdentity) :=
  .cut (g := []) (d := []) (predicateIntroduction.reclassify .full) (.allPredL predicateIdentity .id)
private def termCut : Tree .full history []
    ((Formula.lolli (atom (G := [nat])) atom).instantiateTerm (numeral 0)) :=
  .cut (g := []) (d := []) (termIntroduction.reclassify .full) (.allL (numeral 0) .id)
private def existentialTermCut : Tree .full history [] unit :=
  .cut (g := []) (d := []) (existsTerm.reclassify .full) (.exL .id)
private def existentialPredicateCut : Tree .full (.empty : History signature [nat] [] []) [] unit :=
  .cut (g := []) (d := []) (.exPredR (K := []) (a := .fixed .one) predicateIdentity .oneR) (.exPredL .id)
private def tensorCut : Tree .full history [atom, atom] (.tensor atom atom) :=
  .cut (.tensorR .id .id) (.tensorL (.tensorR .id .id))
private def implicationCut : Tree .full history [atom] atom :=
  .cut (.lolliR .id) (.lolliL .id .id)
private def leftConjunctionCut : Tree .full history [atom] atom :=
  .cut (.withR .id .topR) (.withL1 .id)
private def rightConjunctionCut : Tree .full history [atom] atom :=
  .cut (.withR .topR .id) (.withL2 .id)
private def leftDisjunctionCut : Tree .full history [atom] atom :=
  .cut (.plusR1 (B := atom) .id) (.plusL .id .id)
private def rightDisjunctionCut : Tree .full history [atom] atom :=
  .cut (.plusR2 (A := atom) .id) (.plusL .id .id)
private def boxCut : Tree .full history [.bang atom] atom :=
  .cut (.promote (.derelict .id)) (.derelict .id)
private def unitCut : Tree .full history [] unit := .cut .oneR (.oneL .oneR)
private def identityLeftCut : Tree .full history [unit] unit := .cut .id (.oneL .oneR)
private def identityRightCut : Tree .full history [unit] unit := .cut (.oneL .oneR) .id
private def underBinder : Tree .full (.empty : History signature [nat] [] []) [] predicateIdentity :=
  .allPredR (.lolliR (.cut .id .id))
private def unitCommutation : Tree .full history [unit] unit :=
  .cut (.oneL .oneR) (.oneL .oneR)

private def closedFactCut : Tree .full history []
    (.fact (.equal (numeral 0) (numeral 0))) :=
  .cut (.factR (.convert (numeral 0) (numeral 0)) .oneR)
    (.facts (fs := [.equal (numeral 0) (numeral 0)]) (.hyp .head))

private def principalGenericCut : Tree .full history [] unit :=
  .cut (g := []) (d := [])
    (.blockR (s := nat) (allowed := allowed) (bodies := []) (g := []) .oneR)
    (.blockL (bodies := [unit]) (g := []) (.oneL .oneR))

private def openHistory : History signature [nat] [] [nat] := .ordinary nat .empty
private def openEquality : FactTree openHistory.terms [] (.equal x (numeral 0)) := .convert _ _
private def assignZero : WorldMap openHistory (.empty : History signature [nat] [] []) :=
  .assignTerm (numeral 0) (.identity .empty)
private def renamedFresh : WorldMap freshHistory (.ordinary nat freshHistory) :=
  .dropOrdinary freshHistory nat

example {S N m P G} {h : History S N P G} {g c} (p : Tree m h g c)
    {Q H} {k : History S N Q H} (map : WorldMap h k) (ok : p.check = true) :
    (p.transport map).tree.check = true := p.transportAccepted map ok
example {S N m P G} {h : History S N P G} {g c} (p : Tree m h g c)
    {Q H} {k : History S N Q H} (map : WorldMap h k) :
    (p.transport map).tree.hasCut = p.hasCut := p.transportHasCut map
example {S N P G} {h : History S N P G} {g c} (p : Tree .full h g c)
    (fuel : Nat) (ok : p.check = true) : (p.reduce fuel).val.check = true := p.reduceAccepted fuel ok

#eval do
  let transformed := [
    (sharedGeneric.transport (.identity history)).tree.check,
    (freshProof.transport renamedFresh).tree.check,
    (rewriteProof.transport (.identity .empty)).tree.check,
    (explosion.transport (.identity freshHistory)).tree.check,
    (purePromotion.transport (.identity freshHistory)).tree.check,
    (termIntroduction.transport (.identity history)).tree.check,
    (predicateIntroduction.transport (.identity .empty)).tree.check,
    (fullCut.transport (.identity history)).tree.check]
  unless transformed.all id do
    throw (IO.userError "certificate transport rejected accepted input")
  unless (fullCut.transport (.identity history)).tree.hasCut &&
      !(sharedGeneric.transport (.identity history)).tree.hasCut do
    throw (IO.userError "certificate transport changed cut presence")
  if openEquality.check || !(openEquality.world assignZero).val.check then
    throw (IO.userError "substitution failed to repair the open equality")
  if (fullCut.reclassify .free).check then
    throw (IO.userError "mode conversion hid an actual cut")
  unless (identity.reclassify .full).check do
    throw (IO.userError "mode conversion rejected a cut-free proof")
  let cutFreeResults := [
    (predicateCut.eliminateCutsWithin 3).isSome, (termCut.eliminateCutsWithin 3).isSome,
    (existentialTermCut.eliminateCutsWithin 3).isSome, (existentialPredicateCut.eliminateCutsWithin 3).isSome,
    (tensorCut.eliminateCutsWithin 3).isSome, (implicationCut.eliminateCutsWithin 3).isSome,
    (leftConjunctionCut.eliminateCutsWithin 3).isSome, (rightConjunctionCut.eliminateCutsWithin 3).isSome,
    (leftDisjunctionCut.eliminateCutsWithin 3).isSome, (rightDisjunctionCut.eliminateCutsWithin 3).isSome,
    (boxCut.eliminateCutsWithin 3).isSome, (unitCut.eliminateCutsWithin 3).isSome,
    (identityLeftCut.eliminateCutsWithin 3).isSome, (identityRightCut.eliminateCutsWithin 3).isSome,
    (underBinder.eliminateCutsWithin 3).isSome, ((identity.reclassify .full).eliminateCutsWithin 0).isSome,
    (unitCommutation.eliminateCutsWithin 8).isSome,
    (closedFactCut.eliminateCutsWithin 8).isSome, (principalGenericCut.eliminateCutsWithin 8).isSome]
  unless cutFreeResults.all id do
    throw (IO.userError "bounded certificate reduction failed a supported regression")
  if (predicateCut.eliminateCutsWithin 0).isSome ||
      ((badPromotion.reclassify .full).eliminateCutsWithin 8).isSome then
    throw (IO.userError "bounded certificate reduction falsely reported success")
  IO.println "Certificate transport passed 8 accepted cases; bounded reduction passed 19 success and 2 failure cases."

private def focusPosition {X : Type} {a : X} {xs rest} : Focus a xs rest -> Nat
  | .head => 0
  | .tail f => focusPosition f + 1

private def consumeUnit {P G} {h : History signature [nat] P G} {ctx}
    (p : Tree .full h ctx (unit (P := P) (G := G))) : Bool :=
  ((Tree.cut p (.oneL .oneR)).eliminateCutsWithin 16).isSome

private def focusFinishes {P G} {h : History signature [nat] P G} {g ds rest a c}
    (p : Tree .full h g a) (q : Tree .full h ds c) (f : Focus a ds rest) : Bool :=
  p.check && q.check && ((p.consumerCut q f).tree.eliminateCutsWithin 16).isSome

private def unitProducer : Tree .full history [unit] unit := .oneL .oneR
private def scopedUnitConsumer : Tree .full history [unit] (.all nat unit) :=
  .allR (.oneL .oneR)
private def predicateUnitConsumer : Tree .full history [unit] (.allPred [] unit) :=
  .allPredR (.oneL .oneR)
private def existentialSideConsumer : Tree .full history [.ex nat unit, unit] unit :=
  .exL (.oneL (.oneL .oneR))
private def predicateExistentialSideConsumer : Tree .full history [.exPred [] unit, unit] unit :=
  .exPredL (.oneL (.oneL .oneR))
private def genericRightSide : Tree .full history [.nabla nat allowed unit, unit]
    (.nabla nat allowed unit) :=
  .blockR (bodies := [unit]) (g := [unit]) (.oneL (.oneL .oneR))
private def genericLeftSide : Tree .full history [.nabla nat allowed unit, unit] unit :=
  .blockL (bodies := [unit]) (g := [unit]) (.oneL (.oneL .oneR))
private def tensorDuplicateConsumer : Tree .full history [unit, unit] (.tensor unit unit) :=
  .tensorR (.oneL .oneR) (.oneL .oneR)
private def implicationSideConsumer : Tree .full history [.lolli unit unit, unit, unit] unit :=
  .lolliL (.oneL .oneR) (.oneL (.oneL .oneR))
private def implicationIntroductionConsumer : Tree .full history [unit] (.lolli atom atom) :=
  .lolliR (.exchange (.swap atom unit []) (.oneL .id))
private def boxProducer : Tree .full history [.bang atom] (.bang atom) := .promote (.derelict .id)
private def boxWeakening : Tree .full history [.bang atom] unit := .weaken .oneR
private def boxContraction : Tree .full history [.bang atom] (.tensor atom atom) :=
  .contract (.tensorR (.derelict .id) (.derelict .id))
private def mixedBoxProducer : Tree .full history
    [.fact (.equal (numeral 0) (numeral 0)), .bang atom] (.bang atom) :=
  .promote (.factL (.equal (numeral 0) (numeral 0)) (.derelict .id))
private def promotionConsumer : Tree .full history [.bang atom] (.bang atom) := .promote (.derelict .id)
private def reflexiveFact : Equational.Fact signature [nat] [] := .equal (numeral 0) (numeral 0)
private def unitRewriteEvidence : InstanceTree history [reflexiveFact] unit unit :=
  .substitute (Formula.fixed (P := []) (G := [nat]) .one) leftSub leftSub (fun i => nomatch i)
    (fun v => match v with | .here => .convert _ _ | .there no => nomatch no)
private def rewriteSideConsumer : Tree .full history [.fact reflexiveFact, unit] unit :=
  .rewrite (fs := [reflexiveFact]) unitRewriteEvidence (.oneL .oneR)
private def absurdSideConsumer : Tree .full freshHistory (badFacts.map Formula.fact ++ [unit]) unit :=
  .absurdFacts conflict

#eval do
  let producerCases : List (Prod String Bool) := [
    ("tensorL", consumeUnit (h := history) (.tensorL (.oneL (.oneL .oneR)))),
    ("withL1", consumeUnit (h := history) (.withL1 (B := atom) (.oneL .oneR))),
    ("withL2", consumeUnit (h := history) (.withL2 (A := atom) (.oneL .oneR))),
    ("dereliction", consumeUnit (h := history) (.derelict (.oneL .oneR))),
    ("weakening", consumeUnit (h := history) (.weaken (A := atom) .oneR)),
    ("contraction", consumeUnit (h := history) (.contract (A := atom) (.weaken (.weaken .oneR)))),
    ("lolliL", consumeUnit (h := history) (.lolliL .oneR (.oneL .oneR))),
    ("plusL", consumeUnit (h := history) (.plusL (.oneL .oneR) (.oneL .oneR))),
    ("term allL", consumeUnit (h := history) (.allL (a := unit) (numeral 0) (.oneL .oneR))),
    ("term exL", consumeUnit (h := history) (.exL (s := nat) (g := []) (a := unit) (.oneL .oneR))),
    ("predicate allL", consumeUnit (h := history) (.allPredL (K := []) (a := unit) unit (.oneL .oneR))),
    ("predicate exL", consumeUnit (h := history) (.exPredL (K := []) (g := []) (a := unit) (.oneL .oneR))),
    ("shared-name blockL", consumeUnit (h := history) (.blockL (s := nat) (allowed := allowed)
      (bodies := [unit]) (g := []) (.oneL .oneR))),
    ("factL", consumeUnit (h := history) (.factL reflexiveFact .oneR)),
    ("contractFact", consumeUnit (h := history) (.contractFact reflexiveFact
      (.factL reflexiveFact (.factL reflexiveFact .oneR)))),
    ("absurdFacts", consumeUnit (h := freshHistory) (.absurdFacts (g := []) conflict))]
  for (label, passed) in producerCases do
    unless passed == true do throw (IO.userError ("producer commutation failed: " ++ label))
  let consumerCases : List (Prod String Bool) := [
    ("tensor left", focusFinishes unitProducer tensorDuplicateConsumer .head),
    ("tensor right occurrence", focusFinishes unitProducer tensorDuplicateConsumer (.tail .head)),
    ("duplicate exchange", focusFinishes unitProducer
      (.exchange (.swap unit unit []) tensorDuplicateConsumer) .head),
    ("lolli left premise", focusFinishes unitProducer implicationSideConsumer (.tail .head)),
    ("lolli right premise", focusFinishes unitProducer implicationSideConsumer (.tail (.tail .head))),
    ("lolli introduction", focusFinishes unitProducer implicationIntroductionConsumer .head),
    ("additive shared context", focusFinishes unitProducer (.withR unitProducer unitProducer) .head),
    ("term allR", focusFinishes unitProducer scopedUnitConsumer .head),
    ("predicate allR", focusFinishes unitProducer predicateUnitConsumer .head),
    ("term exL side", focusFinishes unitProducer existentialSideConsumer (.tail .head)),
    ("predicate exL side", focusFinishes unitProducer predicateExistentialSideConsumer (.tail .head)),
    ("shared-name blockR side", focusFinishes unitProducer genericRightSide (.tail .head)),
    ("shared-name blockL side", focusFinishes unitProducer genericLeftSide (.tail .head)),
    ("rewrite linear side", focusFinishes unitProducer rewriteSideConsumer (.tail .head)),
    ("contradiction linear side", focusFinishes (.oneL .oneR) absurdSideConsumer (.tail (.tail .head))),
    ("promotion", focusFinishes boxProducer promotionConsumer .head),
    ("box weakening", ((Tree.cut boxProducer boxWeakening).eliminateCutsWithin 16).isSome),
    ("box contraction", ((Tree.cut boxProducer boxContraction).eliminateCutsWithin 16).isSome),
    ("mixed reusable contraction", ((Tree.cut mixedBoxProducer boxContraction).eliminateCutsWithin 16).isSome)]
  for (label, passed) in consumerCases do
    unless passed == true do throw (IO.userError ("consumer/exponential reduction failed: " ++ label))
  let selected := (Permutation.swap (unit (P := [[]]) (G := [])) unit []).pullback (a := unit) .head
  unless focusPosition selected.selected == 1 do
    throw (IO.userError "exchange lost the identity of a duplicate occurrence")
  IO.println "Commuting reductions passed 16 producer and 19 consumer/exponential cases."

private def genericIdentity : Tree .full history [generic] generic :=
  .blockR (bodies := [genericBody]) (g := []) .id
private def manyGenericProducer : Tree .full history [.nabla nat allowed unit, .nabla nat allowed unit, unit]
    (.nabla nat allowed unit) :=
  .blockR (bodies := [unit, unit]) (g := [unit]) (.oneL (.oneL (.oneL .oneR)))
private def manyGenericRight : Tree .full history
    [.nabla nat allowed unit, .nabla nat allowed unit, .nabla nat allowed unit, unit]
    (.nabla nat allowed unit) :=
  .blockR (bodies := [unit, unit, unit]) (g := [unit]) (.oneL (.oneL (.oneL (.oneL .oneR))))
private def manyGenericLeft : Tree .full history
    [.nabla nat allowed unit, .nabla nat allowed unit, .nabla nat allowed unit, unit] unit :=
  .blockL (bodies := [unit, unit, unit]) (g := [unit]) (.oneL (.oneL (.oneL (.oneL .oneR))))
private def genericFreshBody : Formula signature [nat] [] [nat] :=
  .fact (.fresh allowed x (weaken nat (numeral 0)))
private def genericFreshProducer : Tree .full (.empty : History signature [nat] [] []) []
    (.nabla nat allowed genericFreshBody) :=
  .blockR (bodies := []) (g := []) (freshProof.reclassify .full)
private def genericFreshConsumer : Tree .full (.empty : History signature [nat] [] [])
    [.nabla nat allowed genericFreshBody] unit :=
  .blockL (bodies := [genericFreshBody]) (g := [])
    (.factL (.fresh allowed x (weaken nat (numeral 0))) .oneR)

private def factProducerWithResource : Tree .full history [unit] (.fact reflexiveFact) :=
  .factR (.convert (numeral 0) (numeral 0)) (.oneL .oneR)
private def factAssumptionProducer : Tree .full history [.fact reflexiveFact] (.fact reflexiveFact) :=
  .facts (fs := [reflexiveFact]) (.hyp .head)
private def factConsumer : Tree .full history [.fact reflexiveFact] (.fact reflexiveFact) :=
  .facts (fs := [reflexiveFact]) (.hyp .head)
private def duplicateFactConsumer : Tree .full history [.fact reflexiveFact, .fact reflexiveFact] (.fact reflexiveFact) :=
  .facts (fs := [reflexiveFact, reflexiveFact]) (.hyp (.tail .head))
private def factContractionConsumer : Tree .full history [.fact reflexiveFact]
    (.tensor (.fact reflexiveFact) (.fact reflexiveFact)) :=
  .contractFact reflexiveFact (.tensorR
    (.facts (fs := [reflexiveFact]) (.hyp .head)) (.facts (fs := [reflexiveFact]) (.hyp .head)))
private def factWeakeningConsumer : Tree .full history [.fact reflexiveFact, atom] atom :=
  .factL reflexiveFact .id
private def contradictoryAssumption : Tree .full freshHistory [.fact (.equal x (numeral 0))]
    (.fact (.equal x (numeral 0))) :=
  .facts (fs := [.equal x (numeral 0)]) (.hyp .head)

-- Regression for rewriting a producer's compound conclusion.
private def boxRewriteBody : Formula signature [nat] [] [nat] := .bang rewriteBody
private def boxRewriteEvidence : InstanceTree (.empty : History signature [nat] [] []) rewriteFacts
    ((boxRewriteBody.substitute leftSub).replace noPredicates)
    ((boxRewriteBody.substitute rightSub).replace noPredicates) :=
  .substitute boxRewriteBody leftSub rightSub noPredicates (fun v => match v with
    | .here => .hyp .head | .there no => nomatch no)
private def rewriteProducerBoundary : Tree .full (.empty : History signature [nat] [] [])
    (rewriteFacts.map Formula.fact) ((rewriteBody.substitute rightSub).replace noPredicates) :=
  .cut (.rewrite boxRewriteEvidence (.promote (.factR (.convert (numeral 0) (numeral 0)) .oneR)))
    (.derelict .id)

private def rewriteBoundaryCutFree : Tree .free (.empty : History signature [nat] [] [])
    (rewriteFacts.map Formula.fact) ((rewriteBody.substitute rightSub).replace noPredicates) :=
  .facts (fs := rewriteFacts) (.convert (numeral 1) (numeral 1))

example : rewriteProducerBoundary.check = true := by
  change (true && (true && (true && (checkBetaEta (numeral (G := []) 0) (numeral 0) && true)))) && true = true
  simp only [Bool.true_and, Bool.and_true, decide_true]
  exact (checkBetaEta_iff _ _).mpr (.refl _)
example : rewriteBoundaryCutFree.check = true := by
  change checkBetaEta (numeral (G := []) 1) (numeral 1) = true
  exact (checkBetaEta_iff _ _).mpr (.refl _)

#eval do
  let genericCases : List (Prod String Bool) := [
    ("generic principal elimination", (principalGenericCut.eliminateCutsWithin 16).isSome),
    ("shared predicate occurrence", focusFinishes genericIdentity (sharedGeneric.reclassify .full) (.tail .head)),
    ("generic middle occurrence, right", focusFinishes manyGenericProducer manyGenericRight (.tail .head)),
    ("generic middle occurrence, left", focusFinishes manyGenericProducer manyGenericLeft (.tail .head)),
    ("freshness body", ((Tree.cut genericFreshProducer genericFreshConsumer).eliminateCutsWithin 16).isSome)]
  for (label, passed) in genericCases do
    unless passed == true do throw (IO.userError ("principal generic cut failed: " ++ label))
  let pureCases : List (Prod String Bool) := [
    ("closed fact", (closedFactCut.eliminateCutsWithin 16).isSome),
    ("linear unit resource retained", focusFinishes factProducerWithResource factConsumer .head),
    ("finite fact composition", focusFinishes factAssumptionProducer factConsumer .head),
    ("first equal fact occurrence", focusFinishes factProducerWithResource duplicateFactConsumer .head),
    ("second equal fact occurrence", focusFinishes factProducerWithResource duplicateFactConsumer (.tail .head)),
    ("pure weakening with linear consumer", focusFinishes factProducerWithResource factWeakeningConsumer .head),
    ("closed evidence contraction", focusFinishes factProducerWithResource factContractionConsumer .head),
    ("assumed evidence contraction", focusFinishes factAssumptionProducer factContractionConsumer .head),
    ("rewrite equality prefix", focusFinishes factProducerWithResource rewriteSideConsumer .head),
    ("contradiction equality prefix", focusFinishes contradictoryAssumption absurdSideConsumer .head)]
  for (label, passed) in pureCases do
    unless passed == true do throw (IO.userError ("principal pure cut failed: " ++ label))
  let falseFact := Equational.Fact.equal (S := signature) (N := [nat]) (numeral 0) (numeral 1)
  let duplicateUses : FactTree (.empty : Scoped.History signature [nat] []) [falseFact, falseFact] falseFact :=
    .hyp (.tail .head)
  let firstSplice := badEquality.splice (.head : Focus falseFact [falseFact, falseFact] [falseFact]) duplicateUses
  let secondSplice := badEquality.splice (.tail .head : Focus falseFact [falseFact, falseFact] [falseFact]) duplicateUses
  unless firstSplice.val.check && !secondSplice.val.check do
    throw (IO.userError "fact splicing confused distinct occurrences of the same assumption")
  unless rewriteProducerBoundary.check && rewriteBoundaryCutFree.check do
    throw (IO.userError "rewrite regression and its direct cut-free proof must both be accepted")
  unless (rewriteProducerBoundary.eliminateCutsWithin 16).isSome do
    throw (IO.userError "boxed producer rewriting did not eliminate all cuts")
  IO.println "Principal generic cuts passed 5 cases; pure cuts passed 10 cases; boxed producer rewriting now terminates."


-- Producer rewriting: each connective is tested against its elimination.
private def simpleInstance (body : Formula signature [nat] [] [nat]) :
    InstanceTree (.empty : History signature [nat] [] []) rewriteFacts
      ((body.substitute leftSub).replace noPredicates) ((body.substitute rightSub).replace noPredicates) :=
  .substitute body leftSub rightSub noPredicates (fun v => match v with
    | .here => .hyp .head | .there no => nomatch no)
private def factZero : Tree .full (.empty : History signature [nat] [] []) []
    (.fact (.equal (numeral 0) (numeral 0))) := .factR (.convert _ _) .oneR
private def factOne : Tree .full (.empty : History signature [nat] [] []) []
    (.fact (.equal (numeral 1) (numeral 1))) := .factR (.convert _ _) .oneR
private def liftedRewriteBody : Formula signature [nat] [] [nat, nat] :=
  .fixed (.equal (.var (.there .here)) (.var (.there .here)))

private def rewrittenTensor := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.tensor rewriteBody rewriteBody)) (.tensorR factZero factZero))
  (.tensorL (.tensorR .id .id))
private def rewrittenConjunction := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.conj rewriteBody rewriteBody)) (.withR factZero factZero)) (.withL1 .id)
private def rewrittenLeftSum := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.plus rewriteBody rewriteBody)) (.plusR1 factZero)) (.plusL .id .id)
private def rewrittenRightSum := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.plus rewriteBody rewriteBody)) (.plusR2 factZero)) (.plusL .id .id)
private def rewrittenImplication := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.lolli rewriteBody rewriteBody)) (.lolliR .id)) (.lolliL factOne .id)
private def rewrittenUniversal : Tree .full (.empty : History signature [nat] [] [])
    (rewriteFacts.map Formula.fact) (.fact (.equal (numeral 1) (numeral 1))) := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.all nat liftedRewriteBody)) (.allR (g := []) (.factR (.convert _ _) .oneR)))
  (.allL (numeral 2) .id)
private def rewrittenExistential : Tree .full (.empty : History signature [nat] [] [])
    (rewriteFacts.map Formula.fact) (.fact (.equal (numeral 1) (numeral 1))) := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.ex nat liftedRewriteBody)) (.exR (numeral 2) factZero)) (.exL (g := []) (c := .fact (.equal (numeral 1) (numeral 1))) .id)
private def rewrittenPredicateUniversal : Tree .full (.empty : History signature [nat] [] [])
    (rewriteFacts.map Formula.fact) (.fact (.equal (numeral 1) (numeral 1))) := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.allPred [] (.fixed (.equal x x)))) (.allPredR (g := []) (.factR (.convert _ _) .oneR)))
  (.allPredL unit .id)
private def rewrittenPredicateExistential : Tree .full (.empty : History signature [nat] [] [])
    (rewriteFacts.map Formula.fact) (.fact (.equal (numeral 1) (numeral 1))) := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.exPred [] (.fixed (.equal x x)))) (.exPredR unit factZero)) (.exPredL (g := []) (c := .fact (.equal (numeral 1) (numeral 1))) .id)
private def rewrittenGeneric : Tree .full (.empty : History signature [nat] [] [])
    (rewriteFacts.map Formula.fact) (.fact (.equal (numeral 1) (numeral 1))) := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.nabla nat allowed liftedRewriteBody))
    (.blockR (bodies := []) (g := []) (.factR (.convert _ _) .oneR)))
  (.blockL (bodies := [.fixed (.equal (numeral 1) (numeral 1))]) (g := []) .id)
private def rewrittenUnit := Tree.cut (m := .full) (.rewrite (simpleInstance unit) .oneR) (.oneL .oneR)
private def rewrittenLeftRule := Tree.cut (m := .full)
  (.rewrite (simpleInstance boxRewriteBody) (.oneL (.promote factZero))) (.derelict .id)

-- A replacement may expose a connective and retain an earlier captured term.
private def capturedRewriteHistory : History signature [nat] [] [nat] := .ordinary nat .empty
private def capturedRewriteFacts : List (Equational.Fact signature [nat] [nat]) :=
  [.equal (numeral 0) (numeral 1)]
private def argumentBeta : Substitution signature [nat] [nat] := fun v => match v with
  | .here => .app (.lam (.var .here)) x
  | .there no => nomatch no
private def capturedLeft : Substitution signature [nat] [nat] := fun v => match v with
  | .here => numeral 0 | .there no => nomatch no
private def capturedRight : Substitution signature [nat] [nat] := fun v => match v with
  | .here => numeral 1 | .there no => nomatch no
private def capturedLabels : Replacement signature [nat] [[nat]] [] [nat] := fun i => match i with
  | .here => .bang (.fixed (.equal (.var .here) (.var (.there .here))))
  | .there no => nomatch no
private def capturedInstance : InstanceTree capturedRewriteHistory capturedRewriteFacts
    (((Formula.pred .here argumentBeta).substitute capturedLeft).replace capturedLabels)
    (((Formula.pred .here argumentBeta).substitute capturedRight).replace capturedLabels) :=
  .substitute (.pred .here argumentBeta) capturedLeft capturedRight capturedLabels (fun v => match v with
    | .here => .hyp .head | .there no => nomatch no)
private def capturedRewrite := Tree.cut (m := .full) (.rewrite capturedInstance (.promote .id)) (.derelict .id)

-- A rewritten compound identity needs the checked identity expansion.
private def rewrittenIdentityBoundary := Tree.cut (m := .full)
  (.rewrite (simpleInstance boxRewriteBody) (Tree.id (m := .full))) (.derelict .id)
private def rewrittenIdentityCutFree := Tree.rewrite (simpleInstance rewriteBody)
  (Tree.derelict (Tree.id (m := .free)))

private def rewriteFinishes {P G} {h : History signature [nat] P G} {g c} (p : Tree .full h g c) : Bool :=
  p.check && (p.eliminateCutsWithin 32).isSome

#eval do
  let cases : List (Prod String Bool) := [
    ("box", rewriteFinishes rewriteProducerBoundary),
    ("tensor", rewriteFinishes rewrittenTensor),
    ("conjunction", rewriteFinishes rewrittenConjunction),
    ("left sum", rewriteFinishes rewrittenLeftSum),
    ("right sum", rewriteFinishes rewrittenRightSum),
    ("implication", rewriteFinishes rewrittenImplication),
    ("term universal", rewriteFinishes rewrittenUniversal),
    ("term existential", rewriteFinishes rewrittenExistential),
    ("predicate universal", rewriteFinishes rewrittenPredicateUniversal),
    ("predicate existential", rewriteFinishes rewrittenPredicateExistential),
    ("generic", rewriteFinishes rewrittenGeneric),
    ("unit", rewriteFinishes rewrittenUnit),
    ("left rule", rewriteFinishes rewrittenLeftRule),
    ("captured replacement and beta argument", rewriteFinishes capturedRewrite)]
  for (label, accepted) in cases do
    unless accepted == true do throw (IO.userError ("producer rewriting failed: " ++ label))
  unless rewrittenIdentityBoundary.check && rewrittenIdentityCutFree.check && !rewrittenIdentityCutFree.hasCut do
    throw (IO.userError "rewritten identity boundary lost its accepted input or direct cut-free proof")
  unless (rewrittenIdentityBoundary.eliminateCutsWithin 32).isSome do
    throw (IO.userError "rewritten compound identity did not eliminate all cuts")
  IO.println "Producer rewrite reduction passed 14 cases and the rewritten compound identity."


private def rewrittenFactAssumption := Tree.cut (m := .full)
  (.rewrite (simpleInstance rewriteBody) (.facts (fs := [.equal (numeral 0) (numeral 0)]) (.hyp .head)))
  (.facts (fs := [.equal (numeral 1) (numeral 1)]) (.hyp .head))
private def rewrittenFactResource := Tree.cut (m := .full)
  (.rewrite (simpleInstance rewriteBody) (.factR (.convert _ _) (.oneL .oneR)))
  (.facts (fs := [.equal (numeral 1) (numeral 1)]) (.hyp .head))
-- A rewritten fact can expose a live cut that spends its unit premise.
-- All subsequent sweeps on that producer respect the same rank bound.
private def unitPayment : Tree .full (.empty : History signature [nat] [] [])
    [unit, .fact (.equal (numeral 0) (numeral 1))] (.fact (.equal (numeral 0) (numeral 1))) :=
  .cut (.oneL .oneR) (.oneL (.facts (fs := rewriteFacts) (.hyp .head)))

example (n : Nat) : ProducerDescent.rank (unitPayment.reduce n).val.shape <=
    ProducerDescent.rank unitPayment.shape :=
  RewriteDescent.paymentBound unitPayment rfl
    (.intro (.intro rfl (.intro 1 rfl)) (.intro trivial trivial)) n

example : (rewrittenFactResource.reduce 1).val.hasCut = true := rfl

example {d c} (q : Tree .full (.empty : History signature [nat] [] [])
    (.fact (.equal (numeral 1) (numeral 1)) :: d) c) (aq : q.check = true) (fq : q.hasCut = false) :
    let p := Tree.rewrite (simpleInstance rewriteBody) factZero
    (p.shape.interact q.shape).AllCuts (RewriteDescent.Below p.shape) :=
  RewriteDescent.belowInteraction (.rewrite (simpleInstance rewriteBody) factZero) q
    (n := 1) (t := .factR .oneR) rfl (fun no => no) rfl aq fq

example (n : Nat) : RewriteDescent.Drops (demand rewriteBody) n .id :=
  RewriteDescent.identityDrops rewriteBody (fun no => no (.inl rfl)) n

-- Expanding a compound identity and exposing a lambda still require more.
example : RewriteDescent.Blocked (demand boxRewriteBody) (.rewrite 2 .id) := by
  intro eq
  rcases eq with bad | bad <;> cases bad

example : RewriteDescent.Blocked (demand (.lolli rewriteBody rewriteBody))
    (.rewrite 3 (.rewrite 2 (.lolliR .id))) := trivial

private def rewrittenFreshness := Tree.cut (m := .full)
  (.rewrite (simpleInstance (.fixed (.fresh nat allowed x x)))
    (.facts (fs := [.fresh allowed (numeral 0) (numeral 0)]) (.hyp .head)))
  (.facts (fs := [.fresh allowed (numeral 1) (numeral 1)]) (.hyp .head))
private def rewrittenExistentialLeft := Tree.cut (m := .full)
  (.rewrite (simpleInstance boxRewriteBody)
    (.exL (s := nat) (g := []) (a := unit)
      (.oneL (.promote (.factR (.convert (numeral 0) (numeral 0)) .oneR))))) (.derelict .id)
private def rewrittenPredicateLeft := Tree.cut (m := .full)
  (.rewrite (simpleInstance boxRewriteBody)
    (.exPredL (K := []) (g := []) (a := unit)
      (.oneL (.promote (.factR (.convert (numeral 0) (numeral 0)) .oneR))))) (.derelict .id)
private def rewrittenGenericLeft := Tree.cut (m := .full)
  (.rewrite (simpleInstance boxRewriteBody)
    (.blockL (s := nat) (allowed := allowed) (bodies := [unit]) (g := [])
      (.oneL (.promote (.factR (.convert (numeral 0) (numeral 0)) .oneR))))) (.derelict .id)

#eval do
  let shapes : List (Formula signature [nat] [] []) := [
    unit, .fixed .top, .fixed .zero, .tensor unit unit, .lolli unit unit,
    .conj unit unit, .plus unit unit, .bang unit, .all nat unit, .ex nat unit,
    .allPred [] unit, .exPred [] unit, .nabla nat allowed unit]
  for shape in shapes do
    let expanded := Tree.expandIdentity (.empty : History signature [nat] [] []) shape
    unless expanded.tree.check && !expanded.tree.hasCut do
      throw (IO.userError "identity expansion failed")
  let cases : List (Prod String Bool) := [
    ("fact assumption", rewriteFinishes rewrittenFactAssumption),
    ("fact resource consumed once", rewriteFinishes rewrittenFactResource),
    ("freshness congruence", rewriteFinishes rewrittenFreshness),
    ("existential left", rewriteFinishes rewrittenExistentialLeft),
    ("predicate existential left", rewriteFinishes rewrittenPredicateLeft),
    ("generic left", rewriteFinishes rewrittenGenericLeft)]
  for (label, passed) in cases do
    unless passed == true do throw (IO.userError ("rewrite evidence/scope failed: " ++ label))
  IO.println "Identity expansion passed 13 shapes; fact and scoped rewrites passed 6 cases."

-- This accepted residual formerly blocked at promotion because [one] is not
-- reusable. The resource proof must be factored outside promotion.
private def factPromotionResource := Tree.cut factProducerWithResource (.promote .id)
#eval do
  unless factPromotionResource.check && (factPromotionResource.eliminateCutsWithin 32).isSome do
    throw (IO.userError "closed fact evidence did not cross promotion with its resource retained")
  IO.println "Pure fact promotion retains its producer resource and terminates."

private def cutFreeRewrite := Tree.rewrite (m := .full)
  (simpleInstance (.lolli rewriteBody rewriteBody)) (.lolliR .id)

example (fuel : Nat) : (cutFreeRewrite.reduce fuel).val = cutFreeRewrite :=
  cutFreeRewrite.reduceCutFree fuel rfl

#eval do
  unless cutFreeRewrite.check && !cutFreeRewrite.hasCut && !cutFreeRewrite.sweep.val.hasCut do
    throw (IO.userError "cut-free rewrite changed during a sweep")
  unless (cutFreeRewrite.eliminateCutsWithin 0).isSome && (cutFreeRewrite.eliminateCutsWithin 32).isSome do
    throw (IO.userError "extra fuel lost a cut-free certificate")
  IO.println "Cut-free early stopping preserves success with extra fuel."


-- Exact termination criteria for the current guarded sweep strategy.
private def rejectedLoop : Tree .full history [atom] unit :=
  .cut (.promote .id) (.weaken .oneR)
example : rejectedLoop.check = false := rfl
example : rejectedLoop.sweep.val = rejectedLoop := rfl
example : Not (Terminates rejectedLoop) := selfLoopNotTerminates rejectedLoop rfl rfl
private def polymorphicSource : Tree .full (.empty : History signature [nat] [] []) [] predicateIdentity :=
  .allPredR (.lolliR .id)
private def polymorphicConsumer : {q : Tree .full (.empty : History signature [nat] [] [])
    [predicateIdentity] predicateIdentity // q.check = true} := by
  have inner : {q : Tree .full (.empty : History signature [nat] [] [])
      [.lolli predicateIdentity predicateIdentity] predicateIdentity // q.check = true} :=
    .mk (.lolliL polymorphicSource .id) rfl
  have adjusted : {q : Tree .full (.empty : History signature [nat] [] [])
      [(Formula.lolli atom atom).instantiatePredicate predicateIdentity] predicateIdentity // q.check = true} := by
    have inst : atom.instantiatePredicate predicateIdentity = predicateIdentity := by
      change predicateIdentity.substitute Term.var = predicateIdentity
      exact predicateIdentity.substituteIdentity
    change {q : Tree .full (.empty : History signature [nat] [] [])
      [.lolli (atom.instantiatePredicate predicateIdentity) (atom.instantiatePredicate predicateIdentity)] predicateIdentity //
      q.check = true}
    rw [inst]
    exact inner
  exact .mk (.allPredL predicateIdentity adjusted.val) adjusted.property
private def polymorphicSelfApplication : Tree .full (.empty : History signature [nat] [] []) [] predicateIdentity :=
  .cut polymorphicSource polymorphicConsumer.val
example : polymorphicSelfApplication.check = true := by
  change (true && true) && polymorphicConsumer.val.check = true
  rw [polymorphicConsumer.property]
  rfl
-- This is a runtime instance, not a general predicate-substitution
-- termination theorem. The witness is the quantified formula itself.
#eval do
  unless polymorphicSelfApplication.check && (polymorphicSelfApplication.eliminateCutsWithin 32).isSome do
    throw (IO.userError "impredicative self-instantiation did not eliminate all cuts")
  unless !(rejectedLoop.eliminateCutsWithin 32).isSome do
    throw (IO.userError "a rejected looping certificate passed the bounded API")
  IO.println "Termination contracts cover accepted output, a rejected self-loop and impredicative self-instantiation."
-- Every case below runs without a fuel bound or a strategy termination proof.
private def totalPasses {P G} {h : History signature [nat] P G} {g c} (p : Tree .full h g c) : Bool :=
  match p.tryEliminateCuts with
  | none => false
  | some q => q.val.check && !q.val.hasCut

-- Force the search to make progress with an unproductive fast path.
-- Trial zero only reconstructs oneR, which cannot prove top.
private def searchTop : Witness.CutFreeTree history [] (.fixed .top) :=
  Witness.seek (Witness.trial history [] (.fixed .top)) (fun (_ : Unit) => .inr ()) 0
    (Witness.reachable (.intro (.mk .topR (.intro rfl rfl)))) ()

private def keyPasses {P G} {h : History signature [nat] P G} {g c} (p : Tree .full h g c) : Bool :=
  let n := Witness.emit (Witness.putTree p) 0
  match Witness.getTree .full h g c (Witness.enumerate n) with
  | some q => q.check && (q.hasCut == p.hasCut)
  | none => false

#eval do
  if (Witness.trial history [] (.fixed .top) 0).isSome ||
      !searchTop.val.check || searchTop.val.hasCut then
    throw (IO.userError "search failed to advance past a mismatched goal")
  let l : Tree .free history [unit] unit := .oneL .oneR
  let r : Tree .free history [unit, unit] (.tensor unit unit) := .tensorR .id .id
  let joined := l.cutTotal r rfl rfl
  unless joined.val.check && !joined.val.hasCut do
    throw (IO.userError "single cut lost duplicate resources")
  let cases := [totalPasses polymorphicSelfApplication, totalPasses capturedRewrite,
    totalPasses rewrittenIdentityBoundary, totalPasses rewrittenGenericLeft,
    totalPasses rewrittenFreshness, totalPasses factPromotionResource,
    totalPasses (Tree.cut manyGenericProducer manyGenericLeft),
    totalPasses (Tree.cut genericFreshProducer genericFreshConsumer),
    totalPasses cutFreeRewrite, keyPasses capturedRewrite, keyPasses genericFreshProducer,
    keyPasses polymorphicSelfApplication, keyPasses absurdSideConsumer]
  unless cases.all id && !rejectedLoop.tryEliminateCuts.isSome do
    throw (IO.userError "total cut elimination, key round trip or rejection failed")
  IO.println "Total certificate elimination passed mixed cuts, forced search, evidence decoding and rejection."

example : Terminates fullCut := .intro 1 rfl
example : Acc Next fullCut := terminatesAccessible _ (.intro 1 rfl)
example (more : Nat) : fullCut.eliminateCutsWithin (1 + more) = fullCut.eliminateCutsWithin 1 :=
  eliminateCutsWithinStable fullCut 1 more ((eliminateCutsWithinSome_iff fullCut 1).mpr (.intro rfl rfl))

-- Candidate reflection concerns the actual proof tree, including cuts.
private def identityChain : Nat -> Tree .full history [atom] atom
  | 0 => .id
  | n + 1 => .cut .id (identityChain n)

private theorem identityChainAccepted (n : Nat) : (identityChain n).check = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem identityChainTerminates (n : Nat) : Terminates (identityChain n) := by
  induction n with
  | zero => exact terminatesOfCutFree .id rfl
  | succ n ih => exact (terminatesCutLeftIdentity_iff (identityChain n)).mpr ih

private def atomCandidate := Candidates.terminatingCandidate history atom
private theorem chainMember (n : Nat) : atomCandidate.predicate (identityChain n) :=
  .intro (identityChainAccepted n) (identityChainTerminates n)

example (n : Nat) : Acc Next (identityChain n) := atomCandidate.reflects _ (chainMember n)
example (n : Nat) : Exists fun fuel => (identityChain n).eliminateCutsWithin fuel =
    some (atomCandidate.eliminateCuts (identityChain n) (chainMember n)) :=
  atomCandidate.eliminateCutsAgreement _ (chainMember n)

-- Identity testing preserves cut-free rewriting without exposing new cuts.
example : Terminates (Tree.cut cutFreeRewrite .id) :=
  (terminatesCutRightIdentity_iff cutFreeRewrite).mpr (terminatesOfCutFree _ rfl)
example : (Tree.cut cutFreeRewrite .id).sweep.val.hasCut = false := by
  rw [cutFreeRewrite.sweepCutRightIdentity rfl]
  rfl

example : Not ((Candidates.terminatingCandidate history unit).predicate rejectedLoop) := by
  intro member
  exact selfLoopNotTerminates rejectedLoop rfl rfl member.2

private def emptyFamily : Empty -> Candidates.Saturated history atom := fun i => nomatch i
example : (Candidates.Saturated.intersection emptyFamily).predicate (.id : Tree .full history [atom] atom) :=
  .intro (.intro rfl (terminatesOfCutFree .id rfl)) (fun i => nomatch i)

example (x : Candidates.Saturated history atom) :
    Exists fun fuel => Exists fun q => (Tree.id (m := .full) (g := history) (A := atom)).eliminateCutsWithin fuel = some q :=
  x.success .id x.identityMember

private def emptyUnitFamily : Empty -> Candidates.Saturated history unit := fun i => nomatch i
example : Not ((Candidates.Saturated.intersection emptyUnitFamily).predicate rejectedLoop) := by
  intro member
  exact selfLoopNotTerminates rejectedLoop rfl rfl member.1.2

#eval do
  let p := identityChain 64
  let result := atomCandidate.eliminateCuts p (chainMember 64)
  unless result.val.check && !result.val.hasCut do
    throw (IO.userError "candidate evaluator failed to eliminate identity cuts")
  let seed := Candidates.cutFreeCandidate history atom
  let direct := seed.eliminateCuts .id (Candidates.identityMember history atom)
  unless direct.val.check && !direct.val.hasCut do
    throw (IO.userError "cut-free candidate reflection failed")
  IO.println "Candidate reflection executes 64 identity cuts without fuel and checks the cut-free seed."

-- Arbitrarily many cuts terminate underneath predicate introduction, not
-- merely in a hand-picked cut-free instance of that rule.
private def quantifiedChain (n : Nat) : Tree .full (.empty : History signature [nat] [] []) [] predicateIdentity :=
  .allPredR (.lolliR (identityChain n))
private theorem quantifiedChainTerminates (n : Nat) : Terminates (quantifiedChain n) :=
  UnarySweep.allPredR.terminates _ (UnarySweep.lolliR.terminates _ (identityChainTerminates n))
private theorem quantifiedChainAccepted (n : Nat) : (quantifiedChain n).check = true := identityChainAccepted n

-- The seed substitution includes an actual captured term in the replacement.
private def capturedHistory : History signature [nat] [] [nat] := .ordinary nat .empty
private def capturedBody : Formula signature [nat] [[]] [nat] := .lolli atom atom
private def capturedProof : Tree .full (.predicate [] capturedHistory) [] capturedBody := .lolliR .id
private def capturedValue : Formula signature [nat] [] [nat] := .fixed (.equal (.var .here) (.var .here))
private def seedCapturedInstance := capturedProof.universalPredicateInstance (g := []) capturedValue
example : (Candidates.cutFreeCandidate capturedHistory (capturedBody.instantiatePredicate capturedValue)).predicate
    seedCapturedInstance.tree :=
  Candidates.cutFreeUniversalPredicate (g := []) capturedProof capturedValue (.intro rfl rfl)
example : (Candidates.cutFreeCandidate (.predicate [] capturedHistory)
    ((WorldMap.identity (.predicate [] capturedHistory)).apply capturedBody)).predicate
    (capturedProof.transport (.identity _)).tree :=
  Candidates.cutFreeTransportMember capturedProof (.identity _) (.intro rfl rfl)

example : TransportBoundary.original.check = true := TransportBoundary.originalAccepted
example : TransportBoundary.image.check = true := TransportBoundary.imageAccepted
example : Terminates TransportBoundary.image := TransportBoundary.imageTerminates

#eval do
  let p := quantifiedChain 32
  let out := p.eliminateCutsOfAccessible (quantifiedChainAccepted 32)
    (terminatesAccessible p (quantifiedChainTerminates 32))
  unless out.val.check && !out.val.hasCut do
    throw (IO.userError "termination did not lift through a predicate binder")
  unless seedCapturedInstance.tree.check && !seedCapturedInstance.tree.hasCut do
    throw (IO.userError "captured seed substitution failed")
  unless !TransportBoundary.original.sweep.val.hasCut && !TransportBoundary.image.sweep.val.hasCut do
    throw (IO.userError "demand-driven rewriting changed the cut-free transported branch")
  unless (TransportBoundary.image.eliminateCutsWithin 8).isSome do
    throw (IO.userError "the transported regression must terminate")
  IO.println "Unary constructor reduction, captured seed substitution and repaired transport regression passed."

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tests

example : Terminates (RewriteDemand.nested 2) := RewriteDemand.nestedTerminates

#eval (do
  for depth in [0, 1, 2, 4, 8, 16] do
    unless ((RewriteDemand.nested depth).eliminateCutsWithin (64 * (depth + 1))).isSome do
      throw (IO.userError s!"nested rewrite demand failed at depth {depth}")
  IO.println "Nested rewrite demand passed six depths, including the former accepted self-loop." : IO Unit)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ComposedTests
private def s : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
private abbrev UnitProof := Tree .full (.empty : History s [] [] []) [] (.fixed .one)
private def wrappers (p : UnitProof) : List UnitProof := [
  .cut (.withR p p) (.withL1 .id),
  .cut (.withR p p) (.withL2 .id),
  .cut (.plusR1 (B := .fixed .one) p) (.plusL .id .id),
  .cut (.tensorR p p) (.tensorL (.oneL .id)),
  .cut (.lolliR (.oneL p)) (.lolliL p .id),
  .cut (.promote p) (.derelict .id),
  .cut (.promote p) (.contract (.derelict (.oneL (.derelict .id)))),
  .cut (.promote p) (.weaken p),
  .cut (.allPredR (K := []) (p.enterPredicate []).tree) (.allPredL (.fixed .one) .id),
  .cut (.exPredR (K := []) (a := .fixed .one) (.fixed .one) p) (.exPredL (c := .fixed .one) .id)]
#eval (do
  let base : UnitProof := .oneR
  let mut count := 0
  let outers : List (Prod UnitProof Nat) := (wrappers base).zipIdx
  for outer in outers do
    let i : UnitProof := outer.1
    let inners : List (Prod UnitProof Nat) := (wrappers i).zipIdx
    for inner in inners do
      let j : UnitProof := inner.1
      unless (j.eliminateCutsWithin 128).isSome do
        throw (IO.userError s!"failed {outer.2}/{inner.2}")
      count := count + 1
  IO.println s!"Composed cuts passed {count} cases" : IO Unit)
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ComposedTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tests
example (n : Nat) : Terminates (ImpredicativeIdentity.chain n) :=
  ImpredicativeIdentity.chainTerminates n

#eval (do
  let p := ImpredicativeIdentity.chain 24
  let result := p.eliminateCutsOfAccessible (ImpredicativeIdentity.chainAccepted 24)
    (terminatesAccessible p (ImpredicativeIdentity.chainTerminates 24))
  unless result.val.check && !result.val.hasCut do
    throw (IO.userError "impredicative self-instantiation chain failed")
  IO.println "Unbounded impredicative identity family checked; fuel-free execution passed depth 24." : IO Unit)
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tests
open Logic.HigherOrder.Examples

-- These proofs use the interpreted candidates and their elimination tests,
-- not membership in the maximal candidate for the resulting cut.
private def interpretedFunction (n : Nat) :=
  Tree.cut (Tree.lolliR (Tree.id (m := .full) (g := history) (A := atom)))
    (.lolliL (identityChain n) .id)
private theorem interpretedFunctionAccepted (n : Nat) : (interpretedFunction n).check = true := by
  change true && ((identityChain n).check && true) = true
  rw [identityChainAccepted n]
  rfl
private theorem interpretedFunctionTerminates (n : Nat) : Terminates (interpretedFunction n) :=
  (Candidates.implicationTest atomCandidate atomCandidate (identityChain n) .id (chainMember n)
    (Candidates.identityTest atomCandidate.membersTerminate)).2 _ (Candidates.implicationIdentity atomCandidate)

private def interpretedConjunction (n : Nat) :=
  Tree.cut (.withR (identityChain n) (identityChain n)) (.withL2 .id)
private theorem interpretedConjunctionAccepted (n : Nat) : (interpretedConjunction n).check = true := by
  change ((identityChain n).check && (identityChain n).check) && true = true
  rw [identityChainAccepted n]
  rfl
private theorem interpretedConjunctionTerminates (n : Nat) : Terminates (interpretedConjunction n) :=
  (Candidates.conjunctionRightTest atomCandidate atomCandidate .id (Candidates.identityTest atomCandidate.membersTerminate)).2 _
    (Candidates.conjunctionIntro atomCandidate atomCandidate _ _ (chainMember n) (chainMember n))

private def interpretedDisjunction (n : Nat) :=
  Tree.cut (Tree.plusR2 (A := atom) (identityChain n)) (.plusL .id .id)
private theorem interpretedDisjunctionAccepted (n : Nat) : (interpretedDisjunction n).check = true := by
  change (identityChain n).check && true = true
  rw [identityChainAccepted n]
  rfl
private theorem interpretedDisjunctionTerminates (n : Nat) : Terminates (interpretedDisjunction n) :=
  (Candidates.disjunctionTest atomCandidate atomCandidate .id .id (Candidates.identityTest atomCandidate.membersTerminate)
    (Candidates.identityTest atomCandidate.membersTerminate)).2 _
      (Candidates.disjunctionRightIntro atomCandidate atomCandidate _ (chainMember n))

private def reusableBody (n : Nat) := Tree.derelict (identityChain n)
private theorem reusableBodyMember (n : Nat) : atomCandidate.predicate (reusableBody n) :=
  .intro (identityChainAccepted n) (UnarySweep.derelict.terminates _ (identityChainTerminates n))
private def interpretedBox (n : Nat) := Tree.cut (.promote (reusableBody n)) (.derelict .id)
private theorem interpretedBoxAccepted (n : Nat) : (interpretedBox n).check = true := by
  change (identityChain n).check && true = true
  rw [identityChainAccepted n]
  rfl
private theorem interpretedBoxTerminates (n : Nat) : Terminates (interpretedBox n) :=
  (Candidates.exponentialDerelictTest atomCandidate .id (Candidates.identityTest atomCandidate.membersTerminate)).2 _
    (Candidates.exponentialIntro atomCandidate _ rfl (reusableBodyMember n))

example (n : Nat) : Not ((Candidates.exponential atomCandidate).predicate (.promote (identityChain n))) := by
  intro member
  have accepted := ((Candidates.exponential atomCandidate).membersTerminate _ member).1
  change false = true at accepted
  cases accepted

private def reusableUnitProducer : Tree .full history [.bang unit] unit := .derelict .id
private def twoBoxConsumer : Tree .full history [.bang unit, .bang unit] unit :=
  .derelict (.oneL (.derelict .id))
private def interpretedContraction := Tree.cut (.promote reusableUnitProducer) (.contract twoBoxConsumer)
private theorem interpretedContractionTerminates : Terminates interpretedContraction :=
  contractPrincipalTerminates _ _ rfl rfl rfl (.intro 32 rfl)

#eval (do
  let functions := (interpretedFunction 12).eliminateCutsOfAccessible (interpretedFunctionAccepted 12)
    (terminatesAccessible _ (interpretedFunctionTerminates 12))
  let conjunctions := (interpretedConjunction 12).eliminateCutsOfAccessible (interpretedConjunctionAccepted 12)
    (terminatesAccessible _ (interpretedConjunctionTerminates 12))
  let disjunctions := (interpretedDisjunction 12).eliminateCutsOfAccessible (interpretedDisjunctionAccepted 12)
    (terminatesAccessible _ (interpretedDisjunctionTerminates 12))
  let boxes := (interpretedBox 12).eliminateCutsOfAccessible (interpretedBoxAccepted 12)
    (terminatesAccessible _ (interpretedBoxTerminates 12))
  let contraction := interpretedContraction.eliminateCutsOfAccessible rfl
    (terminatesAccessible _ interpretedContractionTerminates)
  unless functions.val.check && !functions.val.hasCut && conjunctions.val.check && !conjunctions.val.hasCut &&
      disjunctions.val.check && !disjunctions.val.hasCut && boxes.val.check && !boxes.val.hasCut &&
      contraction.val.check && !contraction.val.hasCut do
    throw (IO.userError "interpreted candidate elimination failed")
  IO.println "Interpreted connective candidates handle active premises; reusable contraction preserves resources." : IO Unit)

-- The multiplicative unit candidate: introduction and the `oneL` test.
example : (Candidates.one (h := history)).predicate
    (.oneR : Tree .full history [] unit) := Candidates.oneIntro

private def interpretedUnitCut (n : Nat) : Tree .full history [atom] atom :=
  Tree.cut (.oneR : Tree .full history [] unit) (.oneL (identityChain n))

private theorem interpretedUnitCutAccepted (n : Nat) : (interpretedUnitCut n).check = true := by
  rw [interpretedUnitCut]
  simp [Tree.check, fullMode, identityChainAccepted n]

private theorem interpretedUnitCutTerminates (n : Nat) : Terminates (interpretedUnitCut n) :=
  (Candidates.oneTest (identityChain n) (.intro (identityChainAccepted n) (identityChainTerminates n))).2
    (.oneR : Tree .full history [] unit) Candidates.oneIntro

#eval (do
  let unitCut := (interpretedUnitCut 12).eliminateCutsOfAccessible (interpretedUnitCutAccepted 12)
    (terminatesAccessible _ (interpretedUnitCutTerminates 12))
  unless unitCut.val.check && !unitCut.val.hasCut do
    throw (IO.userError "unit candidate elimination failed")
  IO.println "Unit candidate introduction and oneL test handle active premises." : IO Unit)

-- The shared-name generic block has both introduction and elimination tests.
-- Evaluation selects the first opened body, recombines all other resources,
-- and closes the same fresh declaration without advancing the outer history.
private theorem genericAllowed : List.Mem nat [nat] := .head _
private def genericUnit : Formula signature [nat] [] [nat] := .fixed .one
private def genericClosedUnit : Formula signature [nat] [] [] := .fixed .one
private def genericUnitHistory : History signature [nat] [] [nat] :=
  .fresh nat genericAllowed .empty
private def genericUnitCandidate : Candidates.Saturated genericUnitHistory genericUnit :=
  Candidates.cutFreeCandidate genericUnitHistory genericUnit
private def genericUnitContinuation : Tree .full genericUnitHistory [genericUnit] genericUnit := .id
private def genericUnitProducer : Tree .full (History.empty : History signature [nat] [] [])
    [.nabla nat genericAllowed genericUnit] (.nabla nat genericAllowed genericUnit) :=
  Tree.blockR (allowed := genericAllowed) (bodies := [genericUnit]) (g := []) .id
private def genericUnitConsumer : Tree .full (History.empty : History signature [nat] [] [])
    [.nabla nat genericAllowed genericUnit] genericClosedUnit :=
  Tree.blockL (allowed := genericAllowed) (bodies := [genericUnit]) (g := []) genericUnitContinuation
private def genericUnitCut := Tree.cut genericUnitProducer genericUnitConsumer

example : Candidates.Tests (Candidates.block genericUnitCandidate).predicate genericUnitConsumer :=
  Candidates.blockLeftTest (rest := []) (d := []) (c := genericClosedUnit)
    genericUnitCandidate genericUnitContinuation
    (Candidates.identityTest genericUnitCandidate.membersTerminate)

example : Terminates genericUnitCut :=
  (Candidates.blockLeftTest (rest := []) (d := []) (c := genericClosedUnit)
    genericUnitCandidate genericUnitContinuation
    (Candidates.identityTest genericUnitCandidate.membersTerminate)).2 genericUnitProducer
    (Candidates.blockIntro (bodies := [genericUnit]) (g := []) genericUnitCandidate
      (.id : Tree .full genericUnitHistory
      [genericUnit] genericUnit) (Candidates.identityMember genericUnitHistory genericUnit))

#eval (do
  unless genericUnitCut.eliminateCutsWithin 8 |>.isSome do
    throw (IO.userError "generic block elimination did not eliminate all cuts")
  IO.println "Shared generic block introduction and elimination terminate through the actual reducer." : IO Unit)

-- The same generic introduction and elimination tests are checked at the
-- closed formula interpretation, not only at an arbitrary saturated block.
private def genericClosedBlock : Formula signature [nat] [] [] :=
  .nabla nat genericAllowed genericUnit
private def genericClosedInterpretation :
    Candidates.Saturated (History.empty : History signature [nat] [] [])
      genericClosedBlock :=
  Interpretation.closedCandidate (History.empty : History signature [nat] [] [])
    genericClosedBlock
private def genericOpenedInterpretation :
    Candidates.Saturated genericUnitHistory genericUnit :=
  Interpretation.closedCandidate genericUnitHistory genericUnit

example : genericClosedInterpretation =
    Candidates.block genericOpenedInterpretation :=
  Interpretation.closedCandidate_nabla
    (History.empty : History signature [nat] [] []) genericUnit

example : genericClosedInterpretation.predicate genericUnitProducer :=
  Interpretation.closed_blockIntro (s := nat) (allowed := genericAllowed)
    (bodies := [genericUnit]) (g := [])
    (History.empty : History signature [nat] [] [])
    (.id : Tree .full genericUnitHistory [genericUnit] genericUnit)
    genericOpenedInterpretation.identityMember

example : Candidates.Tests genericClosedInterpretation.predicate
    genericUnitConsumer :=
  Interpretation.closed_blockLeftTest (s := nat) (allowed := genericAllowed)
    (a := genericUnit) (rest := []) (d := []) (result := genericClosedUnit)
    (History.empty : History signature [nat] [] []) genericUnitContinuation
    (Candidates.identityTest genericOpenedInterpretation.membersTerminate)

example : Terminates genericUnitCut :=
  (Interpretation.closed_blockLeftTest (s := nat) (allowed := genericAllowed)
    (a := genericUnit) (rest := []) (d := []) (result := genericClosedUnit)
    (History.empty : History signature [nat] [] []) genericUnitContinuation
    (Candidates.identityTest genericOpenedInterpretation.membersTerminate)).2
      genericUnitProducer
      (Interpretation.closed_blockIntro (s := nat) (allowed := genericAllowed)
        (bodies := [genericUnit]) (g := [])
        (History.empty : History signature [nat] [] [])
        (.id : Tree .full genericUnitHistory [genericUnit] genericUnit)
        genericOpenedInterpretation.identityMember)

namespace ClosedConnectiveCandidateTests

private abbrev sig := ImpredicativeIdentity.signature
private def h : History sig [] [] [] := .empty
private def unitFormula : Formula sig [] [] [] := .fixed .one
private def tensorTree : Tree .full h [] (.tensor unitFormula unitFormula) :=
  .tensorR .oneR .oneR

example : Interpretation.closedCandidate h (.tensor unitFormula unitFormula) =
    Candidates.tensor (Interpretation.closedCandidate h unitFormula)
      (Interpretation.closedCandidate h unitFormula) :=
  Interpretation.closedCandidate_tensor h unitFormula unitFormula

example : (Interpretation.closedCandidate h
    (.tensor unitFormula unitFormula)).predicate tensorTree :=
  Interpretation.closed_tensorIntro h .oneR .oneR
    (Interpretation.closed_oneIntro h) (Interpretation.closed_oneIntro h)

private def unitIdentity : Tree .full h [unitFormula] unitFormula := .id
private theorem unitIdentityTerminates : Candidates.CheckedTerminating unitIdentity :=
  .intro rfl (terminatesOfCutFree .id rfl)

example : Candidates.Tests (Interpretation.closedCandidate h unitFormula).predicate
    (.oneL unitIdentity) :=
  Interpretation.closed_oneTest h unitIdentity unitIdentityTerminates

example : (Interpretation.closedCandidate h (.bang unitFormula)).predicate
    (.promote (.oneR : Tree .full h [] unitFormula)) :=
  Interpretation.closed_exponentialIntro h .oneR rfl
    (Interpretation.closed_oneIntro h)

example : Interpretation.closedCandidate h (.fixed .top) =
    Candidates.top (h := h) :=
  Interpretation.closedCandidate_top h

-- The top introduction is available under an arbitrary linear assumption.
-- This is a membership result for the semantic top candidate, not an
-- assumption that every accepted top proof terminates.
example : (Interpretation.closedCandidate h (.fixed .top)).predicate
    (.topR : Tree .full h [unitFormula] (.fixed .top)) :=
  Interpretation.closed_topIntro h [unitFormula]

example : Interpretation.closedCandidate h (.fixed .zero) =
    Candidates.zero (h := h) :=
  Interpretation.closedCandidate_zero h

-- The closed additive-zero candidate contains its zero-left elimination.
example : (Interpretation.closedCandidate h (.fixed .zero)).predicate
    (Tree.zeroL : Tree .full h
      (Formula.fixed .zero :: [unitFormula]) (Formula.fixed .zero)) :=
  Interpretation.closed_zeroLeftMember h [unitFormula]

-- The same rule belongs to an arbitrary saturated candidate at an arbitrary
-- conclusion, including the maximal candidate for additive top.
example : Candidates.top.predicate
    (Tree.zeroL : Tree .full h
      (Formula.fixed .zero :: [unitFormula]) (Formula.fixed .top)) :=
  Candidates.Saturated.zeroLeftMember (g := [unitFormula]) (c := .fixed .top)
    Candidates.top

-- The operationally useful zero-producer cut terminates for every finite
-- cut-free consumer.
example : Terminates
    (Tree.cut (Tree.zeroL : Tree .full h [.fixed .zero] (.fixed .top))
      (.id : Tree .full h [.fixed .top] (.fixed .top))) :=
  Tree.zeroL_cutTerminates .id rfl (terminatesOfCutFree .id rfl)

end ClosedConnectiveCandidateTests

namespace ClosedQuantifierCandidateTests

private abbrev sig := ImpredicativeIdentity.signature
private def h : History sig [] [] [] := .empty
private abbrev ty : Ty sig.arity := TypeExpr.arrow (.base 0) (.base 0)
private def unitFormula : Formula sig [] [] (ty :: []) := .fixed .one
private def identityTerm : Term sig [] ty := .lam (.var .here)
private def ordinary : History sig [] [] [ty] := .ordinary ty h
private def universalTree : Tree .full h [] (.all ty unitFormula) :=
  .allR (.oneR : Tree .full ordinary [] unitFormula)
private def existentialTree : Tree .full h [] (.ex ty unitFormula) :=
  .exR identityTerm (.oneR : Tree .full h []
    (unitFormula.instantiateTerm identityTerm))

example : Interpretation.closedCandidate h (.all ty unitFormula) =
    Candidates.universal (Interpretation.closedCandidate ordinary unitFormula) :=
  Interpretation.closedCandidate_all h unitFormula

example : (Interpretation.closedCandidate h (.all ty unitFormula)).predicate
    universalTree :=
  Interpretation.closed_allIntro h (g := []) (a := unitFormula)
    (.oneR : Tree .full ordinary [] unitFormula)
    (Interpretation.closed_oneIntro ordinary)

private def universalInstance : Candidates.Saturated ordinary unitFormula :=
  Interpretation.closedCandidate ordinary unitFormula
private def universalIdentity : Tree .full h
    [(unitFormula.instantiateTerm (s := ty) identityTerm)]
    (unitFormula.instantiateTerm (s := ty) identityTerm) := .id

example : Candidates.Tests
    (Interpretation.closedCandidate h (.all ty unitFormula)).predicate
    (.allL identityTerm universalIdentity) :=
  Interpretation.closed_allTermTest h identityTerm universalIdentity
    (Candidates.identityTest
      (Candidates.universalTermInstance universalInstance identityTerm).membersTerminate)

example : Interpretation.closedCandidate h (.ex ty unitFormula) =
    Candidates.existential
      (fun t : Term sig [] ty =>
        Interpretation.closedCandidate h (unitFormula.instantiateTerm t)) :=
  Interpretation.closedCandidate_ex h unitFormula

example : (Interpretation.closedCandidate h (.ex ty unitFormula)).predicate
    existentialTree :=
  Interpretation.closed_exIntro h (a := unitFormula) identityTerm
    (.oneR : Tree .full h [] (unitFormula.instantiateTerm identityTerm))
    (Interpretation.closed_oneIntro h)

private def predicateHistory : History sig [] [[]] [] :=
  .predicate [] h
private def openUnit : Formula sig [] [[]] [] := .fixed .one

example : Interpretation.closedCandidate h (.allPred [] openUnit) =
    Candidates.universalPredicate
      (Interpretation.closedPredicateBody h openUnit) :=
  Interpretation.closedCandidate_allPred h openUnit

private def openedUnit : Tree .full predicateHistory [] openUnit := .oneR
private theorem openedUnitMember :
    (Interpretation.closedPredicateBody h openUnit).predicate openedUnit := by
  change (Candidates.one (h := predicateHistory)).predicate openedUnit
  exact Candidates.oneIntro

example : (Interpretation.closedCandidate h (.allPred [] openUnit)).predicate
    (.allPredR (g := []) openedUnit) :=
  Interpretation.closed_allPredIntro h (g := []) openedUnit openedUnitMember

private def closedUnit : Formula sig [] [] [] := .fixed .one
private def predicateIdentity : Tree .full h [closedUnit] closedUnit := .id
private def predicateTest : Candidates.Saturated h closedUnit :=
  Interpretation.closedCandidate h closedUnit

example : Candidates.Tests
    (Interpretation.closedCandidate h (.allPred [] openUnit)).predicate
    (.allPredL closedUnit predicateIdentity) :=
  Interpretation.closed_allPredTest h (a := openUnit) closedUnit predicateIdentity
    (Candidates.identityTest
      (Candidates.universalPredicateInstance
        (Interpretation.closedPredicateBody h openUnit) closedUnit).membersTerminate)

private def existentialPredicateTree : Tree .full h [] (.exPred [] openUnit) :=
  .exPredR closedUnit (.oneR : Tree .full h [] (openUnit.instantiatePredicate closedUnit))

private def predicateIdentityConsumer : Tree .full predicateHistory [openUnit]
    (closedUnit.rename (fun i => .there i)) := .id

example : (Interpretation.closedCandidate h (.exPred [] openUnit)).predicate
    existentialPredicateTree :=
  Interpretation.closed_exPredIntro h (a := openUnit) closedUnit
    (.oneR : Tree .full h [] (openUnit.instantiatePredicate closedUnit))
    (Interpretation.closed_oneIntro h)

example : Candidates.CheckedTerminating
    (predicateIdentityConsumer.existentialPredicateInstance
      (P := []) (G := []) (K := []) (h := h) (g := [])
      (a := openUnit) (c := closedUnit) closedUnit).tree :=
  Candidates.Tree.existentialPredicateInstanceTerminates (K := [])
    (P := []) (G := []) (h := h) (g := [])
    (body := openUnit) (c := closedUnit)
    predicateIdentityConsumer closedUnit
    (.intro rfl (terminatesOfCutFree .id rfl))

example : Interpretation.closedCandidate h (.exPred [] openUnit) =
    Candidates.existentialPredicate
      (fun parameter : Interpretation.Parameter h [] => parameter.label)
      (Interpretation.closedPredicateParameter h openUnit) :=
  Interpretation.closedCandidate_exPred h openUnit

example : (Interpretation.terminatingParameter (G := []) (K := []) h closedUnit).candidate =
    Candidates.terminatingCandidate (History.arguments [] h) closedUnit :=
  Interpretation.terminatingParameter_candidate (G := []) (K := []) h closedUnit

end ClosedQuantifierCandidateTests

-- Universal term and predicate elimination tests use the transported
-- eigenbody candidate. The concrete cuts below retain their unit resources.
private def universalHistory : History signature [nat] [] [] := .empty
private def universalOrdinaryHistory : History signature [nat] [] [nat] :=
  .ordinary nat universalHistory
private def universalPredicateHistory : History signature [nat] [[nat]] [] :=
  .predicate [nat] universalHistory
private def universalUnitOpen : Formula signature [nat] [] [nat] := .fixed .one
private def universalUnitClosed : Formula signature [nat] [] [] := .fixed .one
private def universalPredicateBody : Formula signature [nat] [[nat]] [] := .fixed .one
private def universalUnitBody : Tree .full universalOrdinaryHistory [] universalUnitOpen :=
  .oneR
private def universalUnitCandidate :
    Candidates.Saturated universalOrdinaryHistory universalUnitOpen :=
  Candidates.cutFreeCandidate universalOrdinaryHistory universalUnitOpen
private def universalUnitProducer :
    Tree .full universalHistory [] (.all nat universalUnitOpen) :=
  Tree.allR universalUnitBody
private def universalUnitConsumer :
    Tree .full universalHistory [universalUnitClosed] universalUnitClosed := .id
private def universalUnitTerm := numeral (G := []) 0
private theorem universalUnitTermTest :
    Candidates.Tests (Candidates.universalTermInstance universalUnitCandidate
      universalUnitTerm).predicate universalUnitConsumer :=
  Candidates.identityTest (Candidates.universalTermInstance universalUnitCandidate
    universalUnitTerm).membersTerminate
private def universalUnitTermCut :
    Tree .full universalHistory [] universalUnitClosed :=
  Tree.cut universalUnitProducer (Tree.allL universalUnitTerm universalUnitConsumer)

example : Terminates universalUnitTermCut :=
  (Candidates.universalTermTest universalUnitCandidate universalUnitTerm
    universalUnitConsumer universalUnitTermTest).2 universalUnitProducer
    (Candidates.universalIntro (g := []) universalUnitCandidate universalUnitBody
      (Candidates.cutFreeMember universalUnitBody rfl rfl))

#eval (do
  unless universalUnitTermCut.eliminateCutsWithin 8 |>.isSome do
    throw (IO.userError "universal term elimination did not eliminate all cuts")
  IO.println "Universal term introduction and elimination terminate through the transported candidate." : IO Unit)

private def universalPredicateTree :
    Tree .full universalPredicateHistory [] universalPredicateBody := .oneR
private def universalPredicateCandidate :
    Candidates.Saturated universalPredicateHistory universalPredicateBody :=
  Candidates.cutFreeCandidate universalPredicateHistory universalPredicateBody
private def universalPredicateProducer :
    Tree .full universalHistory [] (.allPred [nat] universalPredicateBody) :=
  Tree.allPredR universalPredicateTree
private def universalPredicateConsumer :
    Tree .full universalHistory [universalUnitClosed] universalUnitClosed := .id
private theorem universalPredicateTest :
    Candidates.Tests (Candidates.universalPredicateInstance universalPredicateCandidate
      universalUnitOpen).predicate universalPredicateConsumer :=
  Candidates.identityTest (Candidates.universalPredicateInstance universalPredicateCandidate
    universalUnitOpen).membersTerminate
private def universalPredicateCut :
    Tree .full universalHistory [] universalUnitClosed :=
  Tree.cut universalPredicateProducer
    (Tree.allPredL (a := universalPredicateBody) universalUnitOpen universalPredicateConsumer)

example : Terminates universalPredicateCut :=
  (Candidates.universalPredicateTest universalPredicateCandidate universalUnitOpen
    universalPredicateConsumer universalPredicateTest).2 universalPredicateProducer
    (Candidates.universalPredicateIntro (g := []) universalPredicateCandidate
      universalPredicateTree
      (Candidates.cutFreeMember universalPredicateTree rfl rfl))

#eval (do
  unless universalPredicateCut.eliminateCutsWithin 8 |>.isSome do
    throw (IO.userError "universal predicate elimination did not eliminate all cuts")
  IO.println "Universal predicate introduction and elimination terminate through the transported candidate." : IO Unit)

private def existentialTermFamily (t : Term signature [] nat) :
    Candidates.Saturated universalHistory (universalUnitOpen.instantiateTerm t) :=
  Candidates.cutFreeCandidate universalHistory (universalUnitOpen.instantiateTerm t)
private def existentialTermConsumer :
    Tree .full universalOrdinaryHistory
      (universalUnitOpen :: weakenTerm nat
        ([] : Context signature [nat] [] []))
      (universalUnitClosed.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution nat)) :=
  .id
private theorem existentialTermEvidence :
    Candidates.ExistentialTermTest existentialTermFamily existentialTermConsumer := by
  refine .mk ?_ ?_
  exact .intro rfl (terminatesOfCutFree .id rfl)
  intro t
  exact Candidates.identityTest (existentialTermFamily t).membersTerminate
private def existentialTermProducer :
    Tree .full universalHistory [] (.ex nat universalUnitOpen) :=
  Tree.exR universalUnitTerm
    (.oneR : Tree .full universalHistory [] (universalUnitOpen.instantiateTerm universalUnitTerm))
private def candidateExistentialTermCut :
    Tree .full universalHistory [] universalUnitClosed :=
  Tree.cut existentialTermProducer (Tree.exL existentialTermConsumer)

example : Terminates candidateExistentialTermCut :=
  (Candidates.existentialTermTest existentialTermFamily existentialTermConsumer
    existentialTermEvidence).2 existentialTermProducer
    (Candidates.existentialIntro existentialTermFamily universalUnitTerm
      (.oneR : Tree .full universalHistory []
        (universalUnitOpen.instantiateTerm universalUnitTerm))
      (Candidates.cutFreeMember
        (.oneR : Tree .full universalHistory []
          (universalUnitOpen.instantiateTerm universalUnitTerm)) rfl rfl))

#eval (do
  unless candidateExistentialTermCut.eliminateCutsWithin 8 |>.isSome do
    throw (IO.userError "existential term elimination did not eliminate all cuts")
  IO.println "Existential term introduction and elimination terminate through witness tests." : IO Unit)

private def existentialPredicateFamily
    (v : Formula signature [nat] [] [nat]) :
    Candidates.Saturated universalHistory (universalPredicateBody.instantiatePredicate v) :=
  Candidates.cutFreeCandidate universalHistory (universalPredicateBody.instantiatePredicate v)
private def existentialPredicateConsumer :
    Tree .full universalPredicateHistory
      (universalPredicateBody :: weakenPredicate [nat]
        ([] : Context signature [nat] [] []))
      (universalUnitClosed.rename (fun i => .there i)) :=
  .id
private theorem existentialPredicateEvidence :
    Candidates.ExistentialPredicateTest existentialPredicateFamily existentialPredicateConsumer := by
  refine .mk ?_ ?_
  exact .intro rfl (terminatesOfCutFree .id rfl)
  intro v
  exact Candidates.identityTest (existentialPredicateFamily v).membersTerminate
private def existentialPredicateProducer :
    Tree .full universalHistory [] (.exPred [nat] universalPredicateBody) :=
  Tree.exPredR (a := universalPredicateBody) universalUnitOpen
    (.oneR : Tree .full universalHistory []
      (universalPredicateBody.instantiatePredicate universalUnitOpen))
private def candidateExistentialPredicateCut :
    Tree .full universalHistory [] universalUnitClosed :=
  Tree.cut existentialPredicateProducer (Tree.exPredL existentialPredicateConsumer)

example : Terminates candidateExistentialPredicateCut :=
  (Candidates.existentialPredicateTest (K := [nat]) (P := [])
    (G := []) (d := []) (c := universalUnitClosed)
    (a := universalPredicateBody) existentialPredicateFamily
    existentialPredicateConsumer existentialPredicateEvidence).2
    existentialPredicateProducer
    (Candidates.existentialPredicateIntro
      (a := universalPredicateBody)
      (I := Formula signature [nat] [] [nat])
      (value := fun v : Formula signature [nat] [] [nat] => v)
      existentialPredicateFamily universalUnitOpen
      (.oneR : Tree .full universalHistory []
        (universalPredicateBody.instantiatePredicate universalUnitOpen))
      (Candidates.cutFreeMember
        (.oneR : Tree .full universalHistory []
          (universalPredicateBody.instantiatePredicate universalUnitOpen)) rfl rfl))

#eval (do
  unless candidateExistentialPredicateCut.eliminateCutsWithin 8 |>.isSome do
    throw (IO.userError "existential predicate elimination did not eliminate all cuts")
  IO.println "Existential predicate introduction and elimination terminate through open-formula witness tests." : IO Unit)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.QuantifierTests
private abbrev sig := ImpredicativeIdentity.signature
private def h : History sig [] [] [] := .empty
private def atom : Formula sig [] [[]] [] := .pred .here Term.var
private def body : Tree .full (.predicate [] h) [] (.lolli atom atom) :=
  .cut (.lolliR .id) .id
private def continuation : Tree .full h
    ((Formula.lolli atom atom).instantiatePredicate ImpredicativeIdentity.poly :: [])
    ImpredicativeIdentity.poly := .lolliL (ImpredicativeIdentity.chain 2) .id
private def universal : Tree .full h [] ImpredicativeIdentity.poly :=
  Tree.cut (.allPredR (g := []) body)
    (.allPredL (a := .lolli atom atom) ImpredicativeIdentity.poly continuation)
private theorem universalTerminates : Terminates universal :=
  (universalPredicateTerminates_iff (g := []) (d := []) body ImpredicativeIdentity.poly continuation 1 64 rfl rfl).mpr
    (.intro 64 rfl)
private theorem chainFragment (n : Nat) :
    LinearQuantifiedCuts.Fragment (ImpredicativeIdentity.chain n).shape := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact .intro trivial (.intro ih trivial)

example : Exists fun checkedRun =>
    universal.eliminateCutsWithin (LinearQuantifiedCuts.cost universal.shape) = some checkedRun := by
  apply LinearQuantifiedCuts.eliminateCutsWithin_cost
  . exact rfl
  . exact .intro (.intro trivial trivial) (.intro (chainFragment 2) trivial)

example : Not (LinearQuantifiedCuts.Fragment (.contract .id)) := fun bad => bad

private def existentialBody : Tree .full (.predicate [] h) [atom] (.fixed .top) := .cut .id .topR
private def existential : Tree .full h [] (.fixed .top) := Tree.cut (.exPredR (a := atom) ImpredicativeIdentity.poly
  (ImpredicativeIdentity.chain 2)) (.exPredL (g := []) (c := .fixed .top) existentialBody)
private theorem existentialTerminates : Terminates existential :=
  (existentialPredicateTerminates_iff (g := []) (d := []) (a := atom) (c := .fixed .top) ImpredicativeIdentity.poly (ImpredicativeIdentity.chain 2)
    existentialBody 64 1 rfl rfl).mpr (.intro 1 rfl)
private def s : Ty sig.arity := .base 0
private def termHistory : History sig [] [] [s] := .ordinary s .empty
private def termBody : Tree .full (.ordinary s termHistory) [] (.fixed .one) := .cut .oneR .id
private def termConsumer : Tree .full termHistory [.fixed .one] (.fixed .one) :=
  .oneL (.cut .oneR .id)
private def termUniversal : Tree .full termHistory [] (.fixed .one) :=
  Tree.cut (.allR (g := []) termBody) (.allL (a := .fixed .one) (.var .here) termConsumer)
private theorem termUniversalTerminates : Terminates termUniversal :=
  (universalTermTerminates_iff (g := []) (d := []) termBody (.var .here) termConsumer 1 1 rfl rfl).mpr (.intro 1 rfl)
private def termExistentialBody : Tree .full (.ordinary s termHistory) [.fixed .one] (.fixed .one) :=
  .oneL (.cut .oneR .id)
private def termExistential : Tree .full termHistory [] (.fixed .one) := Tree.cut (.exR (a := .fixed .one) (.var .here)
  (Tree.cut (h := termHistory) .oneR .id)) (.exL (g := []) (c := .fixed .one) termExistentialBody)
private theorem termExistentialTerminates : Terminates termExistential :=
  (existentialTermTerminates_iff (g := []) (d := []) (a := .fixed .one) (c := .fixed .one) (.var .here) (Tree.cut (h := termHistory) .oneR .id)
    termExistentialBody 1 1 rfl rfl).mpr (.intro 1 rfl)

example : TransportBoundary.commutingImage.sweep.val =
    (TransportBoundary.commutingIdentity.sweep.val.transport
      (by exact .assignPredicate (.lolli (.fixed .one) (.fixed .one)) (.identity .empty))).tree :=
  TransportBoundary.commutingIdentityTransport

#eval (do
  let up := universal.eliminateCutsOfAccessible rfl (terminatesAccessible _ universalTerminates)
  let ep := existential.eliminateCutsOfAccessible rfl (terminatesAccessible _ existentialTerminates)
  let ut := termUniversal.eliminateCutsOfAccessible rfl (terminatesAccessible _ termUniversalTerminates)
  let et := termExistential.eliminateCutsOfAccessible rfl (terminatesAccessible _ termExistentialTerminates)
  unless up.val.check && !up.val.hasCut && ep.val.check && !ep.val.hasCut &&
      ut.val.check && !ut.val.hasCut && et.val.check && !et.val.hasCut do
    throw (IO.userError "cut-free quantifier instances failed")
  IO.println "All four principal quantifiers handle active premises; recursive identity transport checked." : IO Unit)
#eval (do
  let a := universal.eliminateCuts rfl
  let b := existential.eliminateCuts rfl
  let c := termUniversal.eliminateCuts rfl
  let d := termExistential.eliminateCuts rfl
  unless a.val.check && !a.val.hasCut && b.val.check && !b.val.hasCut &&
      c.val.check && !c.val.hasCut && d.val.check && !d.val.hasCut do
    throw (IO.userError "total cut elimination failed on a quantified cut")
  IO.println "Total elimination passed all four principal quantifier cuts." : IO Unit)
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.QuantifierTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
example : TransportEvidence.original.check = true /\ TransportEvidence.image.check = true :=
  .intro TransportEvidence.originalAccepted TransportEvidence.imageAccepted
example : TransportEvidence.image = TransportEvidence.original :=
  TransportEvidence.identityPreservesEvidence
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FixedCandidateTests
private abbrev sig := ImpredicativeIdentity.signature
private def s : Ty sig.arity := .base 0
private def h : History sig [] [] [s] := .ordinary s .empty
private def t : Term sig [s] s := .var .here
private def equality : FactTree h.terms [] (.equal t t) := .convert t t

private theorem equalityAccepted : equality.check = true :=
  (checkBetaEta_iff t t).mpr (.refl t)

example : (Candidates.cutFreeCandidate h (.fixed (.equal t t))).predicate
    (.facts equality) :=
  Candidates.equalEvidenceMember t t equality equalityAccepted

private def resource : Tree .full h [] (.fixed .one) := .oneR
private theorem resourceMember : Candidates.one.predicate resource :=
  Candidates.oneIntro
private def factResource : Tree .full h [] (.fixed (.equal t t)) :=
  .factR equality resource

example : (Candidates.cutFreeCandidate h (.fixed (.equal t t))).predicate
    factResource :=
  Candidates.factResourceMember (.equal t t) equality resource
    equalityAccepted resourceMember

private theorem factResourceAccepted : factResource.check = true := by
  simp only [factResource, Tree.check, equalityAccepted, resource]
  rfl

example : (Candidates.cutFreeCandidate h (.fixed (.equal t t))).predicate
    factResource <->
      Candidates.CheckedTerminating factResource :=
  Candidates.cutFreeCandidate_member_iff_terminating factResource factResourceAccepted

private def rawFactFormula : Formula sig [] [] [s] :=
  Formula.fact (.equal t t)
private theorem closedCast : rawFactFormula =
    (Interpretation.closedAssignment h).apply rawFactFormula :=
  Interpretation.closedAssignment_apply h rawFactFormula
private def closedEvidenceTree :
    Tree .full h [] ((Interpretation.closedAssignment h).apply rawFactFormula) :=
  (Tree.facts (m := .full) equality).retype rfl closedCast
private def closedResourceTree :
    Tree .full h [] ((Interpretation.closedAssignment h).apply rawFactFormula) :=
  (Tree.factR equality resource).retype rfl closedCast

example : (Interpretation.interpretation rawFactFormula
    (Interpretation.closedAssignment h)).predicate closedEvidenceTree :=
  Interpretation.closed_factEvidenceMember h (.equal t t) equality equalityAccepted

example : (Interpretation.interpretation rawFactFormula
    (Interpretation.closedAssignment h)).predicate closedResourceTree :=
  Interpretation.closed_factResourceMember h (.equal t t) equality [] resource
    equalityAccepted resourceMember

#eval (do
  unless factResource.eliminateCutsWithin 2 |>.isSome do
    throw (IO.userError "fixed fact resource did not eliminate all cuts")
  IO.println "Fixed equality evidence and its resource-carrying constructor belong to the closed semantic fixed-leaf interpretation." : IO Unit)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FixedCandidateTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostTests
open ImpredicativeIdentity

private abbrev h : History signature [] [] [] := .empty
private abbrev box := Formula.bang poly
private abbrev openProof := Tree .full h [box] poly

-- A single open box supplies both the operator and the argument of
-- impredicative self-application. Neither call is eliminated by weakening.
private def twice : Tree .full h [box] poly :=
  .contract (.derelict (.allPredL poly (.lolliL (.derelict .id) .id)))

private def tower : Nat -> openProof
  | 0 => .derelict .id
  | n+1 => .cut (.promote (tower n)) twice

private theorem accepted (n) : (tower n).check = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((true && (tower n).check) && true) = true
    rw [ih]; rfl

private theorem safe (n) : Cost.MELL.Safe (tower n).shape := by
  induction n with
  | zero => trivial
  | succ n ih => exact .intro (.intro rfl ih) (.intro trivial trivial)

example (n) : Acc Next (tower n) := Cost.MELL.accessible _ (accepted n) (safe n)

-- The result is tested at a witness containing predicate quantification.
private def closeTower (n : Nat) : Proof := .cut (.promote identity) (tower n)

private theorem closedOk (n) : (closeTower n).check = true := by
  change (true && (tower n).check) = true
  rw [accepted]; rfl

private theorem closedSafe (n) : Cost.MELL.Safe (closeTower n).shape :=
  .intro (.intro rfl trivial) (safe n)

example (n) : Exists fun fuel => (closeTower n).eliminateCutsWithin fuel =
    some (Cost.MELL.eliminateCuts _ (closedOk n) (closedSafe n)) :=
  Cost.MELL.agreement _ _ _

-- Contraction may capture multiple indistinguishable occurrences.
private def pair : Tree .full h [box, box] (.tensor poly poly) :=
  .tensorR (.derelict .id) (.derelict .id)
private def duplicate : Tree .full h [box, box]
    (.tensor (.tensor poly poly) (.tensor poly poly)) :=
  .cut (.promote pair) (.contract (.derelict (.exchange (.swap _ _ _) (.derelict
    (.exchange (.swap _ _ _) (.tensorR .id .id))))))

private theorem duplicateSafe : Cost.MELL.Safe duplicate.shape :=
  .intro (.intro rfl (.intro trivial trivial)) (.intro trivial trivial)

-- The all-constructor finite bound alone also holds outside this fragment.
private def other : Tree .full h [box] (.conj poly poly) := .withR twice twice
example : Cost.FiniteCost (Cost.eval other.shape (fun _ => Cost.Value.empty)) :=
  Cost.finite other
example : Not (Cost.MELL.Safe other.shape) := fun bad => bad

#eval (do
  let a := Cost.MELL.eliminateCuts (tower 6) (accepted _) (safe _)
  let b := Cost.MELL.eliminateCuts (closeTower 6) (closedOk _) (closedSafe _)
  let c := Cost.MELL.eliminateCuts duplicate rfl duplicateSafe
  unless a.val.check && b.val.check && c.val.check &&
      !(a.val.hasCut || b.val.hasCut || c.val.hasCut) do
    throw (IO.userError "cost-based cut elimination failed")
  IO.println "Open and closed impredicative contractions and repeated captures terminate without fuel." : IO Unit)

private abbrev u : Formula signature [] [] [] := .fixed .one
private abbrev param : Formula signature [] [[]] [] := .pred .here Term.var
private abbrev body := Formula.tensor param (.lolli param (.fixed .one))
private abbrev package := Formula.exPred [] body
private def makePackage : Tree .full h [] package :=
  .exPredR u (.tensorR .oneR (.lolliR .id))
private def openPackage : Tree .full h [package] u :=
  .exPredL (.tensorL (.exchange (.swap _ _ _) (.lolliL .id .id)))
private def consumePackage : Tree .full h [.bang package] u := .derelict openPackage
private def reusePackage : Tree .full h [] (.tensor u u) :=
  .cut (.promote makePackage)
    (.contract (SplitUse.branches consumePackage consumePackage))
private theorem reuseSafe : Cost.MELL.Safe reusePackage.shape :=
  .intro (.intro rfl (.intro trivial trivial))
    (.intro (.intro trivial trivial) (.intro trivial trivial))

#eval (do
  let t := Cost.MELL.eliminateCuts reusePackage rfl reuseSafe
  unless t.val.check && !t.val.hasCut do
    throw (IO.userError "duplicated existential package did not eliminate all cuts")
  IO.println "Both copies of the existential package open and apply their functions." : IO Unit)

-- Rewriting identity can expose a promotion. The source has zero initial
-- charge while the very next sweep has a positive charge.
private def selfBox : InstanceTree h [] (.bang u) (.bang u) :=
  .substitute (P := []) (.bang u) Term.var Term.var (Replacement.identity [] [])
    (fun v => nomatch v)
private def exposeBox : Tree .full h [.bang u] u :=
  .cut (.rewrite selfBox .id) (.weaken .oneR)

private abbrev neutral : Cost.Env := fun _ => Cost.Value.empty

example : exposeBox.check = true := rfl
example : Cost.Bound (Cost.eval exposeBox.shape neutral) 0 := by
  change Cost.Bound (Cost.Value.pay (Cost.Value.pay Cost.Value.empty Cost.Value.empty)
    Cost.Value.empty) 0
  rw [Cost.pay_empty, Cost.pay_empty]
  exact Cost.empty_bound

private theorem tickPay {x y : Cost.Value} {i j : Nat}
    (l : x.has (.tick i)) (r : y.has (.tick j)) :
    (Cost.Value.pay x y).has (.tick (i+j)) :=
  .intro i (.intro j (.intro l (.intro r rfl)))

private theorem tickUnit : Cost.Value.unit.has (.tick 1) := .inr rfl

example : Not (Cost.Bound (Cost.eval exposeBox.sweep.val.shape neutral) 0) := by
  rw [Tree.shape_sweep exposeBox rfl]
  intro cap
  have h := cap 1 (tickPay
    (tickPay tickUnit (Cost.Value.base _)) Cost.Value.empty.base)
  exact Nat.not_succ_le_zero 0 h

example : Terminates exposeBox := .intro 6 rfl

-- A larger, unchanged alternative can mask a strict decrease in its sibling.
private abbrev big := Formula.bang (.bang (.bang u))
private def spendBranch : Tree .full h [big] big :=
  .cut (.promote (.oneR (g := h))) (.contract (.weaken (.weaken .id)))
private def fixedBranch : Tree .full h [u] big :=
  .oneL (.promote (.promote (.promote .oneR)))
private def mask : Tree .full h [.plus big u] big := .plusL spendBranch fixedBranch
example : mask.check = true := rfl

private theorem spendDecreases : Cost.Decreases spendBranch.shape spendBranch.shape.sweep := by
  rw [show spendBranch.shape = .cut (.promote [] .oneR)
      (.contract (.weaken (.weaken .id))) from rfl, Skeleton.cut_sweep_free rfl rfl]
  exact Cost.contraction (.oneR (g := h))
    (.weaken (A := u) (.weaken (A := u) (.id (A := big) (g := h))))

private theorem maskBound : Cost.Bound (Cost.eval mask.shape neutral) 3 := by
  have left : Cost.Bound (Cost.eval spendBranch.shape neutral) 3 :=
    (Cost.unit_bound.pay Cost.empty_bound).pay
      ((Cost.unit_bound.pay Cost.empty_bound).pay
        ((Cost.unit_bound.pay Cost.empty_bound).pay Cost.empty_bound))
  have right : Cost.Bound (Cost.eval fixedBranch.shape neutral) 3 :=
    Cost.empty_bound.pay (Cost.unit_bound.pay (Cost.unit_bound.pay
      (Cost.unit_bound.pay Cost.empty_bound)))
  have eq (tag : Cost.Token -> Cost.Token) (no : forall t, Not (tag t = .tick 0)) :
      Cost.Value.project tag Cost.Value.empty = Cost.Value.empty := by
    apply Cost.Value.ext _ (Cost.Value.bottom _)
    rintro t (rfl | a)
    . exact Cost.Value.empty.base
    . cases a with
      | inl l => exact False.elim (no t l)
      | inr r => cases r
  have l := eq .left (fun _ h => by cases h)
  have r := eq .right (fun _ h => by cases h)
  change Cost.Bound (Cost.Value.pay Cost.Value.empty (Cost.Value.join
    (Cost.eval spendBranch.shape (Cost.push (Cost.Value.project .left Cost.Value.empty) neutral))
    (Cost.eval fixedBranch.shape (Cost.push (Cost.Value.project .right Cost.Value.empty) neutral)))) 3
  rw [l, r, Cost.pay_empty, show Cost.push Cost.Value.empty neutral = neutral by
    funext i; cases i <;> rfl]
  exact fun i h => h.elim (left i) (right i)

example : Not (Cost.Decreases mask.shape mask.shape.sweep) := by
  intro d
  let .intro n (.intro lt bound) := d.strict maskBound
  have three := tickPay tickUnit (tickPay tickUnit (tickPay tickUnit Cost.Value.empty.base))
  have right : (Cost.eval fixedBranch.shape
      (Cost.push (Cost.Value.project .right Cost.Value.empty) neutral)).has (.tick 3) :=
    tickPay (Cost.Value.base _) three
  have bad := bound 3 (tickPay Cost.Value.empty.base (y := Cost.Value.join _ _)
    (j := 3) (.inr right))
  omega

-- Compare the new cuts in each alternative independently. This works
-- even though the preceding regression rules out a whole-tree drop.
private theorem localSpend : Cost.LocalDecrease spendBranch.shape spendBranch.shape.sweep := by
  have d := spendDecreases
  rw [<- Tree.shape_sweep spendBranch rfl] at d |-
  exact Cost.localOfStrict _ d

example : Cost.LocalDecrease mask.shape mask.shape.sweep :=
  localSpend.plusL (Cost.localOfFree fixedBranch.shape (q := fixedBranch.shape.sweep) rfl)

example : Cost.LocalDecrease (Tree.withR spendBranch spendBranch).shape
    (Tree.withR spendBranch spendBranch).shape.sweep := localSpend.withR localSpend

-- The selected box travels through an exchange, a case split and a
-- second exchange on both sides. Only the first branch copies it.
private def source : Tree .full h [] (.bang u) := .promote .oneR
private def copyInput : Tree .full h [.bang u, .bang u, u] u :=
  .weaken (.derelict (.oneL .id))
private def useInput : Tree .full h [u, u] u := .oneL .id
private def swapped : Tree .full h [.bang u, .plus u u] u :=
  .exchange (.swap _ _ _) (.plusL
    (.exchange (.swap _ _ _) (.contract copyInput))
    (.exchange (.swap _ _ _) (.derelict useInput)))

private theorem routed : Cost.LocalRoute source.shape swapped.shape 0 := by
  apply Cost.LocalRoute.exchange source (r := .swap)
  apply Cost.LocalRoute.plusL source (i := 0)
  . apply Cost.LocalRoute.exchange source (r := .swap)
    exact Cost.LocalRoute.contract (.oneR (g := h)) copyInput rfl rfl rfl rfl
  . apply Cost.LocalRoute.exchange source (r := .swap)
    exact Cost.LocalRoute.derelict (.oneR (g := h)) useInput rfl rfl rfl rfl

example : Cost.LocalDecrease (Tree.cut source swapped).shape
    (Tree.cut source swapped).sweep.val.shape := by
  rw [Tree.shape_sweep _ rfl, Tree.shape, Skeleton.cut_sweep_free rfl rfl]
  exact (Cost.LocalRoute.atHead (p := source.shape) (fun bad => by cases bad)).mp routed

#eval (do
  let t := (tower 5).eliminateCuts (accepted 5)
  let a := mask.eliminateCuts rfl
  let b := exposeBox.eliminateCuts rfl
  let c := (Tree.cut source swapped).eliminateCuts rfl
  unless t.val.check && !t.val.hasCut && a.val.check && !a.val.hasCut &&
      b.val.check && !b.val.hasCut && c.val.check && !c.val.hasCut do
    throw (IO.userError "total elimination failed on reusable or branching cuts")
  IO.println "Total elimination passed nested contractions and both cost counterexamples." : IO Unit)
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BranchInteractionTests

private abbrev sig := ImpredicativeIdentity.signature
private def h : History sig [] [] [] := .empty
private abbrev u : Formula sig [] [] [] := .fixed .one
private abbrev f : Formula sig [] [] [] := .lolli u u

-- Each leaf consumes the same open function in a different way. One applies
-- it, the other returns the box. The producer captures a reusable assumption.
private def producer : Tree .full h [.bang f] f := .derelict .id
private def call : Tree .full h [.bang f, u] u := .derelict (.lolliL .id .id)
private def keep : Tree .full h [.bang f] (.bang f) := .id

example : Terminates (.cut (.promote producer) (.contract (SplitUse.branches call keep))) := by
  apply (SplitUse.contractBranches_iff producer call keep rfl rfl rfl).mpr
  exact .intro (.intro 12 rfl) ((terminatesCutRightIdentity_iff _).mpr (terminatesOfCutFree _ rfl))

-- The shared alternatives may each use both copies.
private def twice : Tree .full h [.bang f, .bang f, u] u :=
  .derelict (.lolliL call .id)
private def choose : Tree .full h [.bang f, .bang f, u] (.fixed .top) := .topR

example : Terminates (.cut (.promote producer) (.contract (.withR twice choose))) := by
  apply (SharedUse.contractWith_iff producer twice choose rfl rfl rfl).mpr
  exact .intro (.intro 40 rfl) (.intro 16 rfl)

-- Two nested splits form three tests, with no constraint on the candidate.
example {a : Formula sig [] [] []} (x : Candidates.Saturated h a) :
    Candidates.Tests (Candidates.exponential x).predicate
      (.contract (SplitUse.branches (.contract (SplitUse.branches .id .id)) .id)) := by
  have leaf := Candidates.identityTest (Candidates.exponential x).membersTerminate
  exact SplitUse.contractTest x _ _ (SplitUse.contractTest x _ _ leaf leaf) leaf

-- Testing a contraction on promoted generators recovers a test applicable
-- to any boxed member, including one whose last rule is not promotion.
example {a b d g} (x : Candidates.Saturated h a) (q : Tree .full h (.bang a :: .bang a :: d) b)
    (nq : Candidates.CheckedTerminating q) (diagonal : forall {j} (v : Tree .full h j a),
      reusable j = true -> x.predicate v -> Terminates (twoUseInteraction (.promote v) (.promote v) q))
    (p : Tree .full h g (.bang a)) (pm : (Candidates.exponential x).predicate p) :
    Terminates (.cut p (.contract q)) :=
  ((SplitUse.contractTest_iff x q).mpr (.intro nq diagonal)).2 p pm

-- The same box supplies both function calls. The first return value is the
-- second argument. The domain candidate and argument may be arbitrary.
example {a b d e} (x : Candidates.Saturated h a) (arg : Tree .full h d a)
    (k : Tree .full h (a :: e) b) (m : x.predicate arg) (t : Candidates.Tests x.predicate k) :
    Terminates (.cut (.promote (.lolliR (.id : Tree .full h [a] a)))
      (.contract (IteratedApplication.twice arg k))) :=
  IteratedApplication.terminates x .id arg k rfl (.intro rfl (fun p hp => x.rightIdentityMember p hp)) m t

-- An application and its continuation can both contain active cuts.
-- The result stays in the same candidate with either evaluation spelling.
example {g d e a b c} (x : Candidates.Saturated h c) (body : Tree .full h (a :: g) b)
    (arg : Tree .full h d a) (k : Tree .full h (b :: e) c)
    (ab : body.check = true) (aa : arg.check = true) (ak : k.check = true) :
    x.predicate (.cut (.lolliR (.cut (.id : Tree .full h [a] a) body))
        (.lolliL arg (.cut (.id : Tree .full h [b] b) k))) <->
      x.predicate (.cut (.cut arg (.cut (.id : Tree .full h [a] a) body))
        (.cut (.id : Tree .full h [b] b) k)) := by
  apply FunctionInteraction.applicationMember_iff <;> simp [Tree.check, fullMode, ab, aa, ak]

-- The function may capture reusable assumptions. Membership of the box
-- supplies the application law and the check on those captures.
example {g a b d e} (x : Candidates.Saturated h a) (y : Candidates.Saturated h b)
    (body : Tree .full h (a :: g) a) (arg : Tree .full h d a) (k : Tree .full h (a :: e) b)
    (boxed : (Candidates.exponential (Candidates.implication x x)).predicate (.promote (.lolliR body)))
    (argMember : x.predicate arg) (acceptsResult : Candidates.FunctionBody x y k) :
    y.predicate (.cut (.promote (.lolliR body)) (.contract (IteratedApplication.twice arg k))) :=
  IteratedApplication.boxedFunctionMember x y body arg k boxed argMember acceptsResult

-- A concrete successful contraction lies outside the local size argument.
-- The first residual has the same producer and a consumer with a live cut.
example : Not (DescendingInteraction (.promote [] (.lolliR .id))
    (.contract (IteratedApplication.twice (.id : Tree .full h [u] u) .id).shape)) := by
  intro descent
  have first := descent.1
  cases first with
  | inl value => cases value with | box child => cases child
  | inr other =>
    cases other with
    | inl neutral => exact neutral
    | inr sizes =>
      cases sizes.2 with
      | inl small => exact Nat.lt_irrefl _ small
      | inr measured => cases measured.1

-- Equal-looking occurrences may exchange positions in a realizer.
example {a b} (x : Candidates.Saturated h b) (p : Tree .full h [a, a] b) :
    x.predicate (.exchange (.swap a a []) p) <-> x.predicate p :=
  x.exchangeMember_iff _ p

-- Both later suppliers fill captures introduced by the preceding one.
private def captured : Tree .full h [.bang u] u := .derelict .id
private def twiceUnit : Tree .full h [.bang u, .bang u] (.tensor u u) :=
  .tensorR (.derelict .id) (.derelict .id)

private def fillCaptures : SharedUse.Substitutions h [.bang u] [] :=
  .supply (.supply (.supply .empty (.promote captured)) (.promote captured)) (.promote .oneR)

example : (fillCaptures.apply (.contract twiceUnit)).check = true := rfl
example : Terminates (fillCaptures.apply (.contract twiceUnit)) := .intro 64 rfl

-- A final observer may have side resources and an unrelated conclusion.
example {a b t c out d} (I : Contextual.Assignment h)
    (q : Tree .full h [.bang a, .bang a] c) (v : Contextual.GeneratorValid I q)
    (p : Tree .full h [.bang b] a) (r : Tree .full h [.bang t] b) (w : Tree .full h [] t)
    (mp : (I (.bang a)).predicate (.promote p)) (mr : (I (.bang b)).predicate (.promote r))
    (mw : (I (.bang t)).predicate (.promote w)) (observer : Tree .full h (c :: d) out)
    (test : Candidates.Tests (I c).predicate observer) :
    Terminates (.cut (.cut (.promote w) (.cut (.promote r) (.cut (.promote p) (.contract q)))) observer) := by
  let s : SharedUse.Substitutions h [.bang a] [] :=
    .supply (.supply (.supply .empty (.promote p)) (.promote r)) (.promote w)
  apply test.2 _ (Contextual.contractUnderSubstitutions q v s _ _)
  . exact .intro (.intro (.intro trivial mp) mr) mw
  . exact .intro (.intro (.intro trivial (.promote p rfl)) (.promote r rfl)) (.promote w rfl)

-- This accepted cut-free proof of a box ends in dereliction.
-- It witnesses the present boundary on substitution at a reusable formula.
example : Not (Contextual.AdmissibleInput (Tree.derelict (.id : Tree .full h [.bang u] (.bang u)))) := by
  intro supplied
  cases supplied 0 rfl with
  | inl eq => cases eq
  | inr gen =>
    let .intro _ (.intro body eq) := gen.1 u rfl
    cases eq

-- Construct the premise as well. This test has no premise-validity
-- hypothesis, and quantifies over every supported substitution sequence.
example (I : Contextual.Assignment h) (box : I (.bang u) = Candidates.exponential (I u)) :
    Contextual.GeneratorValid I
      (.promote (.contract (.weaken (.weaken (.oneR : Tree .full h [] u)))) :
        Tree .full h [.bang u] (.bang u)) := by
  have unit : Contextual.GeneratorValid I (.oneR : Tree .full h [] u) := by
    intro _ s good _
    exact Contextual.valid_emptyContext I _ ((I u).closedValueMember .oneR rfl .one) s good
  let w := Tree.weaken (A := u) (.oneR : Tree .full h [] u)
  have v : Contextual.GeneratorValid I w := by intro _ s ok gs; exact unit.weaken s ok gs
  have two : Contextual.GeneratorValid I (.weaken (A := u) w) := by intro _ s ok gs; exact v.weaken s ok gs
  have one : Contextual.GeneratorValid I (.contract (.weaken (A := u) w)) := by
    intro _ s ok gs; exact two.contract s ok gs
  intro _ s ok gs
  exact one.promote rfl box s ok gs

-- The first identity supplier can have a non-introduction head. Its
-- contextual witness is constructed here, including all future capture cuts.
example (I : Contextual.Assignment h)
    (pre : SharedUse.Substitutions h [.bang u] [.bang u]) (waits : Contextual.OnlyExchanges pre) :
    Contextual.GeneratorValid I (.cut (Tree.weaken (A := u) (.promote (.oneR : Tree .full h [] u)))
      (pre.apply (.id : Tree .full h [.bang u] (.bang u)))) := by
  let closed := Tree.promote (.oneR : Tree .full h [] u)
  have seed : Contextual.GeneratorValid I closed := by
    intro _ s good _
    exact Contextual.valid_emptyContext I _ ((I _).closedValueMember closed rfl (.box .one)) s good
  have input : Contextual.GeneratorValid I (.weaken (A := u) closed) := by
    intro _ s ok gs; exact seed.weaken s ok gs
  intro _ s ok gs
  exact Contextual.identitySubstitution _ input pre waits s ok gs

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BranchInteractionTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureFactCandidateTests

private abbrev sig := ImpredicativeIdentity.signature
private def s : Ty sig.arity := .base 0
private def h : History sig [] [] [s] := .ordinary s .empty
private def t : Term sig [s] s := .var .here
private def equalityFact : Equational.Fact sig [] [s] := .equal t t
private def equality : FactTree h.terms [] equalityFact := .convert t t
private theorem equalityAccepted : equality.check = true :=
  (checkBetaEta_iff t t).mpr (.refl t)

private def evidence : Tree .full h [] (.fact equalityFact) := .facts equality
private def resource : Tree .full h [] (.fixed .one) := .oneR
private theorem resourceMember : Candidates.one.predicate resource := Candidates.oneIntro
private def resourceProof : Tree .full h [] (.fact equalityFact) := .factR equality resource

example : (Candidates.factCandidate equalityFact).predicate evidence :=
  Candidates.factCandidateEvidenceMember equalityFact equality equalityAccepted

example : (Candidates.factCandidate equalityFact).predicate resourceProof :=
  Candidates.factCandidateResourceMember equalityFact equality resource
    equalityAccepted resourceMember

example : (Candidates.cutFreeCandidate h (.fact equalityFact)).predicate resourceProof :=
  Candidates.factCandidateBelowCutFree equalityFact resourceProof
    (Candidates.factCandidateResourceMember equalityFact equality resource
      equalityAccepted resourceMember)

private def closedPureResourceTree :
    Tree .full h []
      ((Interpretation.closedAssignment h).apply (Formula.fact equalityFact)) :=
  resourceProof.retype rfl
    (Interpretation.closedAssignment_apply h (Formula.fact equalityFact)).symm

example : (Interpretation.interpretation (Formula.fact equalityFact)
    (Interpretation.closedAssignment h)).predicate closedPureResourceTree :=
  Interpretation.closed_factCandidateMember h equalityFact resourceProof
    (Candidates.factCandidateResourceMember equalityFact equality resource
      equalityAccepted resourceMember)

private def continuation : Tree .full h [.fact equalityFact] (.fact equalityFact) := .id
private theorem continuationRun : Candidates.CheckedTerminating continuation :=
  .intro rfl (terminatesOfCutFree .id rfl)

example : Interpretation.closedCandidate h (Formula.fact equalityFact) =
    Candidates.factCandidate (h := h) (f := equalityFact) :=
  Interpretation.closedCandidate_fact h equalityFact

example : Candidates.Tests (Candidates.factCandidate equalityFact).predicate
    (.factL equalityFact continuation) :=
  Candidates.factLeftTest continuation continuationRun

example : Candidates.Tests
    (Interpretation.closedCandidate h (Formula.fact equalityFact)).predicate
    (.factL equalityFact continuation) :=
  Interpretation.closed_factLeftTest h equalityFact continuation continuationRun

example {d c} (q : Tree .full h
    (.fact equalityFact :: .fact equalityFact :: d) c)
    (test : Candidates.FactTwoUseTest equalityFact q) :
    Candidates.Tests (Candidates.factCandidate equalityFact).predicate
      (.contractFact equalityFact q) :=
  Candidates.factContractTest q test

example {d c} (q : Tree .full h
    (.fact equalityFact :: .fact equalityFact :: d) c)
    (test : Candidates.FactTwoUseTest equalityFact q) :
    Candidates.Tests
      (Interpretation.closedCandidate h (Formula.fact equalityFact)).predicate
      (.contractFact equalityFact q) :=
  Interpretation.closed_factContractTest h equalityFact q test

example {d c} (q : Tree .full h
    (.fact equalityFact :: .fact equalityFact :: d) c) (checkedRun : Candidates.CheckedTerminating q) :
    Candidates.Tests
      (Interpretation.closedCandidate h (Formula.fact equalityFact)).predicate
      (.contractFact equalityFact q) :=
  Interpretation.closed_factContractTestOfTerminating h equalityFact q checkedRun

example {a b : Formula sig [] [] _} (x : Candidates.Saturated h b) :
    x.predicate (.lolliL (.id : Tree .full h [a] a) (.id : Tree .full h [b] b)) :=
  x.neutralMember _ rfl (.intro rfl trivial)

example (x : Candidates.Saturated h (.fact equalityFact)) : x.predicate evidence :=
  x.closedValueMember evidence equalityAccepted .evidence

example : Not (NeutralCuts.Head (.allPredR .id)) := fun bad => bad

private def twiceBoxed : Tree .full h [] (.bang (.bang (.fixed .one))) :=
  .promote (.promote .oneR)

example {d c} (q : Tree .full h
    (.bang (.bang (.fixed .one)) :: .bang (.bang (.fixed .one)) :: d) c)
    (checkedRun : Candidates.CheckedTerminating q) : Terminates (.cut twiceBoxed (.contract q)) :=
  ClosedValueCuts.cutTerminates twiceBoxed (.box (.box .one)) rfl _ checkedRun.1
    (UnarySweep.contract.terminates q checkedRun.2)

example {g d c} (p : Tree .full h g (.fixed .one)) (member : Candidates.one.predicate p)
    (q : Tree .full h (.fixed .one :: d) c) (checkedRun : Candidates.CheckedTerminating q) :
    Terminates (.cut p q) := (Candidates.oneTestOfTerminating q checkedRun).2 p member

private def evidenceElimination : Tree .full h [.fact equalityFact] (.fact equalityFact) :=
  .cut evidence (.factL equalityFact continuation)
private def resourceElimination : Tree .full h [.fact equalityFact] (.fact equalityFact) :=
  .cut resourceProof (.factL equalityFact continuation)

#eval (do
  unless (evidenceElimination.eliminateCutsWithin 8).isSome do
    throw (IO.userError "pure fact evidence did not eliminate through factL")
  unless (resourceElimination.eliminateCutsWithin 8).isSome do
    throw (IO.userError "resource-carrying fact did not eliminate through factL")
  IO.println "Closed facts use the semantic candidate and its factL test through the actual interpretation." : IO Unit)

private def twoUseContinuation :
    Tree .full h [.fact equalityFact, .fact equalityFact] (.fact equalityFact) :=
  .factL equalityFact (.factL equalityFact (.facts equality))
private def contractionConsumer : Tree .full h [.fact equalityFact] (.fact equalityFact) :=
  .contractFact equalityFact twoUseContinuation
private def evidenceContraction :
    Tree .full h [] (.fact equalityFact) :=
  .cut evidence contractionConsumer
private def resourceContraction :
    Tree .full h [] (.fact equalityFact) :=
  .cut resourceProof contractionConsumer

example : Acc Next evidenceContraction :=
  ClosedValueCuts.accessible evidenceContraction
    (by simp [evidenceContraction, evidence, contractionConsumer, twoUseContinuation,
      Tree.check, fullMode, equalityAccepted]) (And.intro .evidence trivial)

#eval (do
  unless (evidenceContraction.eliminateCutsWithin 12).isSome do
    throw (IO.userError "pure fact evidence did not contract through contractFact")
  unless (resourceContraction.eliminateCutsWithin 12).isSome do
    throw (IO.userError "resource-carrying fact did not contract through contractFact")
  IO.println "Closed facts reduce through reusable contractFact for both seed forms." : IO Unit)

-- Nonempty evidence prefixes can fill, duplicate, or discard a captured
-- equality assumption before the resulting proof is promoted.
example {fs} (I : Contextual.Assignment h) (box : I (.bang (.fixed .one)) = Candidates.exponential (I (.fixed .one)))
    (p : FactTree h.terms fs equalityFact) (m : (I (.fact equalityFact)).predicate (.facts p)) :
    (I (.bang (.fixed .one))).predicate
      (.cut (.facts p) (.promote (.contractFact equalityFact (.factL equalityFact (.factL equalityFact resource))))) := by
  have unit : Contextual.GeneratorValid I resource := by
    intro _ s good _
    exact Contextual.valid_emptyContext I _ ((I _).closedValueMember resource rfl .one) s good
  let dropped := Tree.factL equalityFact resource
  have left : Contextual.GeneratorValid I dropped := by intro _ s ok gs; exact unit.factL equalityFact s ok gs
  have both : Contextual.GeneratorValid I (.factL equalityFact dropped) := by
    intro _ s ok gs; exact left.factL equalityFact s ok gs
  have one : Contextual.GeneratorValid I (.contractFact equalityFact (.factL equalityFact dropped)) := by
    intro _ s ok gs; exact both.contractFact equalityFact s ok gs
  have v : Contextual.GeneratorValid I (.promote (.contractFact equalityFact (.factL equalityFact dropped))) := by
    intro _ s ok gs; exact one.promote rfl box s ok gs
  exact v (.supply .empty (.facts p)) (.intro trivial m) (.intro trivial (.facts p))

private abbrev atomFact : Formula sig [] [] [s] := .fact equalityFact
private def twoInputs : FactTree h.terms [equalityFact, equalityFact] equalityFact := .hyp .head
private def openEvidence : Tree .full h [atomFact, atomFact] atomFact := .facts twoInputs
private def copied : Tree .full h [atomFact, atomFact] (.tensor atomFact atomFact) :=
  .cut openEvidence (.contractFact equalityFact (.tensorR .id .id))

-- Copying the two-assumption producer exposes two cuts. The bound is sharp.
example : copied.check = true := rfl
example : EvidenceCost.work copied.shape = 3 := rfl
example : (copied.reduce 2).val.hasCut = true := rfl
example : (copied.reduce 3).val.hasCut = false :=
  EvidenceCost.terminatesWithin copied rfl (.intro (.intro 1 rfl)
    (.intro trivial (.intro trivial trivial))) 3 (Nat.le_refl 3)

example : ((Tree.cut openEvidence copied).reduce 6).val.hasCut = false :=
  EvidenceCost.terminatesWithin (.cut openEvidence copied) rfl
    (.intro (.intro 1 rfl) (.intro trivial (.intro (.intro 1 rfl)
      (.intro trivial (.intro trivial trivial))))) 6 (Nat.le_refl 6)

example (x : Candidates.Saturated h atomFact) : x.predicate openEvidence :=
  x.evidenceMember openEvidence (n := 2) rfl rfl

private theorem copiedTerminates : Terminates copied :=
  EvidenceCost.cutTerminates openEvidence (n := 2) rfl rfl
    (.contractFact equalityFact (.tensorR .id .id)) rfl (terminatesOfCutFree _ rfl)

#eval (do
  let checkedRun := copied.eliminateCutsOfAccessible rfl (terminatesAccessible copied copiedTerminates)
  unless checkedRun.val.check && !checkedRun.val.hasCut do
    throw (IO.userError "unbounded open evidence cut elimination failed")
  IO.println "Open evidence with two shared assumptions reached a cut-free result without fuel." : IO Unit)

-- The function's captured input is filled before application. Its argument
-- also has two assumptions. Later supplies can target any of the four.
private def beforeCall : SharedUse.Substitutions h [atomFact] [atomFact, atomFact] :=
  .supply .empty openEvidence

private def openCall : Tree .full h [atomFact, atomFact, atomFact, atomFact] atomFact :=
  .cut (beforeCall.apply (.lolliR openEvidence)) (.lolliL openEvidence .id)

private theorem openCallValid (I : Contextual.Assignment h) : Contextual.GeneratorValid I openCall := by
  have mem := (I atomFact).evidenceMember openEvidence (n := 2) rfl rfl
  have body : Contextual.GeneratorValid I openEvidence :=
    Contextual.GeneratorValid.facts I twoInputs rfl
  intro _ s ok gs
  exact Contextual.openApplication (w := .generators) (I := I) openEvidence body beforeCall
    (.intro trivial mem) (.intro trivial (.facts twoInputs)) openEvidence mem (.facts twoInputs)
    continuation (Contextual.receivesIdentity I atomFact) s ok gs

example (I : Contextual.Assignment h) : (I atomFact).predicate (.cut evidence openCall) := by
  have m := (I atomFact).evidenceMember evidence (n := 0) rfl equalityAccepted
  exact openCallValid I (.supply .empty evidence) (.intro trivial m) (.intro trivial (.facts equality))

example (I : Contextual.Assignment h) : Contextual.GeneratorValid I continuation :=
  Contextual.GeneratorValid.factIdentity I equalityFact

-- The operands may contain cuts. The producer can be an application,
-- receive further input under promotion, or end in a rewrite.
example {g d c} (p : Tree .full h g atomFact) (q : Tree .full h (atomFact :: d) c)
    (hp : Candidates.CheckedTerminating p) (hq : Candidates.CheckedTerminating q) : Acc Next (.cut p q) :=
  terminatesAccessible _ (FactTermination.cutTerminates equalityFact p q hp hq)

example (x : Candidates.Saturated h atomFact) : x.predicate openCall := by
  apply (FactTermination.member_iff equalityFact x _).mpr
  exact openCallValid (Candidates.terminatingCandidate h) .empty trivial trivial

example (I : Contextual.Assignment h)
    (arrow : I (.lolli atomFact atomFact) = Candidates.implication (I atomFact) (I atomFact)) :
    Contextual.GeneratorValid I (.lolliR openEvidence) := by
  intro _ s ok gs
  exact Contextual.GeneratorValid.lolliRFact (I := I) (body := openEvidence) equalityFact
    (Contextual.GeneratorValid.facts I twoInputs rfl) arrow (.inr (.intro equalityFact rfl)) s ok gs

example (I : Contextual.Assignment h) : Contextual.Valid I resourceProof := by
  have one : Contextual.Valid I resource := by
    intro _ s ok
    exact Contextual.valid_emptyContext I resource ((I _).closedValueMember resource rfl .one) s ok
  intro _ s ok
  exact one.factR equality equalityAccepted s ok

example {g} (p : Tree .full h g (.fixed .one)) (hp : Candidates.CheckedTerminating p)
    (x : Candidates.Saturated h (.fixed .one)) : x.predicate p :=
  (UnitTermination.member_iff x p).mpr hp

-- An active fact supplier is routed to the discarded assumption.
example (fuel : Nat) :
    ((Tree.cut openCall (.factR equality (.factL equalityFact resource))).reduce fuel).val.hasCut =
      ((Tree.cut openCall (.factL equalityFact resource)).reduce fuel).val.hasCut :=
  Contextual.factRFuel equality equalityAccepted (.factL equalityFact resource) rfl
    (.supply .empty openCall) (.intro trivial rfl) fuel

-- The supplier carries one linear unit. Promotion must leave that unit
-- outside the box and contract only the pure conclusion.
private def paidFact : Tree .full h [.fixed .one] atomFact :=
  .factR equality (.oneL .oneR)
private def boxedConsumer : Tree .full h [atomFact] (.bang (.tensor atomFact atomFact)) :=
  .promote (.contractFact equalityFact (.tensorR .id .id))
private def boxedUse := Tree.cut paidFact boxedConsumer
private theorem paidOk : paidFact.check = true := Bool.and_eq_true_iff.mpr (.intro equalityAccepted rfl)
private theorem boxedRun : Terminates boxedUse :=
  FactTermination.cutTerminates equalityFact paidFact boxedConsumer
    (.intro paidOk (terminatesOfCutFree _ rfl)) (.intro rfl (terminatesOfCutFree _ rfl))

#eval (do
  let out := boxedUse.eliminateCutsOfAccessible (Bool.and_eq_true_iff.mpr (.intro paidOk rfl))
    (terminatesAccessible _ boxedRun)
  unless out.val.check && !out.val.hasCut do
    throw (IO.userError "a non-generator fact failed under promotion and contraction")
  IO.println "A linear unit backed both uses of a fact under promotion without fuel." : IO Unit)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureFactCandidateTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.OperationShapeTests
private abbrev sig := ImpredicativeIdentity.signature
private def h : History sig [] [] [] := .empty
private def nilArgs : Substitution sig [] [] := fun v => nomatch v
private def arrow : Formula sig [] [] [] := .lolli (.fixed .one) (.fixed .one)
private def evidence : InstanceTree h [] arrow arrow :=
  .substitute arrow nilArgs nilArgs (Replacement.identity [] []) (fun v => nomatch v)

example : evidence.head.plan = .lolli := by
  rw [InstanceTree.head_plan]
  rfl

example : (Tree.rewrite (m := .full) evidence (Tree.id : Tree .full h [arrow] arrow)).controlHead =
    some evidence.head.plan :=
  Tree.controlHead_rewrite evidence Tree.id

example : (Tree.rewrite (m := .full) evidence (Tree.id : Tree .full h [arrow] arrow)).controlHead =
    some .lolli := by
  rw [Tree.controlHead_rewrite, InstanceTree.head_plan]
  rfl

example : evidence.head.plan = evidence.head.plan := InstanceTree.head_plan_eq evidence evidence
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.OperationShapeTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportControlTests

private abbrev sig := ImpredicativeIdentity.signature
private def h : History sig [] [] [] := .empty
private def nilArgs : Substitution sig [] [] := fun v => nomatch v
private def arrow : Formula sig [] [] [] := .lolli (.fixed .one) (.fixed .one)
private def evidence : InstanceTree h [] arrow arrow :=
  .substitute arrow nilArgs nilArgs (Replacement.identity [] []) (fun v => nomatch v)
private def source : Tree .full h [arrow] arrow :=
  Tree.rewrite evidence (Tree.id : Tree .full h [arrow] arrow)

example :
    (source.transport (.identity h)).tree.operator = source.operator :=
  Tree.operator_transport source (.identity h)

example : source.operator = 36 := rfl

example :
    (source.transport (.identity h)).tree.controlHead = some .lolli := by
  rw [Tree.controlHead_transport]
  change some (formulaHeadPlan ((WorldMap.identity h).apply arrow)) = some .lolli
  rw [WorldMap.applyIdentity]
  rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportControlTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IndexCastTests

private abbrev one : Formula (ImpredicativeIdentity.signature) [] [] [] := .fixed .one
private def h : History ImpredicativeIdentity.signature [] [] [] := .empty

private theorem identityConclusion :
    (WorldMap.identity h).apply one = one := by
  exact WorldMap.applyIdentity one

private theorem identityContext :
    [(WorldMap.identity h).apply one] = [one] :=
  congrArg (fun a => [a]) identityConclusion

private def identityCertificate : Tree .full h [one] one := .id

example :
    (identityCertificate.retype identityContext identityConclusion).check =
      identityCertificate.check :=
  Tree.retype_check identityContext identityConclusion identityCertificate

example : Terminates
    (identityCertificate.retype identityContext identityConclusion) <->
      Terminates identityCertificate :=
  Tree.retype_terminates_iff identityContext identityConclusion identityCertificate

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IndexCastTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportLawTests

private abbrev sig := ImpredicativeIdentity.signature
private abbrev sort : Ty sig.arity := .base 0
private abbrev target : History sig [sort] [] [sort] := .ordinary sort .empty
private abbrev source : History sig [sort] [[]] [sort] := .predicate [] target
private def atom : Formula sig [sort] [[]] [sort] := .pred .here (fun i => nomatch i)
private def box : Formula sig [sort] [] [sort] := .bang (.fixed .one)
private def mapBox : WorldMap source target := .assignPredicate box (.identity target)
private def bad : Equational.Fact sig [sort] [sort] :=
  .fresh (.head []) (.var .here) (.var .here)

-- The contradictory fact justifies the conclusion in any linear context.
-- Swapping its position gives a producer which must commute before promotion.
private def producer : Tree .full source [atom, .fact bad] (.bang (.fixed .one)) :=
  .exchange (.swap _ _ []) (.absurdFacts (fs := [bad]) (g := [atom])
    (.mk sort (.head []) (.var .here) (.hyp .head)))

private def active := Tree.cut producer (.promote .id)

example : reusable [atom, Formula.fact bad] = false := rfl
example : reusable (mapContext mapBox [atom, Formula.fact bad]) = true := rfl
example : active.check = true := rfl
example : active.sweep.val.hasCut = true := rfl
example : (active.transport mapBox).tree.sweep.val.hasCut = true := rfl
example : (active.reduce 2).val.hasCut = false := rfl
example : ((active.transport mapBox).tree.reduce 2).val.hasCut = false :=
  (active.transport_residual mapBox 2 rfl).trans rfl

example : (active.sweep.val.transport mapBox).tree.Agrees
    (active.transport mapBox).tree.sweep.val := active.transport_sweep mapBox rfl

example (n : Nat) : ((active.reduce n).val.transport mapBox).tree.Agrees
    ((active.transport mapBox).tree.reduce n).val := active.transport_reduce mapBox n rfl

example : Acc Next (active.transport mapBox).tree :=
  (active.transport_accessible_iff mapBox rfl).mpr (terminatesAccessible active (.intro 2 rfl))

-- The action is coherent even when the second map changes the term context.
example (t : Ty sig.arity) :
    (((active.transport mapBox).tree.transport (.dropOrdinary target t)).tree.retype
      (composeContext mapBox (.dropOrdinary target t) _)
      (mapBox.applyComposition (.dropOrdinary target t) _)).Agrees
      (active.transport (mapBox.compose (.dropOrdinary target t))).tree :=
  active.transport_compose mapBox (.dropOrdinary target t) rfl

example (n : Nat) :
    (Exists fun q => (active.transport mapBox).tree.eliminateCutsWithin n = some q) <->
    (Exists fun r => active.eliminateCutsWithin n = some r) := active.transport_success_iff mapBox n rfl

open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

example (x : Saturated source (.bang (.fixed .one))) :
    (x.push mapBox).predicate (producer.transport mapBox).tree <-> x.predicate producer :=
  x.transportMember_iff mapBox producer rfl

example (x : Saturated source atom) :
    Tests (d := []) (x.push mapBox).predicate ((Tree.id (m := .full) (g := source)
      (A := atom)).transport mapBox).tree <-> Tests x.predicate .id :=
  x.transportTest_iff mapBox .id rfl

-- A repeated resource is selected by occurrence, even when both have
-- literally the same formula and the permutation exchanges them.
example :
    (Permutation.swap atom atom []).route.pull 0 = (1, Route.nil) := rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportLawTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InterpretationTests

open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
open Logic.HigherOrder.Quantified (weakeningSubstitution)

-- Replacement is natural for the complete history-indexed interpretation,
-- not only for atomic replacement parameters.
example {S : Signature} {N : List (Ty S.arity)}
    {P T Q : List (List (Ty S.arity))} {G0 H0 : List (Ty S.arity)}
    {k : History S N Q H0} (a : Formula S N P G0)
    (r : Replacement S N P T G0) (e : Assignment k T G0) :
    interpretation (a.replace r) e =
      Saturated.retype (Assignment.applyReplacement r e a).symm
        (interpretation a (e.replacement r)) :=
  interpretation_replace a r e

-- Arbitrary predicate parameters remain coherent when two world maps have
-- the same extracted substitution.
example {S : Signature} {N : List (Ty S.arity)}
    {P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)}
    {h : History S N P G} {k : History S N Q H}
    {a : Formula S N P G} (x : Saturated h a)
    (m n : WorldMap h k) (same : m.SameSubstitution n) :
    Saturated.retype (same.apply a) (x.push m) = x.push n :=
  Saturated.pushSame x m n same

-- The generated replacement parameter is the required candidate family for
-- an arbitrary replacement body, under substitution and world transport.
example {S : Signature} {N : List (Ty S.arity)}
    {T : List (List (Ty S.arity))} {G D : List (Ty S.arity)}
    {Q : List (List (Ty S.arity))} {H : List (Ty S.arity)}
    {k : History S N Q H}
    {K : List (Ty S.arity)} (e : Assignment k T D)
    (f : Assignment k T G) (sigma : Substitution S D G)
    (arguments : (f.arguments K).restrictTerms
      (underArguments K sigma) = e.arguments K)
    (value : Formula S N T (K ++ D)) :
    (f.replacementParameter
        (value.substitute (underArguments K sigma))).Same
      (e.replacementParameter value) :=
  Assignment.replacementParameter_substitute e f sigma arguments value

example {S : Signature} {N : List (Ty S.arity)}
    {T : List (List (Ty S.arity))} {G : List (Ty S.arity)}
    {Q R : List (List (Ty S.arity))} {H J : List (Ty S.arity)}
    {k : History S N Q H}
    {l : History S N R J} {K : List (Ty S.arity)}
    (e : Assignment k T G) (value : Formula S N T (K ++ G))
    (m : WorldMap k l) :
    ((e.replacementParameter value).transport m).Same
      ((e.transport m).replacementParameter value) :=
  Assignment.replacementParameter_transport e value m

-- Captured replacement assignments agree beneath each kind of binder.
example {S : Signature} {N : List (Ty S.arity)}
    {P T : List (List (Ty S.arity))} {G : List (Ty S.arity)}
    {Q : List (List (Ty S.arity))} {H : List (Ty S.arity)}
    {k : History S N Q H}
    {s : Ty S.arity} (r : Replacement S N P T G)
    (e : Assignment k T G) (allowed : List.Mem s N) :
    ((e.fresh s allowed).replacement
        (r.mapTerms (weakeningSubstitution s))).Same
      ((e.replacement r).fresh s allowed) :=
  Assignment.replacementFresh allowed r e

example {S : Signature} {N : List (Ty S.arity)}
    {P T : List (List (Ty S.arity))} {G : List (Ty S.arity)}
    {Q : List (List (Ty S.arity))} {H : List (Ty S.arity)}
    {k : History S N Q H}
    {K : List (Ty S.arity)} (r : Replacement S N P T G)
    (e : Assignment k T G) (p : Parameter k K) :
    ((e.predicate p).replacement (r.lift K)).Same
      ((e.replacement r).predicate p) :=
  Assignment.replacementPredicate r e p

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InterpretationTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InnermostTests
open Innermost
private abbrev h : History ImpredicativeIdentity.signature [] [] [] := .empty
private abbrev u : Formula ImpredicativeIdentity.signature [] [] [] := .fixed .one
private def producer : Tree .free h [] u := .oneR
private def consumer : Tree .free h [u] u := .id
private def redex := Tree.cut (producer.reclassify .full) (consumer.reclassify .full)
private def result := (producer.cutTotal consumer rfl rfl).val.reclassify .full

private theorem rootStep : Reduces result redex := cutTotal_step producer consumer rfl rfl

private def start := Tree.tensorR redex redex
private def left := Tree.tensorR result redex
private def right := Tree.tensorR redex result
private def done := Tree.tensorR result result

example : start.check = true := rfl
example : start.cutCount = 2 := rfl
example : Acc Reduces start := Innermost.termination.apply start

-- The first steps really are different. Both schedules reach the same tree.
private def leftCount {g c} : Tree .full h g c -> Nat
  | .tensorR p _ => p.cutCount
  | _ => 0

example : Not (left = right) := by
  intro same
  have eq : result.cutCount = redex.cutCount := congrArg leftCount same
  have := rootStep.count
  omega

private theorem leftFirst : Steps 2 done start :=
  .cons (.tensorRLeft rootStep) (.cons (.tensorRRight rootStep) (.nil _))

private theorem rightFirst : Steps 2 done start :=
  .cons (.tensorRRight rootStep) (.cons (.tensorRLeft rootStep) (.nil _))

example : done = (start.eliminateCuts rfl).val.reclassify .full :=
  (maximalRun leftFirst rfl ((rightFirst.terminal_iff rfl).mpr rfl)).2.2.2

example : Exists fun q => Steps left.cutCount q left /\ Steps right.cutCount q right :=
  Run.confluent (show Steps 1 left start from .cons (.tensorRLeft rootStep) (.nil _))
    (show Steps 1 right start from .cons (.tensorRRight rootStep) (.nil _)) rfl

-- An outer cut must wait for its premises. Either inner cut can go first.
private def inner := Tree.cut (consumer.reclassify .full) (consumer.reclassify .full)
private def nested := Tree.cut redex inner

example : nested.cutCount = 3 := rfl
example : Reduces (.cut result inner) nested := .cutLeft rootStep
example : Exists fun q => Reduces (Tree.cut redex q) nested :=
  .intro _ (.cutRight (cutTotal_step consumer consumer rfl rfl))

example {q} (step : Reduces q nested) : q.hasCut = true := by
  have count : 3 = q.cutCount + 1 := step.count
  apply Bool.eq_true_of_ne_false
  intro no
  have zero := (Tree.cutCount_zero_iff q).mpr no
  omega

example (n : Nat) : Acc Reduces (ImpredicativeIdentity.chain n) :=
  Innermost.termination.apply _

-- Contraction can turn one cut into two in a single sweep.
private def box : Tree .full h [] (.bang u) := .promote .oneR
private def uses : Tree .full h [.bang u, .bang u] (.tensor u u) :=
  .tensorR (.derelict .id) (.derelict .id)
private def duplicate := Tree.cut box (.contract uses)

example : duplicate.check = true := rfl
example : duplicate.cutCount = 1 := rfl
example : duplicate.sweep.val.cutCount = 2 := rfl
example : Not (Reduces duplicate.sweep.val duplicate) := by
  intro step
  have count := step.count
  change 1 = 2 + 1 at count
  cases count

example : Steps 1 ((duplicate.eliminateCuts rfl).val.reclassify .full) duplicate :=
  cutFreeResultReachable duplicate rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InnermostTests

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InversionTests
private abbrev sig := ImpredicativeIdentity.signature
private abbrev h : History sig [] [[]] [] := .predicate [] .empty
private abbrev atom : Formula sig [] [[]] [] := .pred .here (fun i => nomatch i)
private abbrev pair := Formula.tensor atom atom
private abbrev both := Formula.conj atom atom
private abbrev sum := Formula.plus atom atom

private def short : Tree .full h [pair] pair := .id
private def expanded : Tree .full h [pair] pair := .tensorL (.tensorR .id .id)

-- The two cut-free proofs have the same sequent. Only one has exhausted inversion.
example : short.check = true := rfl
example : short.hasCut = false := rfl
example : short.checkEager = false := rfl
example : expanded.checkEager = true := rfl
example (n : Nat) : (expanded.invertThrough rfl n).val = expanded.reclassify .free :=
  expanded.invertThrough_eager rfl n rfl

-- A surrounding choice must not hide a premature identity in its premise.
private def late : Tree .full h [both] (.plus both atom) := .plusR1 .id
example : late.inversionOK (some 0) = true := rfl
example : late.inversionOK (some 1) = false := rfl
example : late.checkEager = false := rfl
example : (Tree.plusR1 (B := atom) (Tree.withR (.withL1 .id) (.withL2 .id)) :
    Tree .full h [both] (.plus both atom)).checkEager = true := rfl

-- An invertible assumption can occur away from the head, even behind
-- an identical pair of atoms. Exchange alone cannot satisfy the test.
private def buried : Tree .full h [atom, atom, pair] (.tensor pair pair) :=
  .tensorR (.tensorR .id .id) .id
example : buried.inversionOK (some 0) = false := rfl
example : (Tree.exchange (.reflexive _) buried).checkEager = false := rfl

private def throughCut : Tree .full h [pair] pair := .cut short short
private def branch : Tree .full h [sum] sum := .id
private def fn : Tree .full h [.lolli atom atom] (.lolli atom atom) := .id
private def boxed : Tree .full h [.bang atom] (.bang atom) := .id
private def units : Tree .full h [.fixed .one] (.fixed .one) := .id
private abbrev s : Ty sig.arity := .base 0
private abbrev test : Formula sig [] [[]] [s] :=
  .fact (.equal (.var .here) (.var .here))
private abbrev quant := Formula.all s test
private abbrev someTerm := Formula.ex s test
private def allId : Tree .full h [quant] quant := .id
private def exId : Tree .full h [someTerm] someTerm := .id
private abbrev somePred : Formula sig [] [] [] := .exPred [] atom
private def predId : Tree .full .empty [somePred] somePred := .id
private def polyId : Tree .full .empty [ImpredicativeIdentity.poly] ImpredicativeIdentity.poly := .id

example : Inversion.right [atom] (.bang atom) = false := rfl
example : Inversion.right [.bang atom] (.bang atom) = true := rfl
example : throughCut.checkEager = false := rfl
example : (Tree.topR : Tree .full h [pair] (.fixed .top)).checkEager = true := rfl
example : (Tree.zeroL : Tree .full h [.fixed .zero] both).checkEager = true := rfl

#eval (do
  unless !(late.eagerWithin rfl 0).isSome && (late.eagerWithin rfl 1).isSome do
    throw (IO.userError "the second inversion phase must cross the disjunction choice")
  unless (short.eagerWithin rfl 3).isSome && (buried.eagerWithin rfl 3).isSome &&
      (throughCut.eagerWithin rfl 3).isSome && (branch.eagerWithin rfl 3).isSome &&
      (fn.eagerWithin rfl 3).isSome && (boxed.eagerWithin rfl 3).isSome &&
      (units.eagerWithin rfl 3).isSome do
    throw (IO.userError "propositional inversion failed")
  unless (allId.eagerWithin rfl 3).isSome && (exId.eagerWithin rfl 3).isSome &&
      (predId.eagerWithin rfl 3).isSome && (polyId.eagerWithin rfl 4).isSome do
    throw (IO.userError "quantifier inversion failed")
  IO.println "Eager inversion passed choices, exchange, cut and all four eigenvariable rules." : IO Unit)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InversionTests

namespace Logic.Tests.ContextShape

open Formula Certificate.CutElimination
variable {m : Mode} {A B : Formula}

example : Within m 1 [A] A := .intro .id (Nat.le_refl _)
example : Not (Within m 0 [A] A) := by
  intro p
  let .intro t ht := p
  exact Nat.not_le_of_gt t.heightPositive ht

example : Within m 2 [] one := Within.mono (i := 1) (.intro .oneR (Nat.le_refl _)) (by decide)
example : Within m 2 [A] (A & A) :=
  Within.withRight (i := 1) (j := 1) (.intro .id (Nat.le_refl _)) (.intro .id (Nat.le_refl _))
example : Within m 3 [A, A] (A ** A) :=
  Within.sharedTensor (G := [A]) (H := [A]) (D := []) (i := 1) (j := 1)
    (.intro .id (Nat.le_refl _)) (.intro .id (Nat.le_refl _)) Reusable.nil (.refl _)
example (i n : Nat) : Not (Within .full n [atom i] (atom i ** atom i)) :=
  fun p => noDuplication i (within_iff.mp (.intro n p))

example : Within m 6 [!A] (A ** A) := by
  have use : Within m 2 [!A] A := .intro (.derelict .id) (Nat.le_refl _)
  exact Within.sharedTensor (G := []) (H := []) (K := []) (D := [!A])
    use use Reusable.nil.cons (.refl _)

example : Within m 9 [!A, !A] (A ** A) := by
  have use : Within m 3 [!A, !A] A := .intro (.weaken (.derelict .id)) (Nat.le_refl _)
  exact Within.sharedTensor (G := []) (H := []) (K := []) (D := [!A, !A])
    use use (Reusable.cons (Reusable.cons Reusable.nil)) (.refl _)

-- The two-premise example from the design. The box is at the front after weakening.
example : Within m 7 [A, !B] (A ** B) := by
  have left : Within m 2 [!B, A] A := .intro (.weaken .id) (Nat.le_refl _)
  have right : Within m 2 [!B] B := .intro (.derelict .id) (Nat.le_refl _)
  exact Within.sharedTensor (G := [A]) (H := []) (K := [A]) (D := [!B])
    (left.exchange (.swap _ _ _)) right Reusable.nil.cons (.refl _)

example (i : Nat) : Not (Within .free 2 [atom i, !B] (atom i)) := (exchangeCost i B).2
example (i : Nat) : Not (Reusable [atom i]) := by
  intro h
  let .intro _ eq := h (List.mem_cons_self ..)
  cases eq
example : Not (Reusable [one & A]) := by
  intro h
  let .intro _ eq := h (List.mem_cons_self ..)
  cases eq
example : persistent [atom 0, !A, atom 0, !A] = [!A, !A] := rfl
example : linear [atom 0, !A, atom 0, !A] = [atom 0, atom 0] := rfl
example : (Proof.cut (G := [A]) (D := []) (A := A) (C := A) rfl .id .id).height = 2 := rfl
example : Not (Mode.free = Mode.full) := by intro h; cases h

end Logic.Tests.ContextShape

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ContextBundle

variable {S : Signature} {N G : List (Ty S.arity)} {P : List (List (Ty S.arity))}
variable {m : Mode} {h : History S N P G} {a b : Formula S N P G}

example (p : Derives m h [a] b) (g : Context S N P G) :
    Derives m h (a :: g) (.tensor b (bundle g)) :=
  (frames_iff a b).mp (frame p) g

-- A genuine nullary predicate binder covers arbitrary open, repeated frames.
example (p : Derives m h [a] b) : Derives m h [] (allFrames a b) := allFramesIntro p
example (p : Derives m h [] (allFrames a b)) :
    Derives m h [a, b, b] (.tensor b (bundle [b, b])) :=
  (allFrames_iff a b).mp p [b, b]
example (p : Derives m h [] (allFrames a b)) :
    Derives m h [.tensor a (allFrames a b)] (.tensor b (allFrames a b)) :=
  allFramesUse p (allFrames a b)

example (p : Derives m h [bundle [a, a], b] b) : Derives m h [a, a, b] b :=
  (derive_iff [a, a] [b] b).mpr p
example : Derives m h [bundle []] (.fixed .one) := (derive_iff [] [] _).mp .oneR
example (m : Mode) (h : History S N P G) : Not (Reusable [Formula.tensor a.bang b.bang]) := by
  intro reuse
  have bad := shapeSeparation m h a b
  exact bad.2.2.2 reuse

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ContextBundle

namespace Logic.TransitionFrame.Countdown

example : (passive (List Nat)).Total (Star join zero (fun g => g = [9,9])) (3,[9,9]) :=
  framed 3 [9,9]
example : Not ((extended overwrite).Partial (Star join zero (fun b => b = true)) (1,true)) :=
  liftInsufficientForPartial.2.2
example : Not ((extended spin).Total (Star join zero (fun b => b = true)) (1,true)) :=
  liftInsufficientForTotal.2.2.2

end Logic.TransitionFrame.Countdown

namespace Logic.Tests.ReasoningSyntax

open Logic.Reasoning

inductive TestSort where
  | node
  | count
  deriving DecidableEq

inductive TestFunction where
  | first
  | second
  | rank
  deriving DecidableEq

inductive TestRelation where
  | edge
  deriving DecidableEq

def testFunctionId : TestFunction -> Nat
  | .first => 0
  | .second => 1
  | .rank => 2

def testRelationId : TestRelation -> Nat
  | .edge => 3

def testSignature : Signature TestSort where
  Function := TestFunction
  Relation := TestRelation
  functionId := testFunctionId
  relationId := testRelationId
  functionArguments
    | .first => []
    | .second => []
    | .rank => [.node]
  functionResult
    | .first => .node
    | .second => .node
    | .rank => .count
  relationArguments
    | .edge => [.node, .node]
  functionId_injective := by
    intro f g h
    cases f <;> cases g <;> simp [testFunctionId] at h
    all_goals rfl
  relationId_injective := by
    intro p q h
    cases p
    cases q
    rfl

example : Var [TestSort.node] TestSort.node := Var.head TestSort.node

example :
    (Var.head (V := [TestSort.node]) TestSort.node =
      Var.tail TestSort.node (Var.head (V := []) TestSort.node)) -> False :=
  Var.head_ne_tail (Var.head (V := []) TestSort.node)

example : Var [TestSort.node, TestSort.count] TestSort.node :=
  Var.head TestSort.node

example : Var [TestSort.node, TestSort.count] TestSort.count :=
  Var.tail TestSort.node (Var.head TestSort.count)

example (s : TestSort) : (Var [] s -> False) := Var.empty s

example {V : List TestSort} {s : TestSort} (x y : Var V s)
    (h : Var.weaken TestSort.count x = Var.weaken TestSort.count y) : x = y :=
  Var.weaken_injective TestSort.count h

example {V : List TestSort} {s : TestSort} (x : Var V s) :
    (Var.weaken s x = Var.head (V := V) s) -> False :=
  Var.weaken_ne_head x

example {V : List TestSort} {s : TestSort} (x : Var V s) :
    Var.identity x = x :=
  Var.identity_apply x

example : (testSignature.functionId .first = testSignature.functionId .second) -> False :=
  by decide

example : testSignature.functionArguments .first = ([] : List TestSort) :=
  rfl

example : testSignature.functionArguments .second = ([] : List TestSort) :=
  rfl

example : testSignature.functionResult .first = TestSort.node :=
  rfl

example : testSignature.functionResult .rank = TestSort.count :=
  rfl

example : testSignature.relationArguments .edge = [TestSort.node, TestSort.node] :=
  rfl

def firstClosed : Term testSignature [] TestSort.node :=
  .apply (signature := testSignature) (V := []) (f := TestFunction.first)
    (fun i : Fin 0 => Fin.elim0 i)

def secondClosed : Term testSignature [] TestSort.node :=
  .apply (signature := testSignature) (V := []) (f := TestFunction.second)
    (fun i : Fin 0 => Fin.elim0 i)

def rankOf (x : Term testSignature [] TestSort.node) :
    Term testSignature [] TestSort.count :=
  .apply (signature := testSignature) (V := []) (f := TestFunction.rank)
    (fun i : Fin 1 => Fin.cases x (fun j : Fin 0 => Fin.elim0 j) i)

def edgeOf (x y : Term testSignature [] TestSort.node) : Form testSignature [] :=
  .atom (signature := testSignature) (V := []) (p := TestRelation.edge)
    (fun i : Fin 2 =>
      Fin.cases x (fun j : Fin 1 =>
        Fin.cases y (fun k : Fin 0 => Fin.elim0 k) j) i)

example :
    (firstClosed = secondClosed) -> False := by
  intro h
  unfold firstClosed secondClosed at h
  injection h with f_eq _
  cases f_eq

example : Form testSignature [] := .eq firstClosed secondClosed

example : Form testSignature [] := edgeOf firstClosed secondClosed

example : Form testSignature [] :=
  .conj (.eq firstClosed firstClosed)
    (.disj .false (.imp .false .false))

example : Form testSignature [] :=
  .all TestSort.node
    (.ex TestSort.node
      (.eq (.var (Var.head TestSort.node)) (.var (Var.head TestSort.node))))

example : Form testSignature [] :=
  .all TestSort.node
    (.all TestSort.node
      (.imp
        (.eq (.var (Var.head TestSort.node))
          (.var (Var.tail TestSort.node (Var.head TestSort.node))))
        .false))

example {V : List TestSort} {sort : TestSort} (x y : Var V sort) :
    (Term.var (signature := testSignature) x =
      Term.var (signature := testSignature) y) -> x = y :=
  Term.var_injective

example {V : List TestSort}
    (xs ys : (i : Fin (testSignature.functionArguments TestFunction.first).length) ->
      Term testSignature V ((testSignature.functionArguments TestFunction.first)[i])) :
    (Term.apply (signature := testSignature) TestFunction.first xs =
      Term.apply (signature := testSignature) TestFunction.first ys) -> xs = ys :=
  Term.apply_injective

def swapOld : Ren [TestSort.node, TestSort.node]
    [TestSort.node, TestSort.node]
  | _, .head _ => .tail TestSort.node (.head TestSort.node)
  | _, .tail _ x =>
      match x with
      | .head _ => .head TestSort.node

def freeNewest : Var [TestSort.node, TestSort.node, TestSort.node]
    TestSort.node :=
  .tail TestSort.node (.head TestSort.node)

def freeOlder : Var [TestSort.node, TestSort.node, TestSort.node]
    TestSort.node :=
  .tail TestSort.node (.tail TestSort.node (.head TestSort.node))

def swappedBody : Form testSignature
    [TestSort.node, TestSort.node, TestSort.node] :=
  .eq (.var freeNewest) (.var freeOlder)

example :
    Form.rename (Ren.lift TestSort.node swapOld) swappedBody =
      .eq (.var freeOlder) (.var freeNewest) :=
  rfl

example :
    Ren.lift TestSort.node swapOld TestSort.node
      (Var.head (V := [TestSort.node, TestSort.node]) TestSort.node) =
    Var.head (V := [TestSort.node, TestSort.node]) TestSort.node :=
  rfl

example {V W U : List TestSort} (sigma : Ren W U) (rho : Ren V W)
    (sort : TestSort) (x : Var V sort) :
    Ren.lift TestSort.node (Ren.comp sigma rho) sort
        (.tail TestSort.node x) =
      Ren.comp (Ren.lift TestSort.node sigma)
        (Ren.lift TestSort.node rho) sort (.tail TestSort.node x) :=
  Ren.lift_comp TestSort.node sigma rho sort (.tail TestSort.node x)

example {V W : List TestSort} (rho : Ren V W)
    (sort : TestSort) (x : Var V sort) :
    Ren.lift TestSort.node rho sort
        (Ren.weaken TestSort.node sort x) =
      Ren.weaken TestSort.node sort (rho sort x) :=
  Ren.lift_weaken TestSort.node rho sort x

example {V : List TestSort} {sort : TestSort}
    (t : Term testSignature V sort) :
    Term.rename (Ren.identity V) t = t :=
  Term.rename_identity t

example {V W U : List TestSort} (sigma : Ren W U) (rho : Ren V W)
    {sort : TestSort} (t : Term testSignature V sort) :
    Term.rename sigma (Term.rename rho t) =
      Term.rename (Ren.comp sigma rho) t :=
  Term.rename_comp sigma rho t

example {V : List TestSort} (formula : Form testSignature V) :
    Form.rename (Ren.identity V) formula = formula :=
  Form.rename_identity formula

example {V W U : List TestSort} (sigma : Ren W U) (rho : Ren V W)
    (formula : Form testSignature V) :
    Form.rename sigma (Form.rename rho formula) =
      Form.rename (Ren.comp sigma rho) formula :=
  Form.rename_comp sigma rho formula

example {V : List TestSort}
    (hypotheses : List (Form testSignature V)) :
    Form.renameList (Ren.identity V) hypotheses = hypotheses :=
  Form.renameList_identity hypotheses

def yUnderBinder : Var [TestSort.node, TestSort.node] TestSort.node :=
  .head TestSort.node

def outerXUnderBinder : Var [TestSort.node, TestSort.node] TestSort.node :=
  .tail TestSort.node (.head TestSort.node)

def universalXY : Form testSignature [TestSort.node] :=
  .all TestSort.node
    (.eq (.var yUnderBinder) (.var outerXUnderBinder))

def existentialXY : Form testSignature [TestSort.node] :=
  .ex TestSort.node
    (.eq (.var yUnderBinder) (.var outerXUnderBinder))

def replaceOuter : Sub testSignature [TestSort.node] []
  | _, .head _ => firstClosed

example :
    Form.subst replaceOuter universalXY =
      .all TestSort.node
        (.eq (.var (Var.head (V := []) TestSort.node))
          (Term.rename (Ren.weaken TestSort.node) firstClosed)) :=
  rfl

example :
    Form.subst replaceOuter existentialXY =
      .ex TestSort.node
        (.eq (.var (Var.head (V := []) TestSort.node))
          (Term.rename (Ren.weaken TestSort.node) firstClosed)) :=
  rfl

example {V W : List TestSort} {sort : TestSort}
    (sigma : Sub testSignature V W)
    (value : Term testSignature V sort) (body : Term testSignature (sort :: V) sort) :
    Term.subst sigma (Term.openBinder value body) =
      Term.openBinder (Term.subst sigma value)
        (Term.subst (Sub.lift sort sigma) body) :=
  Term.subst_open sigma value body

example {V : List TestSort} {sort : TestSort} {result : TestSort}
    (value : Term testSignature V sort)
    (term : Term testSignature V result) :
    Term.openBinder value (Term.rename (Ren.weaken sort) term) = term :=
  Term.open_weaken sort value term

example {V : List TestSort} {sort : TestSort} {result : TestSort}
    (value : Term testSignature V sort) (x : Var V result) :
    Term.openBinder value (.var (Var.tail sort x)) = .var x :=
  Term.open_var_tail value x

example {V : List TestSort} {sort : TestSort}
    (value : Term testSignature V sort) :
    Term.openBinder value (.var (Var.head (V := V) sort)) = value :=
  Term.open_var_head value

example {V W U : List TestSort} {sort : TestSort}
    (tau : Sub testSignature W U) (sigma : Sub testSignature V W)
    (x : Var V sort) :
    Sub.lift sort (Sub.comp tau sigma) sort (.tail sort x) =
      Sub.comp (Sub.lift sort tau) (Sub.lift sort sigma) sort
        (.tail sort x) :=
  Sub.lift_comp sort tau sigma sort (.tail sort x)

example {V : List TestSort} {sort : TestSort}
    (sigma : Sub testSignature V V)
    (value : Term testSignature V sort) (body : Form testSignature (sort :: V)) :
    Form.subst sigma (Form.openBinder value body) =
      Form.openBinder (Term.subst sigma value)
        (Form.subst (Sub.lift sort sigma) body) :=
  Form.subst_open sigma value body

example {V : List TestSort} {sort : TestSort}
    (value : Term testSignature V sort) (formula : Form testSignature V) :
    Form.openBinder value (Form.rename (Ren.weaken sort) formula) = formula :=
  Form.open_weaken sort value formula

example {V : List TestSort}
    (hypotheses : List (Form testSignature V)) :
    Form.substList (Sub.identity testSignature V) hypotheses = hypotheses :=
  Form.substList_identity hypotheses

example {V W U : List TestSort}
    (tau : Sub testSignature W U) (sigma : Sub testSignature V W)
    (hypotheses : List (Form testSignature V)) :
    Form.substList tau (Form.substList sigma hypotheses) =
      Form.substList (Sub.comp tau sigma) hypotheses :=
  Form.substList_comp tau sigma hypotheses

-- Reasoning logic R05: assumption use, introduction, elimination and equality.
abbrev RDerives {V : List TestSort}
    (mode : Logic.Reasoning.RMode)
    (hypotheses : List (Form testSignature V))
    (formula : Form testSignature V) : Prop :=
  Logic.Reasoning.Derives testSignature mode hypotheses formula

def simpleAtom : Form testSignature [] := edgeOf firstClosed secondClosed

example : RDerives .full [simpleAtom] simpleAtom :=
  .hyp (List.Mem.head _)

example : RDerives .free [simpleAtom] simpleAtom :=
  .hyp (List.Mem.head _)

example :
    RDerives .full [simpleAtom] (.conj simpleAtom simpleAtom) :=
  .conjIntro
    (.hyp (List.Mem.head (a := simpleAtom) (as := [])))
    (.hyp (List.Mem.head (a := simpleAtom) (as := [])))

example : RDerives .free [] (.imp simpleAtom simpleAtom) :=
  .impIntro (.hyp (List.Mem.head _))

example : RDerives .free
    [.imp simpleAtom (.eq firstClosed firstClosed),
      simpleAtom] (.eq firstClosed firstClosed) :=
  .impElim
    (.hyp (List.Mem.head _))
    (.hyp (List.Mem.tail
      (Form.imp simpleAtom (Form.eq firstClosed firstClosed))
      (List.Mem.head (as := []))))

example : RDerives .free []
    (.all TestSort.node
      (.eq (.var (Var.head (V := []) TestSort.node))
        (.var (Var.head (V := []) TestSort.node)))) :=
  .allIntro TestSort.node
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))
    (.eqRefl (.var (Var.head (V := []) TestSort.node)))

def universalClosed : Form testSignature [] :=
  .all TestSort.node
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))

example : RDerives .free [universalClosed]
    (.eq firstClosed firstClosed) :=
  .allElim
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))
    firstClosed
    (.hyp (List.Mem.head _))

def existentialClosed : Form testSignature [] :=
  .ex TestSort.node
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))

example : RDerives .free [] existentialClosed :=
  .exIntro
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))
    secondClosed
    (.eqRefl secondClosed)

example : RDerives .free [existentialClosed]
    (.eq firstClosed firstClosed) :=
  .exElim
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))
    (.eq firstClosed firstClosed)
    (.hyp (List.Mem.head _))
    (.eqRefl (Term.rename (Ren.weaken TestSort.node) firstClosed))

example : RDerives .free
    [.eq firstClosed secondClosed] (.eq secondClosed firstClosed) :=
  Logic.Reasoning.Derives.equality_symm (.hyp (List.Mem.head _))

example : RDerives .free
    [.eq firstClosed secondClosed, .eq secondClosed firstClosed]
    (.eq firstClosed firstClosed) :=
  Logic.Reasoning.Derives.equality_trans
    (.hyp (List.Mem.head _))
    (.hyp (List.Mem.tail _ (List.Mem.head _)))

def nestedEqualitySlot : Form testSignature [TestSort.node] :=
  .all TestSort.node
    (.eq (.var (Var.head (V := [TestSort.node]) TestSort.node))
      (.var (Var.tail TestSort.node (Var.head TestSort.node))))

example : RDerives .free
    [.eq firstClosed secondClosed,
      Form.openBinder firstClosed nestedEqualitySlot]
    (Form.openBinder secondClosed nestedEqualitySlot) :=
  .eqReplace
    (.hyp (List.Mem.head _))
    nestedEqualitySlot
    (.hyp (List.Mem.tail _ (List.Mem.head _)))

example : RDerives .full [] (.eq firstClosed firstClosed) :=
  .comp Logic.Reasoning.FullOnly.full
    (.eqRefl firstClosed)
    (.hyp (List.Mem.head _))

example (allowed : Logic.Reasoning.FullOnly .free) : False :=
  Logic.Reasoning.fullOnly_free allowed

-- Reasoning logic R06: reusable-context transport and syntax actions.
def closedEquality : Form testSignature [] :=
  .eq firstClosed firstClosed

example : RDerives .free [simpleAtom, closedEquality] closedEquality :=
  Logic.Reasoning.Derives.weaken (extra := simpleAtom)
    (.hyp (List.Mem.head (as := []) (a := closedEquality)))

example : RDerives .free [closedEquality, simpleAtom] simpleAtom :=
  Logic.Reasoning.Derives.exchange
    (List.Perm.swap closedEquality simpleAtom [])
    (.hyp (List.Mem.head (as := [closedEquality]) (a := simpleAtom)))

example : RDerives .free [simpleAtom, closedEquality] closedEquality :=
  Logic.Reasoning.Derives.contract
    (.hyp (List.Mem.tail simpleAtom
      (List.Mem.tail simpleAtom
        (List.Mem.head (as := []) (a := closedEquality)))))

def nodeHead : Var [TestSort.node, TestSort.node] TestSort.node :=
  .head TestSort.node

def nodeOlder : Var [TestSort.node, TestSort.node] TestSort.node :=
  .tail TestSort.node (.head TestSort.node)

def nodeIdentityFormula : Form testSignature [TestSort.node, TestSort.node] :=
  .eq (.var nodeHead) (.var nodeOlder)

example : RDerives .free
    [Form.rename swapOld nodeIdentityFormula]
    (Form.rename swapOld nodeIdentityFormula) :=
  Logic.Reasoning.Derives.rename swapOld
    (mode := .free)
    (.hyp (H := [nodeIdentityFormula]) (List.Mem.head (as := [])))

def firstSubstitution : Sub testSignature [TestSort.node] [] :=
  fun _ x =>
    match x with
    | .head _ => firstClosed

def outerUnderUniversal : Var [TestSort.node, TestSort.node] TestSort.node :=
  .tail TestSort.node (.head TestSort.node)

theorem universalSelfProof : Logic.Reasoning.Derives testSignature .free []
    (.all TestSort.node
      (.eq (.var outerUnderUniversal) (.var outerUnderUniversal))) :=
  .allIntro TestSort.node
    (.eq (.var outerUnderUniversal) (.var outerUnderUniversal))
    (.eqRefl (.var outerUnderUniversal))

example : RDerives .free []
    (Form.subst firstSubstitution
      (.all TestSort.node
        (.eq (.var outerUnderUniversal) (.var outerUnderUniversal)))) :=
  Logic.Reasoning.Derives.subst firstSubstitution universalSelfProof

-- Reasoning logic R07: simultaneous substitution and cut elimination.
theorem duplicatedEqualityConsumer : Logic.Reasoning.Derives testSignature .free
    [closedEquality] (.conj closedEquality closedEquality) :=
  .conjIntro
    (.hyp (List.Mem.head (as := []) (a := closedEquality)))
    (.hyp (List.Mem.head (as := []) (a := closedEquality)))

example : Logic.Reasoning.Derives testSignature .free []
    (.conj closedEquality closedEquality) :=
  Logic.Reasoning.Derives.substituteFree duplicatedEqualityConsumer (by
    intro formula member
    cases member with
    | head _ => exact .eqRefl firstClosed
    | tail _ older => cases older)

example : Logic.Reasoning.Derives testSignature .free []
    (.conj closedEquality closedEquality) :=
  Logic.Reasoning.Derives.cutAdmissible (.eqRefl firstClosed)
    duplicatedEqualityConsumer

theorem fullComposedEquality :
    Logic.Reasoning.Derives testSignature .full [] closedEquality :=
  .comp Logic.Reasoning.FullOnly.full
    (.eqRefl firstClosed)
    (.hyp (List.Mem.head (as := []) (a := closedEquality)))

example : Logic.Reasoning.Derives testSignature .free [] closedEquality :=
  Logic.Reasoning.Derives.eliminateCuts fullComposedEquality

example : Logic.Reasoning.Derives testSignature .full [] closedEquality :=
  Logic.Reasoning.Derives.embedFree (.eqRefl firstClosed)

def closedUniversalSelf : Form testSignature [] :=
  .all TestSort.node
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))

theorem closedUniversalSelfProof :
    Logic.Reasoning.Derives testSignature .full [] closedUniversalSelf :=
  .allIntro TestSort.node
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))
    (.eqRefl (.var (Var.head (V := []) TestSort.node)))

theorem composedBelowExistential :
    Logic.Reasoning.Derives testSignature .full [] closedUniversalSelf :=
  .exElim
    (.eq (.var (Var.head (V := []) TestSort.node))
      (.var (Var.head (V := []) TestSort.node)))
    closedUniversalSelf
    (.exIntro
      (.eq (.var (Var.head (V := []) TestSort.node))
        (.var (Var.head (V := []) TestSort.node)))
      secondClosed (.eqRefl secondClosed))
    (.comp Logic.Reasoning.FullOnly.full
      (.eqRefl (.var (Var.head (V := []) TestSort.node)))
      ((Logic.Reasoning.Derives.rename (Ren.weaken TestSort.node)
          (mode := .full) closedUniversalSelfProof).transport (by
        intro formula member
        cases member)))

example : Logic.Reasoning.Derives testSignature .free [] closedUniversalSelf :=
  Logic.Reasoning.Derives.eliminateCuts composedBelowExistential

-- Reasoning logic R08-R09: independent Kripke models and soundness.
inductive TwoWorld where
  | early
  | late
  deriving DecidableEq

def twoWorldFrame : Logic.Reasoning.KripkeFrame where
  World := TwoWorld
  le := fun first second => first = .late -> second = .late
  refl := by
    intro world
    exact id
  trans := by
    intro first second third firstSecond secondThird
    exact fun firstLate => secondThird (firstSecond firstLate)

def twoWorldModel :
    Logic.Reasoning.KripkeModel TestSort testSignature where
  frame := twoWorldFrame
  Carrier := fun _ => Unit
  functionInterpretation := fun _ _ => ()
  relationInterpretation := fun _ world _ => world = .late
  relation_monotone := by
    intro relation first second arguments order holds
    exact order holds

def noWorldValues : Logic.Reasoning.Env twoWorldModel [] :=
  fun _ entry => by cases entry

example : Form.Forces twoWorldModel .late noWorldValues simpleAtom :=
  rfl

theorem earlyAtomNotForced :
    (Form.Forces twoWorldModel .early noWorldValues simpleAtom) -> False := by
  simp [Form.Forces, simpleAtom, edgeOf, twoWorldModel]

theorem twoWorldExcludedMiddleNotForced :
    (Form.Forces twoWorldModel .early noWorldValues
      (.disj simpleAtom (.imp simpleAtom .false))) -> False := by
  intro holds
  cases holds with
  | inl atomHolds => exact earlyAtomNotForced atomHolds
  | inr implicationHolds =>
      have order : twoWorldFrame.le .early .late := by
        intro earlyLate
        cases earlyLate
      have atomLate : Form.Forces twoWorldModel .late noWorldValues simpleAtom :=
        rfl
      exact implicationHolds .late order atomLate

def excludedMiddleAtom : Form testSignature [] :=
  .disj simpleAtom (.imp simpleAtom .false)

example : Logic.Reasoning.Derives testSignature .free []
    (.eq firstClosed firstClosed) := by
  exact .eqRefl firstClosed

example : Form.Forces twoWorldModel .early noWorldValues
    (.eq firstClosed firstClosed) := by
  let proof : Logic.Reasoning.Derives testSignature .free []
      (.eq firstClosed firstClosed) := .eqRefl firstClosed
  exact proof.soundness twoWorldModel .early noWorldValues (by
    intro formula member
    cases member)

theorem excludedMiddleNotDerivable
    (proof : Logic.Reasoning.Derives testSignature .full [] excludedMiddleAtom) :
    False := by
  have satisfied := proof.soundness twoWorldModel .early noWorldValues (by
    intro formula member
    cases member)
  exact twoWorldExcludedMiddleNotForced satisfied

example (proof : Logic.Reasoning.Derives testSignature .full
    ([] : List (Form testSignature [])) (.false (V := []))) : False :=
  Logic.Reasoning.consistent (signature := testSignature) .full proof

-- Reasoning logic R10: ordered, nonrecursive declarations by level.
abbrev reasoningDefinitions :
    Logic.Reasoning.DefinitionSignature TestSort testSignature where
  dataCount := 2
  propositionCount := 2
  resourceCount := 2
  atomCount := 1
  dataArguments := fun _ => []
  dataResult := fun _ => .node
  propositionArguments := fun _ => []
  resourceArguments := fun _ => []
  atomArguments := fun _ => []

abbrev definedData0 : Fin reasoningDefinitions.dataCount := Fin.mk 0 (by decide)
abbrev definedData1 : Fin reasoningDefinitions.dataCount := Fin.mk 1 (by decide)
abbrev definedProposition0 : Fin reasoningDefinitions.propositionCount :=
  Fin.mk 0 (by decide)
abbrev definedResource0 : Fin reasoningDefinitions.resourceCount :=
  Fin.mk 0 (by decide)
abbrev definedAtom0 : Fin reasoningDefinitions.atomCount := Fin.mk 0 (by decide)

def identityDataBody :
    Logic.Reasoning.DataExpr reasoningDefinitions [] TestSort.node :=
  .term firstClosed

def quantifiedDataCall : Logic.Reasoning.PropositionExpr reasoningDefinitions [] :=
  .all TestSort.node
    (.eq
      (.call definedData0 (fun i =>
        nomatch i))
      (.term (.var (Var.head TestSort.node))))

def resourceProduct : Logic.Reasoning.ResourceExpr reasoningDefinitions [] :=
  .tensor
    (.atom definedAtom0 (fun i => nomatch i))
    .one

def orderedDeclarations :
    List (Logic.Reasoning.Declaration reasoningDefinitions) :=
  [.data definedData0 identityDataBody,
   .proposition definedProposition0 quantifiedDataCall,
   .resource definedResource0 resourceProduct]

example : (Logic.Reasoning.check orderedDeclarations).isOk = true := by decide

def selfRecursiveDeclaration :
    List (Logic.Reasoning.Declaration reasoningDefinitions) :=
  [.data definedData0
    (.call definedData0 (fun i => nomatch i))]

example : Logic.Reasoning.blocksData definedData0 true
    (Logic.Reasoning.check selfRecursiveDeclaration) = true := by decide

def mutualRecursiveDeclarations :
    List (Logic.Reasoning.Declaration reasoningDefinitions) :=
  [.data definedData0 (.call definedData1 (fun i => nomatch i)),
   .data definedData1 (.call definedData0 (fun i => nomatch i))]

example : Logic.Reasoning.blocksData definedData1 true
    (Logic.Reasoning.check mutualRecursiveDeclarations) = true := by decide

def danglingDeclaration :
    List (Logic.Reasoning.Declaration reasoningDefinitions) :=
  [.data definedData0
    (.call definedData1 (fun i => nomatch i))]

example : Logic.Reasoning.blocksData definedData1 false
    (Logic.Reasoning.check danglingDeclaration) = true := by decide

def duplicateDeclarations :
    List (Logic.Reasoning.Declaration reasoningDefinitions) :=
  [.data definedData0 identityDataBody,
   .data definedData0 identityDataBody]

example : (Logic.Reasoning.check duplicateDeclarations).isOk = false := by decide

example : Logic.Reasoning.asResource
    (Logic.Reasoning.TypedValue.proposition quantifiedDataCall) = none := rfl

def expandedIdentityTerm : Term testSignature [] TestSort.node :=
  firstClosed

def expandedIdentityTable :
    Logic.Reasoning.DataTable (signature := testSignature) reasoningDefinitions :=
  (Logic.Reasoning.emptyDataTable reasoningDefinitions).set
    definedData0 expandedIdentityTerm

def namedIdentityCall :
    Logic.Reasoning.DataExpr reasoningDefinitions [] TestSort.node :=
  .call definedData0 (fun i => nomatch i)

theorem namedIdentityCall_expands :
    namedIdentityCall.expand expandedIdentityTable = .ok firstClosed := by
  simp [namedIdentityCall, expandedIdentityTable, Logic.Reasoning.DataTable.set,
    Logic.Reasoning.DataExpr.expand, Logic.Reasoning.sequenceFin,
    Logic.Reasoning.argumentSub, expandedIdentityTerm]
  rw [Term.subst_congr _ (Sub.identity testSignature [])
    (by intro sort entry; cases entry) firstClosed]
  rw [Term.subst_identity]

def declarationInterpretation :
    Logic.Reasoning.DataInterpretation twoWorldModel reasoningDefinitions where
  interpret := fun _ _ => ()

theorem expandedIdentityTable_agrees :
    Logic.Reasoning.DataExpr.TableAgrees declarationInterpretation
      expandedIdentityTable := by
  intro name body member environment arguments
  intro terms
  rfl

example : Term.eval (model := twoWorldModel) (V := []) noWorldValues
    firstClosed =
    Logic.Reasoning.DataExpr.eval declarationInterpretation
      (model := twoWorldModel) (V := []) noWorldValues
      namedIdentityCall := by
  exact Logic.Reasoning.DataExpr.expand_preserves_eval
    declarationInterpretation expandedIdentityTable
    expandedIdentityTable_agrees (model := twoWorldModel) (V := [])
    noWorldValues namedIdentityCall firstClosed namedIdentityCall_expands

end Logic.Tests.ReasoningSyntax

namespace Logic.Tests.ReasoningData

open Logic.Reasoning

example : Logic.Reasoning.Data.Natural.depth
    (.successor (.successor .zero)) = 2 := rfl

theorem natural_depth_induction (value : Logic.Reasoning.Data.Natural.Code) :
    Logic.Reasoning.Data.Natural.depth value = Logic.Reasoning.Data.Natural.depth value :=
  Logic.Reasoning.Data.Natural.induction
    (fun candidate => Logic.Reasoning.Data.Natural.depth candidate =
      Logic.Reasoning.Data.Natural.depth candidate)
    rfl (fun _ _ => rfl) value

example : Logic.Reasoning.Data.modeTag .full = 0 := rfl
example : Logic.Reasoning.Data.modeTag .free = 1 := rfl

theorem every_mode_is_displayed (mode : Logic.Reasoning.Data.ModeTag) :
    mode = .full \/ mode = .free :=
  Logic.Reasoning.Data.modeTag_coverage mode

theorem formula_atom_is_not_one (label : Nat) :
    Logic.Reasoning.Data.FormulaCode.atom label = .one -> False :=
  Logic.Reasoning.Data.FormulaCode.atom_ne_one label

theorem formula_cons_injective
    {headLeft headRight : Logic.Reasoning.Data.FormulaCode}
    {tailLeft tailRight : Logic.Reasoning.Data.FormulaList}
    (equal : Logic.Reasoning.Data.FormulaList.cons headLeft tailLeft =
      .cons headRight tailRight) :
    headLeft = headRight /\ tailLeft = tailRight :=
  Logic.Reasoning.Data.FormulaList.cons_injective equal

theorem evidence_identity_is_not_exchange :
    Logic.Reasoning.Data.EvidenceCode.identity = .exchange -> False :=
  Logic.Reasoning.Data.EvidenceCode.identity_ne_exchange

theorem generated_natural_reflexivity :
    GeneratedDerives Logic.Reasoning.GeneratedExamples.description .free []
      (.all Logic.Reasoning.GeneratedExamples.ValueSort.number
        (Logic.Reasoning.GeneratedExamples.reflexiveMotive
          Logic.Reasoning.GeneratedExamples.ValueSort.number)) :=
  Logic.Reasoning.GeneratedExamples.natural_reflexivity

theorem generated_natural_roundtrip :
    GeneratedDerives Logic.Reasoning.GeneratedExamples.description .free []
      (.all Logic.Reasoning.GeneratedExamples.ValueSort.number
        (Logic.Reasoning.GeneratedExamples.reflexiveMotive
          Logic.Reasoning.GeneratedExamples.ValueSort.number)) :=
  GeneratedDerives.eliminateCuts (GeneratedDerives.embedFree
    Logic.Reasoning.GeneratedExamples.natural_reflexivity)

theorem generated_parameter_renaming :
    GeneratedDerives Logic.Reasoning.GeneratedExamples.description .free
      (Form.renameList Logic.Reasoning.GeneratedExamples.shiftParameter
        [Logic.Reasoning.GeneratedExamples.parameterFormula])
      (Form.rename Logic.Reasoning.GeneratedExamples.shiftParameter
        (.all Logic.Reasoning.GeneratedExamples.ValueSort.number
          (Logic.Reasoning.GeneratedExamples.parameterMotive
            Logic.Reasoning.GeneratedExamples.ValueSort.number))) :=
  Logic.Reasoning.GeneratedExamples.parameter_renaming

theorem generated_parameter_substitution :
    GeneratedDerives Logic.Reasoning.GeneratedExamples.description .free
      (Form.substList Logic.Reasoning.GeneratedExamples.parameterToZero
        [Logic.Reasoning.GeneratedExamples.parameterFormula])
      (Form.subst Logic.Reasoning.GeneratedExamples.parameterToZero
        (.all Logic.Reasoning.GeneratedExamples.ValueSort.number
          (Logic.Reasoning.GeneratedExamples.parameterMotive
            Logic.Reasoning.GeneratedExamples.ValueSort.number))) :=
  Logic.Reasoning.GeneratedExamples.parameter_substitution

-- Reusing one R function for two distinct displayed constructors cannot
-- supply the description's required injectivity proof.
theorem generated_duplicate_constructor_rejected
    {left right : Logic.Reasoning.GeneratedExamples.description.Constructor}
    (different : (left = right) -> False)
    (sameFunction : Logic.Reasoning.GeneratedExamples.description.function left =
      Logic.Reasoning.GeneratedExamples.description.function right) : False :=
  (Logic.Reasoning.GeneratedExamples.description.function_ne_of_constructor_ne
    different) sameFunction

-- The inductive rule's case argument has type
-- `forall constructor, ...`. A function that omits a displayed constructor
-- therefore cannot form an induction node.
theorem generated_induction_case_is_total
    {mode : RMode} {V : List Logic.Reasoning.GeneratedExamples.ValueSort}
    {H : List (Form Logic.Reasoning.GeneratedExamples.signature V)}
    (motive : forall sort : Logic.Reasoning.GeneratedExamples.ValueSort,
      Form Logic.Reasoning.GeneratedExamples.signature (sort :: V))
    (cases : forall constructor :
      Logic.Reasoning.GeneratedExamples.description.Constructor,
      GeneratedDerives Logic.Reasoning.GeneratedExamples.description mode H
        (Form.inductionCase Logic.Reasoning.GeneratedExamples.description
          motive constructor))
    (constructor : Logic.Reasoning.GeneratedExamples.description.Constructor) :
    GeneratedDerives Logic.Reasoning.GeneratedExamples.description mode H
      (Form.inductionCase Logic.Reasoning.GeneratedExamples.description
        motive constructor) :=
  GeneratedDerives.induct_case_obligation motive cases constructor

end Logic.Tests.ReasoningData

namespace Logic.Tests.ReasoningRecursion

open Logic.Reasoning
open Logic.Reasoning.ListRecursionExamples

theorem append_associativity :
    RecursiveDerives functionRank appendDefinition appendChecked .free []
      (.all ValueSort.list (associativityMotive ValueSort.list)) :=
  appendAssociativity

theorem append_associativity_after_cut_roundtrip :
    RecursiveDerives functionRank appendDefinition appendChecked .free []
      (.all ValueSort.list (associativityMotive ValueSort.list)) :=
  RecursiveDerives.eliminateCuts
    (RecursiveDerives.embedFree appendAssociativity)

theorem length_two_checked :
    lengthCode (cons twoNumber (cons oneNumber nil)) = twoNumber :=
  length_two

theorem maximum_two_checked :
    maximumCode (cons twoNumber (cons oneNumber nil)) = twoNumber :=
  maximum_two

theorem strict_order_examples :
    numberLess zero zero = false /\
      numberLess zero (successor zero) = true /\
      numberLess (successor zero) zero = false :=
  And.intro numberLess_zero_zero
    (And.intro numberLess_zero_one numberLess_one_zero)

theorem generated_equality_positive :
    Data.Tree.equal description.grammar nil nil = true :=
  equal_nil_positive

theorem generated_equality_negative :
    Data.Tree.equal description.grammar nil
        (cons oneNumber nil) = false :=
  equal_nil_cons_negative oneNumber nil

theorem missing_length_case_rejected :
    (forall constructor : description.ConstructorAt ValueSort.list,
      (partialLengthEquation constructor).isSome) -> False :=
  Logic.Reasoning.ListRecursionExamples.missing_length_case_rejected

theorem unchanged_append_input_rejected :
    (appendDefinition.DirectChild consConstructor consParameter) -> False :=
  append_unchanged_input_rejected

end Logic.Tests.ReasoningRecursion

namespace Logic.Tests.ReasoningBoundedProof

open Logic.Reasoning.BoundedProof

theorem identity_check : identityTree.check = true := identityTree_valid

theorem tensor_check : tensorTree.check = true := tensorTree_valid

theorem exchange_check : exchangeTree.check = true := exchangeTree_valid

theorem invalid_child_rejected :
    invalidTensorTree.check = false := invalidTensorTree_rejected

theorem dropped_occurrence_rejected :
    (.exchange
      { mode := .free, context := [p], conclusion := p }
      identityTree .nil : Tree).check = false :=
  Logic.Reasoning.BoundedProof.dropped_occurrence_rejected

theorem exchange_height :
    HeightDerives .free 3 [q, p] (.tensor p q) := exchangeTree_height

theorem bound_has_height_derivation :
    exists height : Nat,
      HeightDerives .free height [p] p /\ height <= 1 :=
  Bound.heightDerives identity_bound

end Logic.Tests.ReasoningBoundedProof

namespace Logic.Tests.ReasoningScopedBinder

open Logic.Reasoning.ScopedBinderTrial

theorem quotation_commutes_with_opening
    {S : Type} (signature : Reasoning.Signature S)
    {scope : List S} {argument : S}
    (value : Reasoning.Term signature scope argument)
    (relation : signature.Relation)
    (arguments : (index : Fin
      (signature.relationArguments relation).length) ->
        Reasoning.Term signature (argument :: scope)
          (signature.relationArguments relation)[index]) :
    quoteRelation signature [] relation
        (fun index => Reasoning.Term.subst
          (Reasoning.Sub.head argument value) (arguments index)) =
      (quoteRelation signature [0] relation arguments).openBinder 0
        (quoteTerm signature [] value) :=
  quote_open signature value arguments

theorem concrete_bound_and_free_are_distinct :
    (quotedBoundOccurrence = quotedFreeOccurrence) -> False :=
  quoted_occurrences_distinct

theorem opening_replaces_only_the_bound_occurrence :
    openedOccurrenceBody.arguments (Fin.mk 0 (by decide)) =
        RawTerm.apply TestFunction.wrap
          (fun _ => RawTerm.free .value 1) /\
      openedOccurrenceBody.arguments (Fin.mk 1 (by decide)) =
        RawTerm.free .value 0 :=
  And.intro opening_instantiates_bound_occurrence
    opening_retains_free_occurrence

theorem opened_occurrences_remain_distinct :
    (openedOccurrenceBody.arguments (Fin.mk 0 (by decide)) =
      openedOccurrenceBody.arguments (Fin.mk 1 (by decide))) -> False :=
  opened_occurrences_distinct

end Logic.Tests.ReasoningScopedBinder

namespace Logic.Tests.ReasoningScopeHistory

open Logic.Reasoning.ScopeHistoryTrial

theorem later_variable_may_use_earlier_nominal :
    laterReference.RespectsSupport fixedHistory :=
  later_reference_respects_support

theorem earlier_variable_cannot_use_later_nominal :
    Not (earlierReference.RespectsSupport fixedHistory) :=
  earlier_reference_rejected

theorem earlier_substitution_misses_exact_support :
    Not (Term.Available (fixedHistory.take earlierReference.position)
      (Term.nominal n)) :=
  earlier_reference_value_unavailable

theorem split_branches_use_the_same_history :
    Split leftBranch rightBranch :=
  branches_are_split

theorem split_history_is_fixed_on_both_sides :
    leftBranch.history = fixedHistory /\
      rightBranch.history = fixedHistory :=
  branches_share_one_history

theorem checked_binding_lookup_has_one_sort
    {history : List Declaration} {bindings : List Binding}
    (context : BindingContext history bindings)
    {left right : Binding}
    (leftMember : Occurs left bindings)
    (rightMember : Occurs right bindings)
    (sameKey : left.key = right.key) :
    left.sort = right.sort :=
  BindingContext.lookup_sort_unique context leftMember rightMember sameKey

theorem distinct_variables_can_have_same_sort_and_name :
    (yBinding.key = zBinding.key -> False) /\
      yBinding.sort = zBinding.sort /\
      yBinding.denotes = zBinding.denotes /\
      BindingContext fixedHistory [yBinding, zBinding] :=
  distinct_keys_same_sort_and_name

theorem pair_of_branches_uses_one_earlier_name :
    leftBranch.UsesName n /\ rightBranch.UsesName n :=
  pair_branches_refer_to_same_earlier_name

theorem absent_in_one_selected_binding_list :
    Not (emptyBranch.UsesName n) /\ leftBranch.UsesName n :=
  name_absent_in_one_selection

theorem local_absence_is_not_global_freshness :
    (forall binding, Occurs binding emptyBranch.bindings ->
      binding.denotes = n -> False) /\
      Not (FreshNominal fixedHistory n) :=
  local_lookup_does_not_prove_global_freshness

end Logic.Tests.ReasoningScopeHistory

namespace Logic.Tests.ReasoningUnifiedModel

open Logic.Reasoning
open Logic.Reasoning.DataModelTrial

theorem natural_quotation_evaluates
    {value : Nat} :
    Term.eval emptyEnvironment (quoteNumber value) = value :=
  eval_quoteNumber value

theorem list_quotation_evaluates
    {values : List Nat} :
    Term.eval emptyEnvironment (quoteList values) = values :=
  eval_quoteList values

theorem recursive_operations_agree_with_quotation :
    (forall leftValue rightValue : Nat,
      Term.eval emptyEnvironment
          (additionTerm (quoteNumber leftValue) (quoteNumber rightValue)) =
        leftValue + rightValue) /\
    (forall leftValue rightValue : List Nat,
      Term.eval emptyEnvironment
          (appendTerm (quoteList leftValue) (quoteList rightValue)) =
        leftValue ++ rightValue) /\
    (forall values : List Nat,
      Term.eval emptyEnvironment (lengthTerm (quoteList values)) =
        values.length) /\
    (forall values : List Nat,
      Term.eval emptyEnvironment (maximumTerm (quoteList values)) =
        maximumValues values) :=
  evaluation_agrees_with_recursive_interpretation

theorem representative_closed_evaluations :
    Term.eval emptyEnvironment
        (additionTerm (quoteNumber 2) (quoteNumber 3)) = 5 /\
      Term.eval emptyEnvironment
          (appendTerm (quoteList [1, 2]) (quoteList [3, 1])) =
        [1, 2, 3, 1] /\
      Term.eval emptyEnvironment
          (lengthTerm (quoteList [1, 2, 3, 1])) = 4 /\
      Term.eval emptyEnvironment
          (maximumTerm (quoteList [1, 4, 2])) = 4 :=
  And.intro closed_two_plus_three closed_append_length_maximum

theorem combined_signature_is_consistent (mode : RMode)
    (proof : Logic.Reasoning.Derives signature mode
      ([] : List (Form signature [])) (.false (V := []))) : False :=
  Logic.Reasoning.DataModelTrial.consistent mode proof

end Logic.Tests.ReasoningUnifiedModel

namespace Logic.Tests.ReasoningSpecificationData

open Logic.Reasoning
open Logic.Reasoning.Specification.Propositional

theorem quotation_respects_every_data_constructor :
    quoteMode ModeCode.full = fullModeTerm /\
      quoteLabel 0 = labelZeroTerm /\
      quoteFormula (FormulaCode.atom 0) =
        formulaAtomTerm (quoteLabel 0) /\
      quoteFormula FormulaCode.one = formulaOneTerm /\
      quoteFormula (FormulaCode.tensor atomP atomP) =
        formulaTensorTerm (quoteFormula atomP) (quoteFormula atomP) /\
      quoteFormula (FormulaCode.lolli atomP FormulaCode.one) =
        formulaLolliTerm (quoteFormula atomP) (quoteFormula FormulaCode.one) /\
      quoteFormula (FormulaCode.conj atomP FormulaCode.one) =
        formulaConjTerm (quoteFormula atomP) (quoteFormula FormulaCode.one) /\
      quoteFormula (FormulaCode.plus atomP FormulaCode.one) =
        formulaPlusTerm (quoteFormula atomP) (quoteFormula FormulaCode.one) /\
      quoteFormula FormulaCode.top = formulaTopTerm /\
      quoteFormula FormulaCode.zero = formulaZeroTerm /\
      quoteFormula bangP = formulaBangTerm (quoteFormula atomP) /\
      quoteContext [] = contextNilTerm /\
      quoteContext [bangP, atomP] =
        contextConsTerm (quoteFormula bangP)
          (quoteContext [atomP]) := by
  simp [quoteMode_full, quoteLabel_zero, quoteFormula_atom,
    quoteFormula_one, quoteFormula_tensor, quoteFormula_lolli,
    quoteFormula_conj, quoteFormula_plus, quoteFormula_top,
    quoteFormula_zero, quoteFormula_bang, quoteContext_nil,
    quoteContext_cons, bangP]

theorem all_intended_values_are_represented :
    (forall mode : ModeCode, exists term : Term signature [] .mode,
      Term.eval emptyEnvironment term = mode) /\
      (forall label : Nat, exists term : Term signature [] .label,
        Term.eval emptyEnvironment term = label) /\
      (forall formula : FormulaCode,
        exists term : Term signature [] .formula,
          Term.eval emptyEnvironment term = formula) /\
      (forall context : ContextCode,
        exists term : Term signature [] .context,
          Term.eval emptyEnvironment term = context) :=
  every_carrier_value_represented

theorem quotation_is_injective_on_all_data :
    Function.Injective quoteMode /\
      Function.Injective quoteLabel /\
      Function.Injective quoteFormula /\
      Function.Injective quoteContext :=
  And.intro quoteMode_injective
    (And.intro quoteLabel_injective
      (And.intro quoteFormula_injective quoteContext_injective))

theorem reuse_is_checked_on_the_five_required_contexts :
    checkReusable [atomP, atomP] = false /\
      checkReusable [atomPP] = false /\
      checkReusable [bangP, bangP] = true /\
      checkReusable [bangTensored] = false /\
      checkReusable [oneConjP] = false :=
  reusable_classification

theorem context_surface_operations_are_checked :
    appendContext [atomP] [bangP] = [atomP, bangP] /\
      contextLength [atomP, bangP] = 2 /\
      Occurs bangP [atomP, bangP] /\
      Not (Occurs FormulaCode.one [atomP, bangP]) :=
  context_operations_checked

end Logic.Tests.ReasoningSpecificationData

namespace Logic.Tests.ReasoningPermutationWitness

open Logic.Reasoning.Specification.Propositional

theorem standard_and_witness_permutations_agree
    {Item : Type} [DecidableEq Item] {source target : List Item} :
    List.Perm source target <->
      exists witness : Witness Item, witness.check source target = true :=
  Witness.perm_iff_exists_check

theorem repeated_occurrence_is_preserved :
    List.Perm [permP, permQ, permP] [permQ, permP, permP] /\
      repeatedWitness.check [permP, permQ, permP]
        [permQ, permP, permP] = true :=
  And.intro repeatedWitness_is_permutation repeatedWitness_is_valid

theorem equal_entries_can_be_swapped_at_two_positions :
    List.Perm [permP, permP] [permP, permP] /\
      equalEntryWitness.check [permP, permP] [permP, permP] = true :=
  And.intro equal_entry_swap_is_permutation equalEntryWitness_is_valid

theorem distinct_singleton_is_rejected :
    Not (exists witness : Witness FormulaCode,
      witness.check [permP] [permQ] = true) :=
  no_false_singleton_witness

end Logic.Tests.ReasoningPermutationWitness

namespace Logic.Tests.ReasoningSelection

open Logic.Reasoning.Specification.Propositional

theorem selection_is_exactly_membership
    {Item : Type} {item : Item} {source : List Item} :
    (exists residual : List Item, Select item source residual) <->
      List.Mem item source :=
  select_iff_member

theorem selection_removes_exactly_one_position
    {Item : Type} {item : Item} {source residual : List Item}
    (selection : Select item source residual) :
    source.length = residual.length + 1 :=
  selection.length

theorem selected_occurrence_gives_a_permutation
    {Item : Type} {item : Item} {source residual : List Item}
    (selection : Select item source residual) :
    List.Perm source (item :: residual) :=
  selection.perm

theorem permutation_transports_a_selected_occurrence
    {Item : Type} {item : Item}
    {source target residual : List Item}
    (permutation : List.Perm source target)
    (selection : Select item target residual) :
    exists sourceResidual : List Item,
      Select item source sourceResidual /\
        List.Perm sourceResidual residual :=
  perm_pullback_selection permutation selection

theorem selection_in_append_stays_on_one_side
    {Item : Type} {item : Item}
    {front suffix residual : List Item}
    (selection : Select item (front ++ suffix) residual) :
    (exists frontResidual : List Item,
      Select item front frontResidual /\
        residual = frontResidual ++ suffix) \/
      (exists suffixResidual : List Item,
        Select item suffix suffixResidual /\
          residual = front ++ suffixResidual) :=
  select_append selection

theorem ordered_partition_implies_permutation
    {Item : Type} {source left right : List Item}
    (partition : Part source left right) :
    List.Perm source (left ++ right) :=
  partition.perm

theorem permutation_recovers_an_ordered_partition
    {Item : Type} {source left right : List Item}
    (permutation : List.Perm source (left ++ right)) :
    exists first second : List Item,
      Part source first second /\
        List.Perm left first /\ List.Perm right second :=
  perm_to_part permutation

theorem repeated_occurrences_select_to_different_residuals :
    Select selectionP [selectionP, selectionQ, selectionP]
        [selectionQ, selectionP] /\
      Select selectionP [selectionP, selectionQ, selectionP]
        [selectionP, selectionQ] :=
  And.intro select_first_repeated_occurrence
    select_last_repeated_occurrence

theorem ordered_partition_retains_repeated_entries :
    Part [permP, permP] [] [permP, permP] /\
      Part [permP, permP] [permP, permP] [] :=
  And.intro ordered_partition_with_empty_output
    ordered_partition_can_retain_every_position

theorem unordered_split_is_not_an_ordered_partition :
    List.Perm [permP, permQ, permR] ([permR, permP] ++ [permQ]) /\
      Not (Part [permP, permQ, permR] [permR, permP] [permQ]) :=
  split_does_not_imply_ordered_partition

end Logic.Tests.ReasoningSelection

namespace Logic.Tests.PermutationFold
open Logic.Reasoning
open Logic.Reasoning.Specification.Propositional
open Logic.Reasoning.Specification.Propositional.PermutationTheory

-- The outer endpoints agree. A wrong stored middle under keep must still fail.
private def broken : Witness FormulaCode :=
  .keep permQ (.trans [permQ] (.keep permP .empty) (.keep permP .empty))

example : broken.source = [permQ, permP] /\ broken.target = [permQ, permP] :=
  And.intro rfl rfl

example : Not (broken.Matches [permQ, permP] [permQ, permP]) := by
  rw [<- Witness.check_iff_matches]
  exact Bool.false_ne_true

-- A composition with a valid left child and an incompatible right child.
example : Not ((Witness.trans [permP] (.keep permP .empty) (.keep permQ .empty)).Matches
    [permP] [permQ]) := by
  rw [<- Witness.check_iff_matches]
  exact Bool.false_ne_true

private def good : Witness FormulaCode :=
  .swap permP permQ (.trans [permQ, permP]
    (.swap permP permQ .empty) (.swap permQ permP .empty))

example : good.Matches [permP, permQ, permP, permQ] [permQ, permP, permP, permQ] :=
  (Witness.check_iff_matches _ _ _).mp rfl

example : Not (good.Matches [permP, permQ, permP] [permQ, permP, permP, permQ]) := by
  rw [<- Witness.check_iff_matches]
  exact Bool.false_ne_true

example : Consumer .free baseClauses (perm nil nil) := empty_example

-- An implication with the element, proof tree and endpoints universally bound.
example : Consumer .free keepClauses keepLaw := keep_law

example : Form.Forces intended () (Env.empty intended) keepLaw :=
  consumer_sound keep_law

example : Consumer .free swapClauses swapLaw := swap_law
example : Consumer .free transClauses transLaw := trans_law
example : Consumer .free keepClauses keepPermLaw := keep_perm_law
example : Consumer .free swapClauses swapPermLaw := swap_perm_law
example : Consumer .free transClauses transPermLaw := trans_perm_law

-- A valid adjacent swap may contain an arbitrary valid suffix. Repeated
-- occurrences survive at both positions after the swap.
private def swapSuffix : Witness FormulaCode :=
  .swap permP permQ (.keep permP (.swap permP permQ .empty))

example : swapSuffix.Matches
    [permP, permQ, permP, permP, permQ]
    [permQ, permP, permP, permQ, permP] :=
  (Witness.check_iff_matches _ _ _).mp rfl

example : equalEntryWitness.Matches [permP, permP] [permP, permP] :=
  (Witness.check_iff_matches _ _ _).mp rfl

example : repeatedWitness.Matches
    [permP, permQ, permP] [permQ, permP, permP] :=
  (Witness.check_iff_matches _ _ _).mp rfl

example : Not (swapSuffix.Matches
    [permP, permQ, permP, permP] [permQ, permP, permP, permQ, permP]) := by
  rw [<- Witness.check_iff_matches]
  exact Bool.false_ne_true

private def singleton : Expr [] ctx :=
  cons (Term.apply (signature := sig) (.inl (.original .formulaOne)) (fun i => nomatch i)) nil

private def emptyTree : Expr [] .witness :=
  Term.apply (signature := sig) (.inl .empty) (fun i => nomatch i)

private def keepOne (w : Expr [] .witness) : Expr [] .witness :=
  keep (Term.apply (signature := sig) (.inl (.original .formulaOne)) (fun i => nomatch i)) w

private def goodTrans : Expr [] .witness :=
  trans singleton (keepOne emptyTree) (keepOne emptyTree)

private def badTrans : Expr [] .witness :=
  trans nil (keepOne emptyTree) (keepOne emptyTree)

private def buriedBad : Expr [] .witness := keepOne badTrans

example : Witness.Matches (Witness.trans [permP]
    (Witness.keep permP .empty) (Witness.keep permP .empty))
    [permP] [permP] :=
  (Witness.check_iff_matches _ _ _).mp rfl

example : Not (Witness.Matches (Witness.trans []
    (Witness.keep permP .empty) (Witness.keep permP .empty))
    [permP] [permP]) := by
  rw [<- Witness.check_iff_matches]
  exact Bool.false_ne_true

-- The malformed stored middle cannot be repaired by choosing equations:
-- this statement quantifies over every displayed equation list and both modes.
example (mode : RMode) (cs : List Clause) :
    Not (Consumer mode cs (valid badTrans singleton singleton)) := by
  intro d
  have checked := consumer_valid d
  exact Bool.false_ne_true checked

-- A bad middle remains bad when buried below a common-head constructor.
example (mode : RMode) (cs : List Clause) :
    Not (Consumer mode cs (valid buriedBad (cons
      (Term.apply (signature := sig) (.inl (.original .formulaOne)) (fun i => nomatch i))
        singleton) (cons
      (Term.apply (signature := sig) (.inl (.original .formulaOne)) (fun i => nomatch i))
        singleton))) := by
  intro d
  have checked := consumer_valid d
  exact Bool.false_ne_true checked

-- No choice of checked permutation equations can erase a resource.
example (cs : List Clause) : Not (Consumer .full cs (perm singleton nil)) := by
  intro d
  have h := (consumer_perm (consumer_cut d)).length_eq
  exact Nat.noConfusion h

-- The target-length failure is independent of the selected equations.
example (mode : RMode) (cs : List Clause) :
    Not (Consumer mode cs (perm nil singleton)) := by
  intro d
  exact Nat.noConfusion (consumer_perm d).length_eq

end Logic.Tests.PermutationFold

namespace Logic.Tests.ConstructorClash

open Logic.Reasoning
open Logic.Reasoning.RecursionExamples
open Logic.Reasoning.RecursionExamples.ConstructorClash

-- Strict termination and a decreasing helper rank are compatible with
-- reusing a constructor. A generated-data model forbids this equation.
example : CheckedDefinition functionId clash := terminates
example : Not clash.DisjointHead := fails_disjoint_head
example : additionDefinition.DisjointHead := addition_disjoint
example {M : KripkeModel ValueSort signature} (w : M.frame.World) :
    clash.EquationRealization M -> False := no_realization w

end Logic.Tests.ConstructorClash

namespace Logic.Tests.JointPermutation

open Logic.Reasoning
open Logic.Reasoning.Specification.Propositional
open Logic.Reasoning.Specification.Propositional.PermutationTheory

-- Four pass definitions and four branch projections form the finite family.
example : permutationFamily.size = 8 := rfl

-- The ordinary consumers are closed in the joint judgment. Their displayed
-- equation assumptions have been discharged, not erased.
theorem keep_closed : JointDerives permutationFamily .free [] keepPermLaw :=
  jointKeepPerm

theorem swap_closed : JointDerives permutationFamily .free [] swapPermLaw :=
  jointSwapPerm

theorem trans_closed : JointDerives permutationFamily .free [] transPermLaw :=
  jointTransPerm

-- Joint induction over the four witness constructors derives symmetry, and
-- the universal permutation law is closed in the joint judgment.
theorem symmetric_closed :
    JointDerives permutationFamily .free [] symmetricPermLaw :=
  jointSymmetricPerm

example (xs ys : Expr [] ctx) :
    JointDerives permutationFamily .free []
      (.imp (perm xs ys) (perm ys xs)) :=
  jointSymmetric xs ys

example {V : List Kind} {H : List (Form sig V)}
    {xs ys : Expr V ctx}
    (proof : JointDerives permutationFamily .free H (perm xs ys)) :
    JointDerives permutationFamily .free H (perm ys xs) :=
  jointSymmetricFree proof

-- The common-head law is available at an arbitrary scope. The generated
-- induction below uses this law, whose proof cites all four pass equations.
example {V : List Kind} {H : List (Form sig V)}
    (a : Expr V item) (xs ys : Expr V ctx)
    (proof : JointDerives permutationFamily .free H (perm xs ys)) :
    JointDerives permutationFamily .free H (perm (cons a xs) (cons a ys)) :=
  jointKeepApply a xs ys proof

theorem context_reflexive_closed :
    JointDerives permutationFamily .free []
      (.all (Kind.data DataSort.context)
        (perm (.var (.head (V := []) (Kind.data DataSort.context)))
          (.var (.head (V := []) (Kind.data DataSort.context))))) :=
  jointContextReflexive

theorem nil_reflexive_closed :
    JointDerives permutationFamily .free [] (perm (V := []) nil nil) :=
  jointReflexive nil

-- A projection equation is checked for each branch component, and equality
-- of branch trees recovers each stored field inside R.
example (mode : RMode) {H : List (Form sig [])}
    (left right : Expr [] ctx) (actual expected : Expr [] .joins) :
    JointDerives permutationFamily mode H
      (.eq (projectionCall .left (branch left right actual expected)) left) :=
  projection_branch_equation (mode := mode) (H := H)
    .left left right actual expected

example (mode : RMode) {H : List (Form sig [])}
    (left right left' right' : Expr [] ctx)
    (actual expected actual' expected' : Expr [] .joins)
    (same : JointDerives permutationFamily mode H
      (.eq (branch left right actual expected)
        (branch left' right' actual' expected'))) :
    JointDerives permutationFamily mode H (.eq left left') :=
  branch_left_eq same

-- Transitive validity recovers both child certificates at its stored middle.
example (mode : RMode) {H : List (Form sig [])}
    (middle xs ys : Expr [] ctx) (left right : Expr [] .witness)
    (proof : JointDerives permutationFamily mode H
      (valid (trans middle left right) xs ys)) :
    JointDerives permutationFamily mode H
      (.conj (valid left xs middle) (valid right middle ys)) :=
  trans_valid_decompose proof

-- Explicit composition in full mode is eliminated without changing its
-- displayed joint sequent.
theorem keep_cut_eliminated : JointDerives permutationFamily .free [] keepPermLaw :=
  JointDerives.eliminateCuts
    (JointDerives.comp FullOnly.full
      (JointDerives.embedFree jointKeepPerm) (.hyp (.head _)))

-- Distinct slots in the finite family cannot denote the same function.
example : Not ((permutationFamily.definition
      (Fin.mk 0 (by decide) : permutationFamily.Index)).function =
    (permutationFamily.definition
      (Fin.mk 1 (by decide) : permutationFamily.Index)).function) := by
  intro equal
  have sameIndex : (Fin.mk 0 (by decide) : permutationFamily.Index) =
      (Fin.mk 1 (by decide) : permutationFamily.Index) :=
    permutationFamily.distinct equal
  exact Fin.zero_ne_one sameIndex

-- Any false joint proof would contradict the explicit shared realization.
example (mode : RMode)
    (proof : JointDerives permutationFamily mode
      ([] : List (Form sig [])) (.false (V := []))) : False :=
  JointDerives.consistent (family := permutationFamily)
    treeModel permutationJoint () proof

end Logic.Tests.JointPermutation

namespace Logic.Tests.ContextJoint

open Logic.Reasoning
open Logic.Reasoning.Specification.Propositional
open Logic.Reasoning.Specification.Propositional.PermutationTheory

private def singleton : Expr [] ctx :=
  cons
    (Term.apply (signature := sig) (.inl (.original .formulaOne))
      (fun index => nomatch index)) nil

example : contextFamily.size = 10 := rfl

example : contextJoint.data = treeData := rfl

example (V : List Kind) (H : List (Form sig V)) (xs : Expr V ctx) :
    JointDerives contextFamily .free H
      (.eq (appendExpr (nil (V := V)) xs) xs) :=
  jointAppendNilAt (mode := .free) (H := H) (V := V) xs

example (V : List Kind) (H : List (Form sig V))
    (a : Expr V item) (xs suffix : Expr V ctx) :
    JointDerives contextFamily .free H
      (.eq (appendExpr (cons a xs) suffix)
        (cons a (appendExpr xs suffix))) :=
  jointAppendConsAt (mode := .free) (H := H) (V := V) a xs suffix

example (V : List Kind) (H : List (Form sig V)) (xs : Expr V ctx) :
    JointDerives contextFamily .free H
      (.eq (appendExpr xs (nil (V := V))) xs) :=
  appendRightNilAt (H := H) xs

example (V : List Kind) (H : List (Form sig V)) (xs : Expr V ctx) :
    JointDerives contextFamily .free H (perm xs xs) :=
  contextReflexiveAt (H := H) xs

example (V : List Kind) (H : List (Form sig V))
    (a : Expr V item) (xs ys : Expr V ctx)
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H (perm (cons a xs) (cons a ys)) :=
  contextKeepApply (H := H) a xs ys proof

example (V : List Kind) (H : List (Form sig V))
    (xs ys : Expr V ctx)
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H (perm ys xs) :=
  contextSymmetricApply (H := H) proof

example (V : List Kind) (xs q : Expr V ctx) :
    JointDerives contextFamily .free []
      (perm (appendExpr xs q) (appendExpr q xs)) :=
  rotate xs q

example (V : List Kind) (H : List (Form sig V))
    (p xs ys : Expr V ctx)
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H
      (perm (appendExpr p xs) (appendExpr p ys)) :=
  commonPrefixAt (H := H) p xs ys proof

example (V : List Kind) (H : List (Form sig V))
    (xs ys suffix : Expr V ctx)
    (proof : JointDerives contextFamily .free H (perm xs ys)) :
    JointDerives contextFamily .free H
      (perm (appendExpr xs suffix) (appendExpr ys suffix)) :=
  commonSuffixAt (H := H) xs ys suffix proof

-- Repeated entries are preserved by append and common-suffix transport.
example (H : List (Form sig [])) :
    JointDerives contextFamily .free H
      (perm (appendExpr singleton singleton)
        (appendExpr singleton singleton)) :=
  contextReflexiveAt (H := H) (appendExpr singleton singleton)

-- Explicit cuts over the shared context theory eliminate without changing
-- the displayed sequent.
example (V : List Kind) (H : List (Form sig V)) (xs : Expr V ctx) :
    JointDerives contextFamily .free H (perm xs xs) :=
  JointDerives.eliminateCuts
    (JointDerives.comp FullOnly.full
      (JointDerives.embedFree (contextReflexiveAt (H := H) xs))
      (.hyp (.head _)))

-- The context family has one common realization, so false has no joint
-- derivation in either proof mode.
example (mode : RMode)
    (proof : JointDerives contextFamily mode
      ([] : List (Form sig [])) (.false (V := []))) : False :=
  JointDerives.consistent (family := contextFamily)
    treeModel contextJoint () proof

-- Append does not identify a nonempty context with the empty context.
example : Not (JointDerives contextFamily .free []
    (.eq (nil (V := [])) singleton)) := by
  intro proof
  have forced := JointDerives.soundness (family := contextFamily)
    proof treeModel contextJoint () (Env.empty treeModel) (by
      intro formula member
      cases member)
  change Term.eval (Env.empty treeModel)
      (nil (V := [])) = Term.eval (Env.empty treeModel) singleton at forced
  simp only [singleton, nil, Term.eval, treeModel] at forced
  cases forced

end Logic.Tests.ContextJoint

namespace Logic.Tests.EvidenceJoint

open Logic.Reasoning
open Logic.Reasoning.Specification.Propositional
open Logic.Reasoning.Specification.Propositional.PermutationTheory

private def atomP : Expr [] item :=
  Term.apply (signature := sig) (.inl (.original .formulaOne))
    (fun index => nomatch index)

private def atomQ : Expr [] item :=
  Term.apply (signature := sig) (.inl (.original .formulaTop))
    (fun index => nomatch index)

private def atomR : Expr [] item :=
  Term.apply (signature := sig) (.inl (.original .formulaZero))
    (fun index => nomatch index)

private def contextQR : Expr [] ctx := cons atomQ (cons atomR nil)

private def contextPR : Expr [] ctx := cons atomP (cons atomR nil)

private def contextQ : Expr [] ctx := cons atomQ nil

private def contextPQR : Expr [] ctx :=
  cons atomP (cons atomQ (cons atomR nil))

private def sourcePRQ : Expr [] ctx := appendExpr contextPR contextQ

example : evidenceFamily.size = 16 := rfl

-- Head, middle and tail selections preserve the entire residual context.
example : JointDerives evidenceFamily .free []
    (select atomP contextPQR contextQR) :=
  selectHere atomP contextQR

example : JointDerives evidenceFamily .free []
    (select atomQ contextPQR contextPR) :=
  selectThere atomQ atomP contextQR (cons atomR nil)
    (selectHere atomQ (cons atomR nil))

example : JointDerives evidenceFamily .free []
    (select atomR contextPQR (cons atomP (cons atomQ nil))) :=
  selectThere atomR atomP contextQR (cons atomQ nil)
    (selectThere atomR atomQ (cons atomR nil) nil
      (selectHere atomR nil))

-- Repeated entries yield distinct displayed occurrences and residuals.
private def repeatedContext : Expr [] ctx := cons atomP (cons atomP nil)

example : JointDerives evidenceFamily .free []
    (select atomP repeatedContext (cons atomP nil)) /\
      JointDerives evidenceFamily .free []
        (select atomP repeatedContext (cons atomP nil)) :=
  And.intro (selectHere atomP (cons atomP nil))
    (selectThere atomP atomP (cons atomP nil) nil
      (selectHere atomP nil))

example {V : List Kind} {H : List (Form sig V)}
    (selected : Expr V item) (source target residual : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H (perm source target))
    (selection : JointDerives evidenceFamily .free H
      (select selected target residual)) :
    JointDerives evidenceFamily .free H
      (pullbackAt selected source residual) :=
  pullbackPermFree selected source target residual permutation selection

example {V : List Kind} {H : List (Form sig V)}
    (selected : Expr V item) (left right residual : Expr V ctx)
    (selection : JointDerives evidenceFamily .free H
      (select selected (appendExpr left right) residual)) :
    JointDerives evidenceFamily .free H
      (selectAppend selected left right residual) :=
  selectAppendFree selected left right residual selection

example {V : List Kind} {H : List (Form sig V)}
    (selected : Expr V item) (source target : Expr V ctx)
    (permutation : JointDerives evidenceFamily .free H (perm source target))
    (membership : JointDerives evidenceFamily .free H
      (member selected source)) :
    JointDerives evidenceFamily .free H (member selected target) := by
  exact memberPermForward selected source target permutation membership

example : JointDerives evidenceFamily .free []
    (splitPart sourcePRQ contextPR contextQ) :=
  permSplitPartFree sourcePRQ contextPR contextQ
    (liftContextJoint (contextReflexiveAt (H := []) sourcePRQ))

private def repeatedSource : Expr [] ctx :=
  appendExpr (cons atomP (cons atomP nil)) (cons atomP nil)

example : JointDerives evidenceFamily .free []
    (splitPart repeatedSource (cons atomP (cons atomP nil))
      (cons atomP nil)) :=
  permSplitPartFree repeatedSource _ _
    (liftContextJoint (contextReflexiveAt (H := []) repeatedSource))

private def emptySource : Expr [] ctx := appendExpr nil nil

example : JointDerives evidenceFamily .free []
    (splitPart emptySource nil nil) :=
  permSplitPartFree emptySource nil nil
    (liftContextJoint (contextReflexiveAt (H := []) emptySource))

-- Malformed selections, mismatched residuals and unordered splits are rejected
-- by the concrete witness checker.
example : Not (Select (1 : Nat) [2] []) := by
  intro selection
  cases selection

example : Not (Part [1] [1] [1]) := by
  intro partition
  cases partition with
  | left _ rest => cases rest
  | right _ rest => cases rest

-- This uses all sixteen equations in one interpretation. In particular
-- the same atom may occur in both branches with the right multiplicity.
example : Form.Forces treeModel () (Env.empty treeModel)
    (splitPart repeatedSource (cons atomP (cons atomP nil)) (cons atomP nil)) :=
  evidenceSoundness (permSplitPartFree repeatedSource _ _
    (liftContextJoint (contextReflexiveAt (H := []) repeatedSource)))
    _ (by intro _ h; cases h)

example (mode : RMode) :
    Not (JointDerives evidenceFamily mode ([] : List (Form sig [])) .false) :=
  evidenceConsistency mode

end Logic.Tests.EvidenceJoint

namespace Logic.Reasoning.Specification.Propositional.ProofCheck.Regression

example : proofCheckerFamily.size = 28 := rfl

def p0 : Expr [] .formula := formulaAtom labelZero
def sing : Expr [] .context := cons p0 nil
def tree : Expr [] .proof := proofIdentity modeFree sing p0
def forced (f : Form signature []) := Form.Forces checkerModel () (Env.empty checkerModel) f

theorem trueEq {V : List SortCode} (env : Env checkerModel V) {t : Tree .verdict} (h : verdictValue t = true) :
    t = Term.eval env verdictTrue := by
  cases t with
  | node c f =>
    cases c with | mk c h' =>
    cases c <;> cases h'
    case verdictFalse.refl => exact False.elim (Bool.false_ne_true h)
    case verdictTrue.refl =>
      apply congrArg (Data.Tree.node (grammar := description.grammar)
        ({ val := .verdictTrue, property := rfl } : description.ConstructorAt .verdict))
      funext i
      exact Fin.elim0 i

theorem zeroUnique (x y : Tree .label) (a : labelValue x = 0) (b : labelValue y = 0) :
    x = y := by
  cases x with | node c f =>
  cases c with | mk c h =>
  cases y with | node d g =>
  cases d with | mk d h' =>
  cases c <;> cases h <;> cases d <;> cases h'
  all_goals
    first
    | exact False.elim (Nat.noConfusion a)
    | exact False.elim (Nat.noConfusion b)
    | (congr 1; funext i; exact Fin.elim0 i)

theorem oneUnique (x y : Tree .label) (a : labelValue x = 1) (b : labelValue y = 1) :
    x = y := by
  cases x with | node c f =>
  cases c with | mk c h =>
  cases y with | node d g =>
  cases d with | mk d h' =>
  cases c <;> cases h <;> cases d <;> cases h'
  all_goals
    first
    | exact False.elim (Nat.noConfusion a)
    | exact False.elim (Nat.noConfusion b)
    | (congr 1; apply funext; apply at1; apply zeroUnique _ _ (Nat.succ.inj a) (Nat.succ.inj b))

theorem correctBound : forced (bound modeFree (labelSucc labelZero) sing p0) := by
  refine Exists.intro (Term.eval (Env.empty checkerModel) tree) ?_
  refine And.intro ?_ ?_
  case refine_1 =>
    erw [valid, Form.Forces.eq_4]
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    all_goals erw [Form.Forces.eq_2]
    case refine_1 => apply trueEq; rfl
    all_goals rw [Term.eval_extend_rename_weaken]; rfl
  refine Exists.intro (Term.eval (Env.empty checkerModel) labelZero) ?_
  erw [Form.Forces.eq_2]
  apply oneUnique <;> rfl

theorem good : forced (valid modeFree sing p0 tree) :=
  by
    refine And.intro ?_ (And.intro rfl (And.intro rfl rfl))
    erw [Form.Forces.eq_2]
    apply trueEq
    rfl

theorem badContext : Not (forced (valid modeFree nil p0 tree)) := by
  intro h
  have e : Term.eval (Env.empty checkerModel) sing = Term.eval (Env.empty checkerModel) nil :=
    h.2.2.1
  cases e

theorem badMode : Not (forced (valid modeFull sing p0 tree)) := by
  intro h
  have e : Term.eval (Env.empty checkerModel) modeFree = Term.eval (Env.empty checkerModel) modeFull :=
    h.2.1
  cases e

theorem badFormula : Not (forced (valid modeFree sing formulaOne tree)) := by
  intro h
  have e : Term.eval (Env.empty checkerModel) p0 = Term.eval (Env.empty checkerModel) formulaOne :=
    h.2.2.2
  cases e

theorem noWrongContext {m : RMode} (h : JointDerives proofCheckerFamily m []
    (valid modeFree nil p0 tree)) : False :=
  badContext (checkerJointSoundness h () (Env.empty checkerModel) (by intro a k; cases k))

-- The parent and both child claims match. Only the left proof is invalid.
def pairTree (left : Expr [] .proof) :=
  proofTensorRight modeFree (cons p0 sing) (formulaTensor p0 p0) left tree

example : proofCheckValue (.tensorRight .free [.one, .one] (.tensor .one .one)
    (.identity .free [.one] .one) (.identity .free [.one] .one)) = true := rfl

example (m c f left right) (h : proofCheckValue right = false) :
    proofCheckValue (.tensorRight m c f left right) = false := by
  simp [proofCheckValue, h]

example : Not (forced (valid modeFree (cons p0 sing) (formulaTensor p0 p0)
    (pairTree (proofMalformed modeFree sing p0)))) := by
  intro h
  have e := congrArg verdictValue (show Term.eval (Env.empty checkerModel)
      (proofCheckCall (pairTree (proofMalformed modeFree sing p0))) =
      Term.eval (Env.empty checkerModel) verdictTrue from h.1)
  exact Bool.false_ne_true e

-- Object proofs at open terms, in either mode.
example {V : List SortCode} (m : Expr V .mode) (a : Expr V .formula) (k : RMode) :
    JointDerives proofCheckerFamily k [] (bound m (labelSucc labelZero) (cons a nil) a) :=
  identityBound m a

example : JointDerives proofCheckerFamily .free []
    (bound modeFree (labelSucc (labelMaxCall (labelSucc labelZero) (labelSucc labelZero)))
      (contextAppendCall sing sing) (formulaTensor p0 p0)) :=
  tensorBound (identityValid _ _) (identityValid _ _)
    (proofHeightIdentity_equation _ _ _) (proofHeightIdentity_equation _ _ _)

example (k : RMode) :
    Not (JointDerives proofCheckerFamily k []
      (valid modeFree (cons p0 sing) (formulaTensor p0 p0)
        (pairTree (proofMalformed modeFree sing p0)))) := by
  intro h
  exact checkerJointConsistency (malformedClash (tensorChildren h.conjElimLeft).conjElimLeft)

example (k : RMode) :
    Not (JointDerives proofCheckerFamily k []
      (.eq (proofCheckCall (proofTensorRight modeFree sing p0 tree
        (proofMalformed modeFree sing p0))) verdictTrue)) := by
  intro h
  exact checkerJointConsistency (malformedClash (tensorChildren h).conjElimRight)

end Logic.Reasoning.Specification.Propositional.ProofCheck.Regression

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory.LiftPredicate

-- The context slot occurs below a binder of the very same sort.
private def nestedTest : Predicate :=
  .ex ctx (.eq (.var (.head ctx)) (.var (.tail ctx (.head ctx))))

example : Proves [] (.imp (orderedLaw nestedTest) (liftedLaw nestedTest)) :=
  liftOrderedLaw nestedTest

example {V : List Kind} (g : Expr V ctx) :
    instanceOf nestedTest g =
      .ex ctx (.eq (.var (.head ctx)) (Term.rename (Ren.weaken ctx) g)) := rfl

end Logic.Reasoning.Specification.Propositional.PermutationTheory.LiftPredicate

namespace Logic.Reasoning.BinderTrial

-- The inner variable is bound by a lambda. The outer one is supplied
-- by the operation's caller. Their identical types cannot justify a swap.
private def capture : Tm [.name] (.arr .name .name) :=
  .lam (.var (.tail Ty.name (.head Ty.name)))

example (n : Nat) : (Operation.interpret capture).call (.atom n) =
    .lam (.atom n) := rfl

example (n : Nat) : Conv (.app (.lam capture) (.atom n)) (.lam (.atom n)) :=
  Operation.beta (Operation.interpret capture) _

example : (Action.close (V := []) 5).act
    ((Action.plug (.atom 5)).act capture) = capture :=
  Action.close_open capture (by intro h; cases h)

-- A name in the support can collapse a free occurrence and a binder.
example : (Action.plug (V := []) (.atom 0)).act (.var (.head Ty.name)) =
    (Action.plug (.atom 0)).act (.atom 0) := rfl

example : Not (Conv (Tm.var (V := [.name]) (.head Ty.name)) (.atom 0)) := by
  intro h
  let empty : Values [] := fun _ i => nomatch i
  have bad : 1 = 0 := h.eval (Values.push (a := .name) empty (1 : Nat))
  cases bad

-- The older variable's image mentions 3. A later name must avoid it.
example : Assignment.Commutes (Action.plug (V := []) (.atom 3)).vars 4 := by
  apply (Assignment.commutes_iff _ _).mpr
  change Not (List.Mem 4 [3])
  intro h
  cases h with
  | tail _ impossible => cases impossible

example : Not (Assignment.Commutes (Action.plug (V := []) (.atom 3)).vars 3) :=
  Assignment.captures _

-- The input can itself be a function that returns an SL code.
example {V : List Ty} (f : Tm V (.arr (.arr .obj .code) .code)) :
    (Operation.interpret f).quote = f := Operation.quote_interpret _

example (V : List Ty) :
    Probe.holds (Probe.model (sample (V := V) (a := .name))) () :=
  Probe.syntaxModel _ _

example : Not (Probe.holds (Probe.model Probe.observe) ()) := Probe.supportedModel
example : Not (Derives Probe.signature .full [] Probe.law) := Probe.underivable _
example : Not (Generic (fun x => Generic (fun y => x = y))) := noDiagonalSplit
example : forall y, Generic (fun x => Not (y = x)) := distinct
example : Not (Generic (fun x => forall y, Not (y = x))) := noUniversalExchange

open FixedPoints in
example (F : KripkeFrame) (w : F.World) :
    (loop F).greatest.holds w () /\ Not ((loop F).least.holds w ()) :=
  loop_separates (F := F) w

end Logic.Reasoning.BinderTrial

namespace Logic.Reasoning.ListRecursionExamples.TraceInvariant

-- A formula with a nested quantifier can be supplied as the invariant.
private def input : Predicate :=
  .eq (.var (.head ValueSort.list)) (.var (.head ValueSort.list))

private def property : Predicate :=
  .ex .list (.eq (.var (.head ValueSort.list))
    (.var (.tail ValueSort.list (.head ValueSort.list))))

example : Proves [] (law input property) := invariant input property
example : Form.Forces model () (fun s i => False.elim (Var.empty s i)) (law input property) :=
  validInModel input property

end Logic.Reasoning.ListRecursionExamples.TraceInvariant

namespace Logic.Reasoning.Higher.Regression

open BinderTrial Examples

-- Instantiate an actual quantified function at a lambda term.
private def every : Formula [] := .all fn (.eq f f)
private def universal : Tree [] := .allI fn (.eq f f) (.same fn f)
private def identity : Tm [] fn := .lam x

example : Tree.check .free [] (.eq identity identity)
    (.allE fn (.eq f f) identity universal) = true := by decide

example : Tree.check .free [] (.ex fn (.eq f f))
    (.exI fn (.eq f f) identity (.same fn identity)) = true := by decide

example : Tree.check .free [] (.eq (.atom 0) (.atom 1))
    (.allE fn (.eq f f) identity universal) = false := by decide

example : Tree.check .full [] every (.cut every every universal (.hyp every)) = true := by decide
example : Tree.check .free [] every (.cut every every universal (.hyp every)) = false := by decide
example : Tree.check .free [] every (.hyp every) = false := by decide

example : Derives .free [] every :=
  (Tree.sound (mode := .full) (H := []) (goal := every)
    (.cut every every universal (.hyp every)) (by decide)).eliminateCuts

example : Derives .free [] genericFresh := Tree.sound genericTree genericAccepted
example : Not (Derives .full (V := []) [] (.nabla (.all .name
    (.fresh (.var (.tail Ty.name (.head Ty.name))) (.var (.head Ty.name)))))) :=
  noExchange _

-- No space for an escaping generic name in the conclusion.
example : Derives .free (V := []) [] (Formula.eq (.atom 1) (.atom 1)) :=
  .genericE [] (.eq x x) _ (.genericI [] _ (.same _ x)) (.same _ (.atom 1))

example : Tree.check .free (V := []) [] (.fresh (.atom 0) (.atom 0))
    (.distinct 0 0) = false := by decide

-- Mutual fold, simultaneous induction and the different greatest solution.
example : Derives .free (V := []) [] (.fix .least Examples.block p (.atom 0)) := starts
example : Derives .free (V := []) [] (.fix .least Examples.block q identity) := returns
example : Not (Derives .full (V := []) [] (.fix .least Examples.block p (.atom 1))) := noOne
example : Derives .free (V := []) [] (.fix .greatest Examples.block p (.atom 1)) := permitsOne
example : Derives .free [] (.all fn (.fix .greatest Examples.block q f)) := everyFunction

-- A one-member inductive declaration with no base case has no members.
private def loop : Block [.name] := .cons (.call (.head Ty.name) x) .nil
private def emptyInvariant : Invariants [.name] := .cons .bot .nil

example : Not (Derives .free (V := []) [] (.fix .least loop (.head Ty.name) (.atom 0))) := by
  intro h
  apply Derives.consistent .free
  apply Derives.inductAt loop emptyInvariant (.head Ty.name) (.atom 0) _ h
  rw [closed_id]
  exact .pair _ _ (.allI _ _ (.introImp _ _ (.hyp _ (.head _))))
    (.introImp _ _ (.hyp _ (.head _)))

open Wire Wire.Raw in
example : getTerm [] .name (num 0) = none := by decide

open Wire Wire.Raw in
example : getBody [.name] [.name] (pair (num 0)
    (pair (ty Ty.name) (pair (num 1) (num 0)))) = none := by decide

open Wire Wire.Raw in
example : getInvariants slots (invariants (S := [.name]) (.cons (.eq x x) .nil)) =
    none := by decide

example (claim : Wire.Claim) : (exists evidence,
    Wire.checkTokens (Wire.emit claim.encode []) evidence = true) <-> claim.provable :=
  Wire.checkTokens_iff claim

open Logic.Reasoning.Higher.Nominal in
example : Forces (marked 0) () (Subst.push (.atom 0) Subst.empty) probe /\
    Not (Forces (marked 0) () Subst.empty (.nabla probe)) := modelSupportNeeded

-- The first equation mentions 0, even when reasoning about the second
-- component. The other branch mentions 1. The model singles out 2.
open Logic.Reasoning.Higher.Nominal in
example :
    let left : Formula [.name] := .fix .least Examples.block q constant
    let right : Formula [.name] := .fresh x (.atom 1)
    let L := [left, right]
    (forall a, List.Mem a L -> Forces (marked 2) () Subst.empty (.nabla a)) <->
      (forall a, List.Mem a L -> Forces (marked 2) ()
        (Subst.push (.atom 3) Subst.empty) a) := by
  intro left right L
  apply sharedFresh (markedSupported 2)
  change Not (List.Mem 3 [2, 0, 0, 1])
  intro h
  repeat first | cases h | contradiction

end Logic.Reasoning.Higher.Regression

namespace Logic.Reasoning.Specification.Propositional.Internal.Regression

open BinderTrial Higher.Horn Higher.Horn.Algebra
open Logic.Certificate.CutElimination
open Logic.Formula

-- Every root tag has a concrete accepted instance.
private def Accepts (j : Nat) :=
  exists m g a t n : Bits, Holds (valid m g a (node j m g a t) n)

private theorem accepted {j : Nat} {m g a t n : Bits}
    (p : Holds (valid m g a (node j m g a t) n)) : Accepts j :=
  Exists.intro m (Exists.intro g (Exists.intro a (Exists.intro t (Exists.intro n p))))

private theorem unitRight :
    Holds (valid tip tip unitF (node 2 tip tip unitF tip) (num 1)) :=
  rules.oneR _ rules.freeMode

private theorem ident :
    Holds (valid tip (pair unitF tip) unitF (node 0 tip (pair unitF tip) unitF tip) (num 1)) :=
  rules.id _ _ rules.freeMode rules.fOne

private theorem two :
    Holds (valid tip (pair unitF (pair unitF tip)) anyF
      (node 14 tip (pair unitF (pair unitF tip)) anyF tip) (num 1)) :=
  rules.topR _ _ rules.freeMode (contextIntro [.one, .one])

private theorem boxes :
    Holds (valid tip (pair (box unitF) (pair (box unitF) tip)) anyF
      (node 14 tip (pair (box unitF) (pair (box unitF) tip)) anyF tip) (num 1)) :=
  rules.topR _ _ rules.freeMode (contextIntro [.bang .one, .bang .one])

example : Accepts 0 :=
  accepted (rules.id _ _ rules.freeMode rules.fOne)

example : Accepts 1 :=
  accepted (rules.exchange _ _ _ _ _ _ _ unitRight rules.emptyPerm)

example : Accepts 2 :=
  accepted (rules.oneR _ rules.freeMode)

example : Accepts 3 :=
  accepted (rules.oneL _ _ _ _ _ unitRight)

example : Accepts 4 :=
  accepted (rules.tensorR _ _ _ _ _ _ _ _ _ _ _ unitRight unitRight (rules.appNil _ rules.nilCtx) (maxIntro 1 1))

example : Accepts 5 :=
  accepted (rules.tensorL _ _ _ _ _ _ _ two)

example : Accepts 6 :=
  accepted (rules.lolliR _ _ _ _ _ _ ident)

example : Accepts 7 :=
  accepted (rules.lolliL _ _ _ _ _ _ _ _ _ _ _ _ unitRight ident (rules.appNil _ rules.nilCtx) (maxIntro 1 1))

example : Accepts 8 :=
  accepted (rules.withR _ _ _ _ _ _ _ _ _ ident ident (maxIntro 1 1))

example : Accepts 9 :=
  accepted (rules.withL1 _ _ _ _ _ _ _ ident rules.fOne)

example : Accepts 10 :=
  accepted (rules.withL2 _ _ _ _ _ _ _ ident rules.fOne)

example : Accepts 11 :=
  accepted (rules.plusR1 _ _ _ _ _ _ ident rules.fOne)

example : Accepts 12 :=
  accepted (rules.plusR2 _ _ _ _ _ _ ident rules.fOne)

example : Accepts 13 :=
  accepted (rules.plusL _ _ _ _ _ _ _ _ _ _ ident ident (maxIntro 1 1))

example : Accepts 14 :=
  accepted (rules.topR _ _ rules.freeMode rules.nilCtx)

example : Accepts 15 :=
  accepted (rules.zeroL _ _ _ rules.freeMode rules.nilCtx rules.fOne)

example : Accepts 16 :=
  accepted (rules.promote _ _ _ _ _ unitRight rules.reuseNil)

example : Accepts 17 :=
  accepted (rules.derelict _ _ _ _ _ _ ident)

example : Accepts 18 :=
  accepted (rules.weaken _ _ _ _ _ _ unitRight rules.fOne)

example : Accepts 19 :=
  accepted (rules.contract _ _ _ _ _ _ boxes)

example : Accepts 20 :=
  accepted (rules.cut _ _ _ _ _ _ _ _ _ _ (rules.oneR _ rules.fullMode) (rules.id _ _ rules.fullMode rules.fOne)
    (rules.appNil _ rules.nilCtx) (maxIntro 1 1))

-- Changing the conclusion stamp fails at every tag, including exchange.
example (j : Nat) (m a t n : Bits) :
    Not (Holds (valid m tip a (node j m (pair a tip) a t) n)) := by
  apply rejectStamp
  intro h; cases h.2.1

-- The free and full tags differ only in mode. The free *sequent*
-- still has a different derivation by oneR.
private def cutOne (m : Bits) :=
  node 20 m tip unitF (pair (node 2 m tip unitF tip) (node 0 m (pair unitF tip) unitF tip))

example : Holds (valid (next tip) tip unitF (cutOne (next tip)) (num 2)) :=
  rules.cut _ _ _ _ _ _ _ _ _ _ (rules.oneR _ rules.fullMode)
    (rules.id _ _ rules.fullMode rules.fOne) (rules.appNil _ rules.nilCtx) (maxIntro 1 1)

example : Not (Holds (valid tip tip unitF (cutOne tip) (num 2))) := noFreeCut _ _ _ _ _

-- Wrong additive sharing. The second premise has a singleton context.
example : Not (Holds (valid tip tip (amp unitF unitF)
    (node 8 tip tip (amp unitF unitF) (pair (node 2 tip tip unitF tip)
      (node 0 tip (pair unitF tip) unitF tip))) (num 2))) := by
  intro h
  cases local_iff.mp h with
  | withR _ _ _ _ _ _ _ _ _ _ right _ =>
    exact rejectStamp (by intro e; cases e.2.1) right

example : Holds (reuse (context [bangP, bangP])) := reuseIntro rfl
example : Not (Holds (reuse (context [atomP, atomP]))) := by
  rw [reuse_iff, <- checkReusable_eq_true_iff]; decide
example : Not (Holds (reuse (context [atomPP]))) := by
  rw [reuse_iff, <- checkReusable_eq_true_iff]; decide
example : Not (Holds (reuse (context [bangTensored]))) := by
  rw [reuse_iff, <- checkReusable_eq_true_iff]; decide
example : Not (Holds (reuse (context [oneConjP]))) := by
  rw [reuse_iff, <- checkReusable_eq_true_iff]; decide

example : Not (exists w, Holds (perm (context [atomP,atomP]) (context [atomP]) w)) := by
  rw [perm_iff]; intro h; cases h.length_eq

example : Higher.Derives .free [] mergeClaim := mergeProof
example : Higher.Derives .free [] sharedTensorClaim := sharedTensor
example : Higher.Derives .free [] looseTensorClaim := looseTensor

private def Q (n : Nat) (g d : Logic.Context) (a : Logic.Formula) :=
  Holds (withinR (qM .free) (num n) (qG g) (qG d) (qF a))

example : Q 1 [atom 0] [] (atom 0) := withinR_iff.mpr (Exists.intro .id (Nat.le_refl _))
example : Not (Q 0 [atom 0] [] (atom 0)) := by
  intro p
  cases withinR_iff.mp p; rename_i t ht
  exact Nat.not_le_of_gt t.heightPositive ht

example : Q 2 [!(atom 1), atom 0] [] (atom 0) /\ Not (Q 2 [atom 0, !(atom 1)] [] (atom 0)) :=
  And.intro (withinR_iff.mpr (exchangeCost 0 (atom 1)).1)
    (fun h => (exchangeCost 0 (atom 1)).2 (withinR_iff.mp h))

example : Not (Replayable (ask program (withinR (qM .free) (num 2)
    (qG [atom 0, !(atom 1)]) (qG []) (qF (atom 0))))) :=
  fun h => (exchangeCost 0 (atom 1)).2 (replayWithin.mp h)

example : Not (Holds (derivableR (qM .full) (qG [atom 0]) (qG [])
    (qF (atom 0 ** atom 0)))) := fun p => Logic.noDuplication 0 (derivableR_iff.mp p)

example : Not (Holds (derivableR (qM .full) (qG [atom 0]) (qG []) (qF one))) :=
  fun p => Logic.noDiscard 0 (derivableR_iff.mp p)

example : Not (Shared [one & atom 0]) := by
  rw [shared_iff]
  intro p
  cases p List.mem_cons_self; rename_i b h; cases h

-- Instantiate the R derivation, then use correspondence only at the boundary.
private theorem testShare {i j : Nat} {g l r d : Logic.Context} {a b : Logic.Formula}
    (p : Within .free i (l ++ d) a) (q : Within .free j (r ++ d) b)
    (s : g.Perm (l ++ r)) (u : Logic.Reusable d) :
    Within .free (max i j + 2 * d.length + 2) (g ++ d) (a ** b) := by
  apply output_iff.mp
  exact combine (m := encode (qM .free)) (i := encode (num i)) (j := encode (num j))
    (g := encode (quoteG g)) (l := encode (quoteG l)) (r := encode (quoteG r))
    (a := encode (qF a)) (b := encode (qF b)) (d := encode (quoteG d))
    (shared_iff.mpr u) (split_iff.mpr s) (input_iff.mpr p) (input_iff.mpr q)

example : Within .free 7 [atom 0, !(atom 1)] (atom 0 ** atom 1) := by
  apply testShare (i := 3) (j := 2) (g := [atom 0]) (l := [atom 0]) (r := []) (d := [!(atom 1)])
  next => exact Exists.intro (.exchange (.swap _ _ []) (.weaken .id)) (Nat.le_refl _)
  next => exact Exists.intro (.derelict .id) (Nat.le_refl _)
  next => exact .refl _
  intro _ h; cases h with
  | head => exact Exists.intro _ rfl
  | tail _ t => cases t

example : Within .free 3 [atom 0, atom 0] (atom 0 ** atom 0) :=
  testShare (i := 1) (j := 1) (g := [atom 0, atom 0]) (l := [atom 0]) (r := [atom 0]) (d := [])
    (Exists.intro .id (Nat.le_refl _)) (Exists.intro .id (Nat.le_refl _))
    (.refl _) (by intro _ h; cases h)

example : Within .free 6 [!(atom 0)] (atom 0 ** atom 0) := by
  apply testShare (i := 2) (j := 2) (g := []) (l := []) (r := []) (d := [!(atom 0)])
  next => exact Exists.intro (.derelict .id) (Nat.le_refl _)
  next => exact Exists.intro (.derelict .id) (Nat.le_refl _)
  next => exact .refl _
  intro _ h; cases h with
  | head => exact Exists.intro _ rfl
  | tail _ t => cases t

end Logic.Reasoning.Specification.Propositional.Internal.Regression

namespace Logic.Reasoning.Adequacy.Quantified.Tests

open Logic.HigherOrder Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open ImpredicativeIdentity (signature poly)

private abbrev s : Ty signature.arity := .base 0
private def mixed : History signature [s] [[s]] [s, s] :=
  .ordinary s (.predicate [s] (.fresh s (.head _) .empty))
private def changed : History signature [s] [[s]] [s, s] :=
  .fresh s (.head _) (.predicate [s] (.ordinary s .empty))
private def old : Logic.HigherOrder.Term signature [s, s] s := .var (.there .here)
private def recent : Logic.HigherOrder.Term signature [s, s] s := .var .here
private def captured : Logic.HigherOrder.Term signature [s, s] (.arrow s s) :=
  .lam (.var (.there (.there .here)))
private def beta : Logic.HigherOrder.Term signature [s, s] s := .app captured recent
private def test : Binding.Formula signature [s] [[s]] [s,s] := .fixed (.equal beta old)
private def block : Binding.Formula signature [s] [] [] :=
  .nabla s (.head _) (.fixed (.equal (.var (A := s) .here) (.var .here)))

private def query : Claim signature := .mk [s] .free [[s]] [s,s] mixed [test] test
private def bound : Claim signature := .mk [s] .free [] [] .empty [block] block
private def polyClaim (m : Logic.Mode) : Claim signature := .mk [] m [] [] .empty [] poly
private def self : Evidence (polyClaim .full) :=
  ImpredicativeIdentity.applySelf ImpredicativeIdentity.identity
private def genericProof : Evidence bound :=
  Tree.blockR (allowed := .head (a := s) []) (bodies := [.fixed (.equal
    (.var (A := s) .here) (.var .here))]) (g := []) .id

-- One decoder operates on the signature supplied by the application.
-- The expected input is never recovered from the evidence stream.
example : unpack (Claim signature) (tokens query) = some query := unpack_tokens query

example : Not (Higher.Derives .free [] (.eq (quoteR mixed) (quoteR changed))) := by
  rw [literal_iff]; intro h; cases h
example : Not (Higher.Derives .free [] (.eq (quoteR beta) (quoteR old))) := by
  rw [literal_iff]; intro h; cases h

example : Holds (fact (hist := mixed.terms) (fs := []) (.convert beta old)) := by
  rw [fact_iff, FactTree.check, checkBetaEta_iff]
  exact Convert.beta (.var (.there (.there .here))) recent

#guard !(checkBetaEta recent old)
#guard checkBetaEta beta old

example : Holds (reusableGoal [test, .bang test, test]) := by rw [reusableGoal_iff]; rfl

-- A fixed leaf with an embedded bang has different rules from an outer bang.
example : Not (Holds (reusableGoal
    [Binding.Formula.fixed (S := signature) (N := []) (P := []) (G := []) (.bang .one)])) := by
  rw [reusableGoal_iff]; decide

example : Holds (obligations self) := (obligations_iff self).mpr rfl
example : Holds (obligations genericProof) := (obligations_iff genericProof).mpr rfl
example : (exists evidence proof, replay signature (tokens query) evidence proof = true) :=
  (twoCheckers query).mpr .id

-- Execute the raw input paths. Cut is rejected in free mode even when
-- all sequent indices match. Trailing and truncated streams are rejected.
#guard checkTokens signature (tokens (polyClaim .full)) (tokens self)
#guard !(checkTokens signature (tokens (polyClaim .free)) (tokens self))
#guard checkTokens signature (tokens query) (tokens (X := Evidence query) .id)
#guard checkTokens signature (tokens bound) (tokens genericProof)
#guard !(checkTokens signature (tokens bound) (tokens self))
#guard !(checkTokens signature [] (tokens self))
#guard !(checkTokens signature (tokens query) [])
#guard !(checkTokens signature (tokens query ++ [1]) (tokens (X := Evidence query) .id))
#guard !(checkTokens signature (tokens bound) (tokens genericProof ++ [0]))
#guard (getMixed signature [] [[s]] [s,s] (putMixed mixed)).isNone

private def doneTree : Higher.Tree [] := .introImp .bot .bot (.hyp .bot)
private def proofTokens := Higher.Wire.emit (Higher.Wire.direct doneTree) []

#guard replay signature (tokens bound) (tokens genericProof) proofTokens
#guard !(replay signature (tokens (polyClaim .full)) (tokens self) proofTokens)

-- R reconstructs raw proof nodes before any external typed decoding.
open Specification.Indexed
open scoped Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
private abbrev F := Binding.Formula signature [s] [[s]] [s,s]
private abbrev unit : F := .fixed .one
private abbrev top : F := .fixed .top
private def idTree : Tree .free mixed [test] test := .id
private def unitTree : Tree .free mixed [] unit := .oneR
private def pairTree : Tree .free mixed [test, test] (.tensor test test) :=
  .tensorR (Gamma := [test]) (Delta := [test]) idTree idTree

private def Raw {g : List F} {a : F} (t : Tree .free mixed g a) :=
  Specification.Indexed.Basics.Holds
    (Specification.Indexed.Basics.checks (data g) (data a) (data t))

example : Raw idTree := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.exchange (.swap test test []) pairTree) :=
  (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw unitTree := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.oneL idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw pairTree := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.tensorL pairTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.lolliR idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.lolliL unitTree idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.withR idTree idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.withL1 (B := unit) idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.withL2 (A := unit) idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.plusR1 (B := unit) idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.plusR2 (A := unit) idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.plusL idTree idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.topR (Gamma := [test, test])) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.zeroL (Gamma := [test]) (C := top)) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.promote idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.derelict idTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.weaken (A := test) unitTree) := (Basics.checkTree_iff _).mpr (And.intro rfl rfl)
example : Raw (.contract (.weaken (A := test) (.weaken (A := test) unitTree))) :=
  (Basics.checkTree_iff _).mpr (And.intro rfl rfl)

-- The same R proof cannot be reused for a different literal list.
example : Not (Specification.Indexed.Basics.Holds (Specification.Indexed.Basics.checks
    (data [test, test]) (data test) (data idTree))) := by
  intro p
  cases Specification.Indexed.Basics.checks_iff.mp p

example : Not (Raw (.promote (Tree.id (A := unit)))) := by
  unfold Raw
  rw [Basics.checkTree_iff]
  intro p; cases p.2

example (w : BinderTrial.Bits) : Not (Specification.Indexed.Basics.Holds
    (Specification.Indexed.Basics.exchange (data [test,test]) (data [test]) w)) := by
  rw [Basics.permutation_iff]
  intro p
  cases p; rename_i e _
  cases e.sound.length_eq

example : Specification.Indexed.Basics.Holds (Specification.Indexed.Basics.derivable
    (data [test,test]) (data (Binding.Formula.tensor test test))) := by
  apply (Basics.internal_iff .free mixed _ _).mpr
  exact Exists.intro pairTree (.tensorR (.identity _) (.identity _))

-- The same goal can have proofs in the fragment even if this tree is outside.
example : Not (Raw (Tree.cut unitTree (Tree.id (A := unit)))) := by
  unfold Raw
  rw [Basics.checkTree_iff]
  intro p; cases p.1

end Logic.Reasoning.Adequacy.Quantified.Tests

namespace Logic.Reasoning.Adequacy.Quantified.Traversal.Tests

open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Logic.Reasoning.Adequacy.Quantified
open Logic.Reasoning.Adequacy.Quantified.Action
open BinderTrial (Bits)
open Logic.Reasoning.Specification.Indexed.Traversal
  (Eval legacy act terms slots replace supplyOne original)

private abbrev S := ImpredicativeIdentity.signature
private abbrev s : Ty S.arity := .base 0
private def older : _root_.Logic.HigherOrder.Term S [s, s] s :=
  .var (_root_.Logic.HigherOrder.Var.there .here)
private def newer : _root_.Logic.HigherOrder.Term S [s, s] s :=
  .var .here

private def swapTwo : Substitution S [s, s] [s, s] := fun v =>
  match v with
  | .here => .var (.there .here)
  | .there .here => .var .here
  | .there (.there j) => nomatch j

private def positive : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S [] [s, s] :=
  .equal older newer
private def binding : Binding.Formula S [] [] [s, s] := .fixed positive
private def nested : Binding.Formula S [] [] [] :=
  .all s (.all s (.fixed (.equal (.var (.there .here)) (.var .here))))

private def captured : Substitution S [s, s] [s] := fun v =>
  match v with
  | .here => .var .here
  | .there .here => .const 0 Fin.elim0
  | .there (.there j) => nomatch j
private def pred : Binding.Formula S [] [[s, s]] [s] := .pred .here captured

private abbrev K : List (Ty S.arity) := [s]
private abbrev Two : List (List (Ty S.arity)) := K :: K :: []

private def oneArgument {G : List (Ty S.arity)}
    (t : _root_.Logic.HigherOrder.Term S G s) : Substitution S K G :=
  fun i => match i with
    | .here => t
    | .there j => nomatch j

private def olderSlot : _root_.Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot Two K :=
  .there .here

private def newerSlot : _root_.Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot Two K :=
  .here

private def swapSlots : Renaming Two Two :=
  fun i => match i with
    | .here => .there .here
    | .there .here => .here
    | .there (.there j) => nomatch j

private def swapSlotsCode : Bits :=
  Logic.Reasoning.Specification.Indexed.Action.push
    (_root_.Logic.Reasoning.Specification.Indexed.Terms.varCode (data olderSlot))
    (Logic.Reasoning.Specification.Indexed.Action.push
      (_root_.Logic.Reasoning.Specification.Indexed.Terms.varCode (data newerSlot))
      Logic.Reasoning.Specification.Indexed.Action.unitEnv)

private theorem swapSlotsCode_realizes :
    Traversal.Syntax.SlotRenames swapSlotsCode swapSlots := by
  intro J i
  cases i with
  | here => exact .head
  | there i =>
      cases i with
      | here => exact .tail .head
      | there j => cases j

private def slotFormula : Binding.Formula S [] Two [s] :=
  .all s (.allPred K (.tensor
    (.pred .here (oneArgument (.var .here)))
    (.pred (.there .here) (oneArgument (.var .here)))))

private def replacementValue : Binding.Formula S [] (K :: []) [s, s] :=
  .pred .here (oneArgument (.var (.there .here)))

private def instantiatedSlotFormula : Binding.Formula S [] (K :: []) [s] :=
  slotFormula.instantiatePredicate replacementValue

-- The action preserves the identity substitution under a fixed leaf.
example : Eval (legacy
      (explicit (S := S) (G := [s, s]) (D := [s, s])
        (Logic.HigherOrder.Quantified.identitySubstitution (S := S) [s, s])) (data positive))
      (data (Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula
        (Logic.HigherOrder.Quantified.identitySubstitution (S := S) [s, s]) positive)) :=
  Traversal.Syntax.legacy (realizesTable (S := S) (G := [s, s]) (D := [s, s])
    (Logic.HigherOrder.Quantified.identitySubstitution (S := S) [s, s])) positive

-- Opening two equal-sort binders keeps the older occurrence distinct.
example : Eval (act (terms (explicit (S := S) (G := []) (D := [])
      (Logic.HigherOrder.Quantified.identitySubstitution (S := S) []))) (data nested))
      (data (nested.substitute
        (Logic.HigherOrder.Quantified.identitySubstitution (S := S) []))) :=
  Traversal.Syntax.formula (realizesTable (S := S) (G := []) (D := [])
    (Logic.HigherOrder.Quantified.identitySubstitution (S := S) [])) nested

-- A swap is reflected by the action, including its effect on a fixed leaf.
example : Eval (legacy (explicit swapTwo) (data positive))
      (data (Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula swapTwo positive)) :=
  Traversal.Syntax.legacy (realizesTable swapTwo) positive

-- A predicate with two formal arguments retains the captured term.
example : Eval (act (terms (explicit (S := S) (G := [s]) (D := [s])
      (Logic.HigherOrder.Quantified.identitySubstitution (S := S) [s]))) (data pred))
      (data (pred.substitute
        (Logic.HigherOrder.Quantified.identitySubstitution (S := S) [s]))) :=
  Traversal.Syntax.formula (realizesTable (S := S) (G := [s]) (D := [s])
    (Logic.HigherOrder.Quantified.identitySubstitution (S := S) [s])) pred

-- A stale output is rejected by the exact indexed agreement theorem.
example {y : Bits} (h : Not (y = data (binding.substitute swapTwo))) :
    Not (Logic.Reasoning.Specification.Indexed.Theory.Reach
      Logic.Reasoning.Specification.Indexed.Traversal.program
      (Logic.Reasoning.Specification.Indexed.Theory.mark 1
        (Bits.pair (act (terms (explicit swapTwo)) (data binding)) y))) := by
  intro proof
  have eq := (Traversal.Syntax.derivable_iff (realizesTable swapTwo) binding y).mp proof
  exact h eq

-- Predicate renaming swaps the two outer slots while preserving a newly
-- introduced predicate binder and every term argument.
example : Eval (act (slots swapSlotsCode) (data slotFormula))
      (data (slotFormula.rename swapSlots)) :=
  Traversal.Syntax.formula_rename swapSlotsCode_realizes slotFormula

example : Traversal.Syntax.SlotRenames
      (Logic.Reasoning.Specification.Indexed.Action.under swapSlotsCode)
      (liftRenaming K swapSlots) :=
  Traversal.Syntax.slotRenames_lift swapSlotsCode_realizes K

-- A different output cannot masquerade as the renamed formula.
example {y : Bits} (h : Not (y = data (slotFormula.rename swapSlots))) :
    Not (Eval (act (slots swapSlotsCode) (data slotFormula)) y) := by
  intro action
  exact h (Traversal.Syntax.formula_rename_output_unique
    swapSlotsCode_realizes slotFormula action)

-- Predicate instantiation keeps captures inside a term binder and a nested
-- predicate binder while replacing only the selected outer predicate slot.
example : Eval
      (act (replace (supplyOne (data replacementValue) original)) (data slotFormula))
      (data instantiatedSlotFormula) :=
  Traversal.Syntax.instantiatePredicate slotFormula replacementValue

-- The retained formal arguments are protected before the captured term moves
-- beneath the term binder. The indexed action has exactly one output.
example {y : Bits} (h : Not (y = data instantiatedSlotFormula)) :
    Not (Eval
      (act (replace (supplyOne (data replacementValue) original)) (data slotFormula)) y) := by
  intro action
  exact h (Traversal.Syntax.formula_replace_output_unique
    (Traversal.Syntax.replacement_single (P := K :: []) (J := K) (F := [s])
      replacementValue) slotFormula action)

-- A purported output different from the exact result is rejected by the iff.
example {y : Bits} (h : Not (y = data instantiatedSlotFormula))
    (action : Eval
      (act (replace (supplyOne (data replacementValue) original)) (data slotFormula)) y) :
    False :=
  h ((Traversal.Syntax.formula_replace_iff
    (Traversal.Syntax.replacement_single (P := K :: []) (J := K) (F := [s])
      replacementValue) slotFormula y).mp action)

end Logic.Reasoning.Adequacy.Quantified.Traversal.Tests

namespace Logic.Reasoning.Adequacy.Quantified.Formation.Tests
open Logic.HigherOrder
open Specification.Indexed

-- Symbol 2 takes a single argument, all other constructors are nullary.
private def arities (c : Nat) := if c = 2 then 1 else 0
private def nested : Ty arities :=
  .arrow (.base 3) (.con 2 (fun _ => .con 9 Fin.elim0))

example : Higher.Derives .free [] (formed arities [9, 2] (data nested)) := by
  apply (covered_iff _).mpr
  change HasSubset.Subset [2, 9] [9, 2]
  simp [List.subset_def]

example : Not (Higher.Derives .full [] (formed arities [2] (data nested))) := by
  rw [covered_iff]
  intro h
  have bad : List.Mem 9 [2] := h (a := 9) (.tail 2 (.head []))
  cases bad with | tail _ x => cases x

-- No extension of the table can make an empty argument list fit symbol 2.
example (cs : List Nat) : Not (Higher.Derives .free [] (formed arities cs (emptyCon 2))) := by
  intro h
  have e := (nullary_iff arities 2).mp
    ((finite_iff (m := .free) _ _).mp (Exists.intro cs h))
  cases e

example : Higher.Derives .free [] (formed arities [9] (emptyCon 9)) := by
  exact (covered_iff (a := arities) (.con 9 Fin.elim0)).mpr
    ((con_iff _ _).mpr (And.intro (.head _) (fun i => Fin.elim0 i)))

-- The old getTypes decoder may ignore a trailing field at length zero.
-- R must require a canonical terminator even in this case.
example : Not (Higher.Derives .full []
    (formed arities [9] (fork (leaf 10) (leaf 1)))) := by
  intro h
  have k := (Specification.Indexed.Formation.well_iff (m := .full)
    (i := none) (a := arities) (cs := [9]) (x := fork (leaf 10) (leaf 1))).mp h
  generalize he : (fork (leaf 10) (leaf 1) : BinderTrial.Bits) = z at k
  cases k with
  | atom _ => cases he
  | arrow => cases he
  | app c hc hv =>
    cases hc with
    | head =>
      change Specification.Indexed.Formation.Well arities [9] (some 0) _ at hv
      cases hv
      cases he
    | tail _ rest => cases rest

end Logic.Reasoning.Adequacy.Quantified.Formation.Tests

namespace Logic.Reasoning.Adequacy.Quantified.Mixed.Tests
open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Specification.Indexed Specification.Indexed.Mixed

private abbrev S := ImpredicativeIdentity.signature
private abbrev s : Ty S.arity := .base 0
private def first : History S [s] [[s]] [s,s] :=
  .ordinary s (.predicate [s] (.fresh s (.head _) .empty))
private def last : History S [s] [[s]] [s,s] :=
  .fresh s (.head _) (.predicate [s] (.ordinary s .empty))

example : Proved S.arity (history (data [s]) (data first) (data [[s]]) (data [s,s])) :=
  well_iff.mpr (encode first)
example : Proved S.arity (history (data [s]) (data last) (data [[s]]) (data [s,s])) :=
  well_iff.mpr (encode last)
example : Not (data first = data last) := by
  intro eq
  cases Basics.data_inj eq

-- No permission, a forged predecessor or a wrong result scope.
example : Not (Proved S.arity (history (leaf 0) (decl 2 (leaf 0) (data s) (leaf 0))
    (leaf 0) (data [s]))) := by
  intro d
  cases well_iff.mp d with
  | fresh _ _ m => cases m
example : Not (Proved S.arity (history (data [s])
    (decl 1 (data [s]) (data s) (leaf 0)) (leaf 0) (data [s,s]))) := by
  intro d
  cases well_iff.mp d with
  | ordinary h _ => cases h
example : Not (Proved S.arity (history (data [s]) (data first) (leaf 0) (data [s,s]))) := by
  intro d
  cases well_iff.mp d with
  | ordinary h _ => cases h
end Logic.Reasoning.Adequacy.Quantified.Mixed.Tests

namespace Logic.Reasoning.Adequacy.Quantified.Sequents.Tests

open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Specification.Indexed Specification.Indexed.Sequents

private abbrev S := ImpredicativeIdentity.signature
private abbrev s : Ty S.arity := .base 0
private abbrev H : History S [] [] [] := .empty
private abbrev U : Binding.Formula S [] [] [] := .fixed .one
private abbrev T : Binding.Formula S [] [] [] := .fixed .top
private abbrev asks := Query (Terms.signature S)

-- The cut formula does not occur anywhere in the end sequent.
private def hiddenCut (m : Logic.Mode) : Tree m H [] T :=
  .cut (d := []) .oneR (.topR (Gamma := [U]))

example : asks (node (world .full H) (leaf 0) (data T) (data (hiddenCut .full))) :=
  (checkTree_iff (hiddenCut .full)).mpr rfl
example : data (hiddenCut .free) = data (hiddenCut .full) := rfl
example : Not (asks (node (world .free H) (leaf 0) (data T) (data (hiddenCut .full)))) := by
  intro d
  have bad := (checkTree_iff (hiddenCut .free)).mp d
  cases bad
example : asks (derivable (world .full H) (leaf 0) (data T)) :=
  (internal_iff .full H [] T).mpr
    (.intro (hiddenCut .full) ((included_iff _).mpr rfl))

-- Predicate substitution at a quantified type, with cut and self-application.
private def selfUse := ImpredicativeIdentity.applySelf ImpredicativeIdentity.identity
example : asks (derivable (world .full H) (leaf 0) (data ImpredicativeIdentity.poly)) :=
  (internal_iff .full H [] _).mpr (.intro selfUse ((included_iff _).mpr rfl))

private def body : Binding.Formula S [s] [] [s] :=
  .fixed (.equal (.var (A := s) .here) (.var .here))
private def gen : Binding.Formula S [s] [] [] := .nabla s (.head _) body
private abbrev names : History S [s] [] [] := .empty
private def shared : Tree .free names [gen] gen :=
  Tree.blockR (allowed := .head (a := s) []) (bodies := [body]) (g := []) .id

example : asks (derivable (world .free names) (data [gen]) (data gen)) :=
  (internal_iff .free names [gen] gen).mpr (.intro shared (.blockR (.identity body)))

-- Reuse the same raw generic formula under a permission list that forbids it.
example : Not (Formulas.Check S (Specification.Indexed.Formulas.form
    (leaf 0) (leaf 0) (leaf 0) (data gen))) := by
  intro d
  let .intro a e := Formulas.recover (S := S) (N := []) (P := []) (G := []) d
  cases a with
  | nabla _ allowed _ => cases allowed
  | _ => cases e

private def openAtom : Binding.Formula S [] [[]] [] :=
  .pred .here Logic.HigherOrder.Term.var
example : Not (Formulas.Check S (Specification.Indexed.Formulas.form
    (leaf 0) (leaf 0) (leaf 0) (data openAtom))) := by
  intro d
  let .intro a e := Formulas.recover (S := S) (N := []) (P := []) (G := []) d
  cases a with
  | pred i _ => cases i
  | _ => cases e

private def allOne : Binding.Formula S [] [] [] := .all s (.fixed .one)
private def termProof : Tree .free H [] allOne := .allR .oneR
example : asks (node (world .free H) (leaf 0) (data allOne) (data termProof)) :=
  (checkTree_iff termProof).mpr rfl

private abbrev localH : History S [s] [] [s] := .ordinary s .empty
private def useTwice : Tree .free localH [body] body :=
  .contractFact (.equal (.var (A := s) .here) (.var .here))
    (.factL (.equal (.var (A := s) .here) (.var .here)) .id)
example : asks (node (world .free localH) (data [body]) (data body) (data useTwice)) :=
  (checkTree_iff useTwice).mpr rfl

example (f : BinderTrial.Bits) : Not (asks (asFact f (data openAtom))) := by
  intro d
  have impossible : AsFact f (data openAtom) :=
    Theory.holds_iff.mp d _ (Specification.Indexed.Sequents.closed _)
      (fun _ => Specification.Indexed.Sequents.inputs _)
  cases impossible

-- Two selected resources must open under the same declaration.
private def twoNames : Tree .free names [gen, gen] (.nabla s (.head _) (.tensor body body)) :=
  Tree.blockR (allowed := .head (a := s) []) (bodies := [body, body]) (g := [])
    (.tensorR (Gamma := [body]) (Delta := [body]) .id .id)
example : asks (node (world .free names) (data [gen, gen])
    (data (Binding.Formula.nabla s (.head _) (.tensor body body))) (data twoNames)) :=
  (checkTree_iff twoNames).mpr rfl

-- An extra eigenvariable cannot serve as a witness in its parent.
private def here : Logic.HigherOrder.Term S [s] s := .var .here
example : Not (Formulas.Check S
    (Specification.Indexed.Formulas.termTest (leaf 0) (data s) (data here))) := by
  intro d
  let .intro x e := Formulas.recoverTerm (S := S) (G := []) (t := s) d
  cases x with
  | var i => cases i
  | _ => cases e

-- A hidden fresh declaration cannot be reused in a different order.
private abbrev ordered : History S [s] [] [s,s] := .fresh s (.head _) (.ordinary s .empty)
private abbrev swapped : History S [s] [] [s,s] := .ordinary s (.fresh s (.head _) .empty)
private def newest : Logic.HigherOrder.Term S [s,s] s := .var .here
private def prior : Logic.HigherOrder.Term S [s,s] s := .var (.there .here)
private def pairTest : Binding.Formula S [s] [] [s,s] :=
  .fixed (.fresh s (.head _) newest prior)
private def freshProof : Tree .free ordered [] pairTest :=
  .factR (h := ordered) (f := .fresh (.head _) newest prior)
    (.history (.newest (.head (a := s) []) (.ordinary s .empty) here)) .oneR
example : asks (node (world .free ordered) (leaf 0) (data pairTest) (data freshProof)) :=
  (checkTree_iff freshProof).mpr rfl
example : Not (asks (node (world .free swapped) (leaf 0) (data pairTest) (data freshProof))) := by
  intro p
  have raw := Specification.Indexed.Sequents.check_iff.mp p
  cases raw with
  | factR _ _ _ _ _ _ _ _ _ _ _ erase _ fact _ =>
    have eh := Freshness.eraseUnique erase (Freshness.eraseHistory swapped)
    subst_vars
    cases fact with
    | history apart => cases apart

private def falseEq : Binding.Formula S [s] [] [s,s] := .fixed (.equal newest prior)
private def badConversion : Tree .free ordered [] falseEq := .factR (.convert newest prior) .oneR
example : Not (asks (node (world .free ordered) (leaf 0) (data falseEq) (data badConversion))) := by
  intro p
  have bad := (checkTree_iff badConversion).mp p
  change (checkBetaEta newest prior && true) = true at bad
  rw [checkBetaEta, BetaEta.normalizeOfNormal ((BetaEta.reduceNone_iff _).mp rfl),
    BetaEta.normalizeOfNormal ((BetaEta.reduceNone_iff _).mp rfl)] at bad
  cases bad

private def identityFn : Logic.HigherOrder.Term S [s] (.arrow s s) := .lam (.var .here)
example : Specification.Indexed.Conversion.Query (Terms.signature S)
    (Specification.Indexed.Conversion.equiv (data [s]) (data s)
      (data (Logic.HigherOrder.Term.app identityFn here)) (data here)) :=
  (Conversion.convert_iff _ _).mpr (.beta _ _)
example : Specification.Indexed.Conversion.Query (Terms.signature S)
    (Specification.Indexed.Conversion.equiv (data [s]) (data (.arrow s s : Ty S.arity))
      (data (Logic.HigherOrder.Term.lam
        (.app (Logic.HigherOrder.weaken s identityFn) (.var .here)))) (data identityFn)) :=
  (Conversion.convert_iff _ _).mpr (.eta _)

private def usePosition : Tree .free localH [body, body] body :=
  .facts (fs := [.equal here here, .equal here here]) (.hyp (.tail .head))
example : asks (node (world .free localH) (data [body, body]) (data body) (data usePosition)) :=
  (checkTree_iff usePosition).mpr rfl

private def impossible : Binding.Formula S [s] [] [s] := .fixed (.fresh s (.head _) here here)
private def inconsistentProof : Tree .free localH [impossible, body] body :=
  .absurdFacts (fs := [.fresh (.head _) here here]) (g := [body])
    (.mk s (.head _) here (.hyp .head))
example : asks (node (world .free localH) (data [impossible, body]) (data body)
    (data inconsistentProof)) := (checkTree_iff inconsistentProof).mpr rfl

-- Dropping the suffix invalidates this proof, even when the pure prefix conflicts.
example : Not (asks (node (world .free localH) (data [impossible]) (data body)
    (data inconsistentProof))) := by
  intro p
  have raw := Specification.Indexed.Sequents.check_iff.mp p
  cases raw with
  | absurdFacts _ _ _ _ _ _ _ _ _ _ _ _ _ _ split _ =>
    cases split with
    | cons _ _ _ _ rest => cases rest

private def changed : Tree .free localH [body] body :=
  .rewrite (fs := []) (g := [body])
    (.substitute body Logic.HigherOrder.Term.var Logic.HigherOrder.Term.var
      (fun i => nomatch i) (fun i => .convert (.var i) (.var i))) .id
example : asks (node (world .free localH) (data [body]) (data body) (data changed)) :=
  (checkTree_iff changed).mpr (by
    change ((checkBetaEta here here && true) && true) = true
    rw [(checkBetaEta_iff _ _).mpr (.refl _)]
    rfl)

-- A table of length one requires an equality certificate, even for reflexivity.
example : Not (Specification.Indexed.Rewriting.Query (Terms.signature S)
    (Specification.Indexed.Rewriting.table (data [s]) (data [s]) (data localH.terms)
      (leaf 0) (data [s]) (data [here]) (data [here]) (leaf 0))) := by
  intro p
  cases Specification.Indexed.Rewriting.table_iff.mp p

example : holds .free H [] ImpredicativeIdentity.poly :=
  cutFree_iff.mp ((internal_iff .full H [] _).mpr (.intro selfUse ((included_iff _).mpr rfl)))
example : holds .free H [U] U :=
  splice (a := U) (g := [U]) (d := []) ((derives_iff _ _ _ _).mpr .id)
    ((derives_iff _ _ _ _).mpr .id)

open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.CheckExamples

example : holds .free H
    [(fill quantifiedBody (least quantifiedBody)).openArguments Examples.noArgs]
    (leastAt quantifiedBody Examples.noArgs) :=
  (fixedPoint quantifiedBody quantifiedAccepted H Examples.noArgs).1

example : Not (checkPositive (negativeQuantifiedBody (S := S) (N := []) (P := []) (G := [])) = true) := by
  rw [negativeQuantifiedRejected]
  intro h
  cases h

-- A witness referencing an eigenvariable cannot escape the nested scope.
private def oneArg : Binding.Formula S [] [[s]] [s] :=
  .pred .here Logic.HigherOrder.Term.var

example : Not (Formulas.Check S (Specification.Indexed.Formulas.form
    (leaf 0) (data [[s]]) (leaf 0) (data oneArg))) := by
  intro p
  let .intro a e := Formulas.recover (S := S) (N := []) (P := [[s]]) (G := []) p
  cases a with
  | pred slot args =>
    cases slot with
    | here =>
      have z := Evidence.fork_inj (Evidence.fork_inj (Evidence.fork_inj e).2).2
      have arg := (Evidence.fork_inj z.2).1
      change data here = data (args .here) at arg
      generalize args .here = q at arg
      cases q with
      | var v => cases v
      | _ => cases arg
    | there i => cases i
  | _ => cases e

-- A missing argument is different from an empty list of formal arguments.
example : Not (Formulas.Check S (Specification.Indexed.Formulas.form
    (leaf 0) (data [[s]]) (data [s]) (Specification.Indexed.Traversal.call
      (data [s]) (leaf 0) (leaf 0)))) := by
  intro p
  let .intro a e := Formulas.recover (S := S) (N := []) (P := [[s]]) (G := [s]) p
  cases a with
  | pred i args =>
    cases i with
    | here => cases e
    | there j => cases j
  | _ => cases e

-- This statement quantifies over R tokens alone once declarations
-- have been selected. No serialized SL tree is supplied to checkR.
example : exists ds proof, checkR ds .full H [] ImpredicativeIdentity.poly proof = true :=
  (checkR_iff .full H [] _).mpr (selfUse.sound rfl)

end Logic.Reasoning.Adequacy.Quantified.Sequents.Tests
