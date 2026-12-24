import Lucifer.Nominal.Prefix

namespace Lucifer.Nominal.Prefix
open FirstOrder

/-- A typed one-hole formula can be rewritten in either direction. The
    template may contain binders and multiple occurrences of the variable. -/
inductive Replacement {G s} (t u : Term G s) : FirstOrder.Formula G -> FirstOrder.Formula G -> Prop where
  | forward (F : FirstOrder.Formula (s :: G)) : Replacement t u (instantiate s t F) (instantiate s u F)
  | backward (F : FirstOrder.Formula (s :: G)) : Replacement t u (instantiate s u F) (instantiate s t F)

theorem Replacement.substitution {G H s} {t u : Term G s} {A B} (rep : Replacement t u A B)
    (sigma : Substitution G H) : Replacement (substitute sigma t) (substitute sigma u)
      (substituteFormula sigma A) (substituteFormula sigma B) := by
  cases rep with
  | forward F => simp only [substituteInstantiate]; exact .forward _
  | backward F => simp only [substituteInstantiate]; exact .backward _

theorem Replacement.reflexive {G s} {t : Term G s} {A B} (rep : Replacement t t A B) : A = B := by
  cases rep <;> rfl

/-- A distinguished prefix assumption, side resources D, and a prefix goal.
    The generic rule opens both binders with the same name. A primitive cut
    in full mode can have an arbitrary prefix, including nested nabla. -/
inductive Entails {k : Ty} (m : FirstOrder.Mode) : {G : List Ty} ->
    History k G -> Goal k G -> FirstOrder.Context G -> Goal k G -> Prop where
  | id {G} {g : History k G} {A} : Entails m g A [] A
  | foL {G} {g : History k G} {A D B} :
      Derivation m g (A :: D) B -> Entails m g (.fo A) D B
  | freshL {G s} {g : History k G} {n : Term G k} {t : Term G s} {D B} :
      Derivation m g (.one :: D) B -> Entails m g (.fresh n t) D B
  | equalL {G s} {g : History k G} {t u : Term G s} {D B} :
      Derivation m g (.one :: D) B -> Entails m g (.equal t u) D B
  | rewriteL {G s} {g : History k G} {t u : Term G s} {A C D V B} :
      Replacement t u A C -> D.Perm (A :: V) ->
      Derivation m g (C :: V) B -> Entails m g (.equal t u) D B
  | nablaL {G} {g : History k G} {A D B} :
      Entails m (.fresh g) A (weakenContext k D) (B.subst (weakeningSubstitution k)) ->
      Entails m g (.nabla A) D B
  | generic {G} {g : History k G} {A D B} :
      Entails m (.fresh g) A (weakenContext k D) B -> Entails m g (.nabla A) D (.nabla B)
  | cut {G} {g : History k G} {A V B D C} : m = .full ->
      Entails m g A V B -> Entails m g B D C -> Entails m g A (V ++ D) C

theorem Entails.substitution {k G H m} {g : History k G} {h : History k H} {A D B}
    (proof : Entails m g A D B) (f : History.Map g h) :
    Entails m h (A.subst f.terms) (substituteContext f.terms D) (B.subst f.terms) := by
  induction proof generalizing H with
  | id => exact .id
  | foL p => exact .foL (Prefix.substitution p f)
  | freshL p =>
    apply Entails.freshL
    simpa only [substituteContext, List.map_cons, substituteFormula] using Prefix.substitution p f
  | equalL p =>
    apply Entails.equalL
    simpa only [substituteContext, List.map_cons, substituteFormula] using Prefix.substitution p f
  | rewriteL rep perm p =>
    exact .rewriteL (rep.substitution f.terms) (perm.map _) (Prefix.substitution p f)
  | nablaL _ ih =>
    apply Entails.nablaL
    simpa only [History.Map.terms, substituteWeakeningContext, Goal.weakeningSubst] using ih (.liftFresh f)
  | generic _ ih =>
    apply Entails.generic
    simpa only [History.Map.terms, substituteWeakeningContext] using ih (.liftFresh f)
  | cut eq _ _ ihp ihq =>
    rw [Reduction.substituteContextAppend]
    exact .cut eq (ihp f) (ihq f)

private theorem dropContext {G} (k : Ty) (D : FirstOrder.Context G) :
    substituteContext (weakeningSubstitution k) D = weakenContext k D := rfl

/-- Use a cut-free specification at its full prefix. The principal generic
    case consumes the introduction and continues on their common body. -/
theorem applyCutFree {k G} {g : History k G} {A D B}
    (use : Entails .free g A D B) {V} (proof : Derivation .free g V A) :
    Derivation .free g (V ++ D) B := by
  induction use with
  | id => simpa only [List.append_nil] using proof
  | foL consumer =>
    cases proof with
    | fo producer => exact cutAdmissible producer consumer
    | cut eq => cases eq
  | freshL consumer =>
    cases proof with
    | freshR _ p => exact cutAdmissible p consumer
    | cut eq => cases eq
  | equalL consumer =>
    cases proof with
    | reflR _ p => exact cutAdmissible p consumer
    | cut eq => cases eq
  | rewriteL rep perm consumer =>
    cases proof with
    | reflR _ p =>
      have same := rep.reflexive
      cases same
      exact Prefix.exchange (cutAdmissible p (oneLeft consumer)) (perm.symm.append_left _)
    | cut eq => cases eq
  | nablaL _ ih =>
    cases proof with
    | nablaR producer =>
      apply restrictScope (.here _) _
      simpa only [History.Insert.embedding, History.Map.terms, dropContext, weakenContext, List.map_append] using ih producer
    | cut eq => cases eq
  | generic _ ih =>
    cases proof with
    | nablaR producer =>
      apply Derivation.nablaR
      simpa only [weakenContext, List.map_append] using ih producer
    | cut eq => cases eq
  | cut eq => cases eq

/-- Compose two focused entailments. Identity preserves the whole context;
    a pair of generic steps removes one binder from the middle formula. -/
theorem composeCutFree {k G} {g : History k G} {A V B D C}
    (p : Entails .free g A V B) (q : Entails .free g B D C) :
    Entails .free g A (V ++ D) C := by
  induction p with
  | id => exact q
  | foL producer => exact .foL (applyCutFree q producer)
  | freshL producer => exact .freshL (applyCutFree q producer)
  | equalL producer => exact .equalL (applyCutFree q producer)
  | rewriteL rep perm producer =>
    exact .rewriteL rep (perm.append_right _) (applyCutFree q producer)
  | nablaL p ih =>
    apply Entails.nablaL
    simpa only [History.Map.terms, dropContext, weakenContext, List.map_append] using
      ih (q.substitution (.dropFresh _))
  | generic p ih =>
    cases q with
    | id => simpa only [List.append_nil] using Entails.generic p
    | nablaL q =>
      apply Entails.nablaL
      simpa only [weakenContext, List.map_append] using ih q
    | generic q =>
      apply Entails.generic
      simpa only [weakenContext, List.map_append] using ih q
    | cut eq => cases eq
  | cut eq => cases eq

theorem Entails.cutElimination {k G} {g : History k G} {A D B}
    (p : Entails .full g A D B) : Entails .free g A D B := by
  induction p with
  | id => exact .id
  | foL p => exact .foL (Prefix.cutElimination p)
  | freshL p => exact .freshL (Prefix.cutElimination p)
  | equalL p => exact .equalL (Prefix.cutElimination p)
  | rewriteL rep perm p => exact .rewriteL rep perm (Prefix.cutElimination p)
  | nablaL _ ih => exact .nablaL ih
  | generic _ ih => exact .generic ih
  | cut _ _ _ ihp ihq => exact composeCutFree ihp ihq

theorem applyTheorem {k G} {g : History k G} {A D B V}
    (lemmaProof : Derivation .full g V A) (consumer : Entails .full g A D B) :
    Derivation .free g (V ++ D) B :=
  applyCutFree consumer.cutElimination (cutElimination lemmaProof)

theorem Entails.exchange {k G} {g : History k G} {A D V B}
    (p : Entails .free g A D B) (perm : D.Perm V) : Entails .free g A V B := by
  induction p with
  | id =>
    obtain rfl := List.Perm.nil_eq perm
    exact .id
  | foL q => exact .foL (Prefix.exchange q (.cons _ perm))
  | freshL q => exact .freshL (Prefix.exchange q (.cons _ perm))
  | equalL q => exact .equalL (Prefix.exchange q (.cons _ perm))
  | rewriteL rep whereAt q => exact .rewriteL rep (perm.symm.trans whereAt) q
  | nablaL _ ih => exact .nablaL (ih (perm.map _))
  | generic _ ih => exact .generic (ih (perm.map _))
  | cut eq => cases eq

theorem Entails.conservative {k G} {g : History k G} {A D B} :
    Entails .full g (.fo A) D (.fo B) <-> FirstOrder.CutFree (A :: D) B := by
  constructor
  . intro p
    cases p.cutElimination with
    | id => exact .id
    | foL q => exact Prefix.conservative q
    | cut eq => cases eq
  . intro q
    exact .foL (.fo (q.ofCutFree .full))

end Lucifer.Nominal.Prefix
