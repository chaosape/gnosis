import Lucifer.FirstOrder.Cut
import Lucifer.Nominal.FreshScope

namespace Lucifer.Nominal
open FirstOrder

/-- A syntactic freshness side condition: a new name avoids every older term.
    History maps transport existing evidence, including past later variables. -/
inductive Apart {k : Ty} : {G : List Ty} -> History k G -> Term G k ->
    {s : Ty} -> Term G s -> Prop where
  | newest {G s} (g : History k G) (t : Term G s) :
      Apart (.fresh g) (freshTerm k) (weaken k t)
  | transport {G D s} {g : History k G} {d : History k D} {n : Term G k} {t : Term G s}
      (m : History.Map g d) : Apart g n t ->
      Apart d (substitute m.terms n) (substitute m.terms t)
  | restrict {G D s} {g : History k G} {d : History k D} {n : Term G k} {t : Term G s}
      (o : History.Insert g d) : Apart d (substitute o.embedding.terms n) (substitute o.embedding.terms t) ->
      Apart g n t

namespace Prefix

/-- Right-hand specifications with an outer generic prefix. The linear
    assumptions and the leaves of type fo use the full first-order calculus. -/
inductive Goal (k : Ty) : List Ty -> Type where
  | fo {G} (A : FirstOrder.Formula G) : Goal k G
  | fresh {G s} (n : Term G k) (t : Term G s) : Goal k G
  | equal {G s} (t u : Term G s) : Goal k G
  | nabla {G} (body : Goal k (k :: G)) : Goal k G

def Goal.subst {k G D} (sigma : Substitution G D) : Goal k G -> Goal k D
  | .fo A => .fo (substituteFormula sigma A)
  | .fresh n t => .fresh (substitute sigma n) (substitute sigma t)
  | .equal t u => .equal (substitute sigma t) (substitute sigma u)
  | .nabla body => .nabla (body.subst (liftSubstitution k sigma))

theorem Goal.substCompose {k G D H} (B : Goal k G) (f : Substitution G D) (g : Substitution D H) :
    (B.subst f).subst g = B.subst (composeSubstitution f g) := by
  induction B generalizing D H with
  | fo _ => simp only [subst, substituteFormulaComposition]
  | equal _ _ | fresh _ _ => simp only [subst, substituteComposition]
  | nabla _ ih => simp only [subst, liftComposition, ih]

theorem Goal.weakeningSubst {k G D} (B : Goal k G) (f : Substitution G D) :
    (B.subst (weakeningSubstitution k)).subst (liftSubstitution k f) =
      (B.subst f).subst (weakeningSubstitution k) := by
  rw [substCompose, substCompose]
  congr 1
  funext ty i h
  exact (substituteByWeakening k (f ty i h)).symm

inductive Derivation {k : Ty} (m : FirstOrder.Mode) : {G : List Ty} ->
    History k G -> FirstOrder.Context G -> Goal k G -> Prop where
  | fo {G} {g : History k G} {D A} : FirstOrder.Derives m D A -> Derivation m g D (.fo A)
  | freshR {G s} {g : History k G} {D} {n : Term G k} {t : Term G s} :
      Apart g n t -> FirstOrder.Derives m D .one -> Derivation m g D (.fresh n t)
  | reflR {G s} {g : History k G} {D} (t : Term G s) :
      FirstOrder.Derives m D .one -> Derivation m g D (.equal t t)
  | nablaR {G} {g : History k G} {D B} :
      Derivation m (.fresh g) (weakenContext k D) B -> Derivation m g D (.nabla B)
  | cut {G} {g : History k G} {V D A B} : m = .full ->
      FirstOrder.Derives m V A -> Derivation m g (A :: D) B -> Derivation m g (V ++ D) B

theorem substitution {k G D m} {g : History k G} {d : History k D} {V B}
    (proof : Derivation m g V B) (f : History.Map g d) :
    Derivation m d (substituteContext f.terms V) (B.subst f.terms) := by
  induction proof generalizing D with
  | fo p => exact .fo (substituteDerivation p f.terms)
  | freshR h p =>
    exact .freshR (.transport f h) (substituteDerivation p f.terms)
  | reflR t p => exact .reflR _ (substituteDerivation p f.terms)
  | nablaR _ ih =>
    apply Derivation.nablaR
    simpa only [History.Map.terms, substituteWeakeningContext] using ih (.liftFresh f)
  | cut eq p _ ih =>
    simp only [Reduction.substituteContextAppend]
    exact .cut eq (substituteDerivation p f.terms) (ih f)

private theorem cutInto {k G} {g : History k G} {W B}
    (p : Derivation .free g W B) :
    forall {A D V}, W = A :: D -> FirstOrder.CutFree V A -> Derivation .free g (V ++ D) B := by
  induction p with
  | fo p => rintro A D V rfl q; exact .fo (FirstOrder.cutAdmissible q p)
  | freshR h p => rintro A D V rfl q; exact .freshR h (FirstOrder.cutAdmissible q p)
  | reflR t p => rintro A D V rfl q; exact .reflR t (FirstOrder.cutAdmissible q p)
  | nablaR _ ih =>
    rintro A D V rfl q
    apply Derivation.nablaR
    have raised : FirstOrder.CutFree (weakenContext k V) (weakenFormula k A) :=
      substituteDerivation q (weakeningSubstitution k)
    simpa only [weakenContext, List.map_append] using ih (D := weakenContext k D) rfl raised
  | cut eq => cases eq

theorem cutAdmissible {k G} {g : History k G} {V D A B}
    (p : FirstOrder.CutFree V A) (q : Derivation .free g (A :: D) B) :
    Derivation .free g (V ++ D) B := cutInto q rfl p

theorem cutElimination {k G} {g : History k G} {D B} (p : Derivation .full g D B) :
    Derivation .free g D B := by
  induction p with
  | fo p => exact .fo (FirstOrder.cutElimination p)
  | freshR h p => exact .freshR h (FirstOrder.cutElimination p)
  | reflR t p => exact .reflR t (FirstOrder.cutElimination p)
  | nablaR _ ih => exact .nablaR ih
  | cut _ p _ ih => exact cutAdmissible (FirstOrder.cutElimination p) ih

theorem exchange {k G} {g : History k G} {D V B}
    (p : Derivation .free g D B) (perm : D.Perm V) : Derivation .free g V B := by
  induction p with
  | fo p => exact .fo (.exchange perm p)
  | freshR h p => exact .freshR h (.exchange perm p)
  | reflR t p => exact .reflR t (.exchange perm p)
  | nablaR _ ih => exact .nablaR (ih (perm.map _))
  | cut eq => cases eq

theorem oneLeft {k G} {g : History k G} {D B} (p : Derivation .free g D B) :
    Derivation .free g (.one :: D) B := by
  induction p with
  | fo p => exact .fo (.oneL p)
  | freshR h p => exact .freshR h (.oneL p)
  | reflR t p => exact .reflR t (.oneL p)
  | nablaR _ ih =>
    apply Derivation.nablaR
    simpa only [weakenContext, List.map_cons, weakenFormula, substituteFormula] using ih
  | cut eq => cases eq

theorem conservative {k G} {g : History k G} {D A} (p : Derivation .free g D (.fo A)) :
    FirstOrder.CutFree D A := by
  cases p with
  | fo q => exact q
  | cut eq => cases eq

private theorem restrictFO {k G D} {g : History k G} {d : History k D} (o : History.Insert g d)
    {V A} (p : FirstOrder.CutFree (substituteContext o.embedding.terms V)
      (substituteFormula o.embedding.terms A)) : FirstOrder.CutFree V A := by
  have back := substituteDerivation p o.retract
  rw [Reduction.substituteContextComposition, substituteFormulaComposition, o.sectionLaw,
    substituteFormulaIdentity] at back
  simpa only [substituteContext, show substituteFormula (identitySubstitution G) = id from
    funext substituteFormulaIdentity, List.map_id] using back

private theorem freshEvidence {k G s} {g : History k G} {n : Term G k} {t : Term G s} {D}
    (p : Derivation .free g D (.fresh n t)) : Apart g n t /\ FirstOrder.CutFree D .one := by
  cases p with
  | freshR h q => exact .intro h q
  | cut eq => cases eq

private theorem equalityEvidence {k G s} {g : History k G} {t u : Term G s} {D}
    (p : Derivation .free g D (.equal t u)) : t = u /\ FirstOrder.CutFree D .one := by
  cases p with
  | reflR _ q => exact .intro rfl q
  | cut eq => cases eq

private theorem openRight {k G} {g : History k G} {D B} (p : Derivation .free g D (.nabla B)) :
    Derivation .free (.fresh g) (weakenContext k D) B := by
  cases p with
  | nablaR q => exact q
  | cut eq => cases eq

/-- Discharge a local name absent from both ends. The insertion moves
    underneath each remaining binder, so its index is never confused with
    the name bound by the goal. -/
theorem restrictScope {k G D} {g : History k G} {d : History k D} (o : History.Insert g d)
    (B : Goal k G) {V} (p : Derivation .free d (substituteContext o.embedding.terms V)
      (B.subst o.embedding.terms)) : Derivation .free g V B := by
  induction B generalizing D with
  | fo A => exact .fo (restrictFO o (conservative p))
  | fresh n t =>
    have h := freshEvidence p
    exact .freshR (.restrict o h.1) (restrictFO (A := .one) o h.2)
  | equal t u =>
    have h := equalityEvidence p
    rw [o.termInjective h.1]
    exact .reflR _ (restrictFO (A := .one) o h.2)
  | nabla B ih =>
    apply Derivation.nablaR
    apply ih (.under o)
    simpa only [History.Insert.embedding, History.Map.terms, substituteWeakeningContext] using openRight p

end Prefix
end Lucifer.Nominal
