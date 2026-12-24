import Lucifer.HigherOrder.Quantified.Transport

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity}

/-- An atomic observation may be replaced by a resource formula. Naturality
    ensures that replacement respects ordinary term substitution and binders. -/
structure ObservationSubstitution (S : Signature) (p : Ty S.arity) where
  image : {G : List (Ty S.arity)} -> Linear.Atom S p G -> Formula S p G
  natural : forall {G H} (sigma : Substitution S G H) a,
    image (Linear.substituteAtom sigma a) = substituteFormula sigma (image a)

namespace ObservationSubstitution

def onFormula (theta : ObservationSubstitution S p) {G : List (Ty S.arity)} :
    Formula S p G -> Formula S p G
  | .atom a => theta.image a
  | .one => .one
  | .tensor A B => .tensor (theta.onFormula A) (theta.onFormula B)
  | .lolli A B => .lolli (theta.onFormula A) (theta.onFormula B)
  | .conj A B => .conj (theta.onFormula A) (theta.onFormula B)
  | .plus A B => .plus (theta.onFormula A) (theta.onFormula B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (theta.onFormula A)
  | .all s A => .all s (theta.onFormula A)
  | .ex s A => .ex s (theta.onFormula A)

def onContext (theta : ObservationSubstitution S p) {G : List (Ty S.arity)}
    (V : Context S p G) := V.map theta.onFormula

theorem termSubstitution (theta : ObservationSubstitution S p) {G H}
    (sigma : Substitution S G H) (A : Formula S p G) :
    theta.onFormula (substituteFormula sigma A) = substituteFormula sigma (theta.onFormula A) := by
  induction A generalizing H with
  | atom a => exact theta.natural sigma a
  | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [onFormula, substituteFormula, ih, jh]
  | bang A ih | all s A ih | ex s A ih => simp only [onFormula, substituteFormula, ih]

theorem weakening (theta : ObservationSubstitution S p) {G} (s : Ty S.arity) (A : Formula S p G) :
    theta.onFormula (weakenFormula s A) = weakenFormula s (theta.onFormula A) :=
  theta.termSubstitution (weakeningSubstitution s) A

theorem weakeningContext (theta : ObservationSubstitution S p) {G}
    (s : Ty S.arity) (V : Context S p G) :
    theta.onContext (weakenContext s V) = weakenContext s (theta.onContext V) := by
  induction V with
  | nil => rfl
  | cons A V ih =>
    change theta.onFormula (weakenFormula s A) :: theta.onContext (weakenContext s V) = _
    rw [theta.weakening, ih]
    rfl

theorem instantiation (theta : ObservationSubstitution S p) {G} (s : Ty S.arity)
    (t : Term S G s) (A : Formula S p (s :: G)) :
    theta.onFormula (instantiate s t A) = instantiate s t (theta.onFormula A) :=
  theta.termSubstitution (instantiateSubstitution s t) A

theorem reusable (theta : ObservationSubstitution S p) {G} {V : Context S p G} (h : Reusable V) :
    Reusable (theta.onContext V) := by
  intro A mem
  let .intro B (.intro hb eq) := List.mem_map.mp mem
  subst A
  let .intro C eq := h B hb
  subst B
  exact .intro (theta.onFormula C) rfl

/-- Replacement can increase formula size. It transports rules directly and
    preserves free/full mode; it is not assumed in the proof of cut elimination. -/
theorem derivation (theta : ObservationSubstitution S p) {m G V A}
    (d : Derives (S := S) (p := p) m (G := G) V A) :
    Derives m (theta.onContext V) (theta.onFormula A) := by
  induction d with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map theta.onFormula) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [onContext, List.map_append, onFormula] using Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh =>
    simpa only [onContext, List.map_append, List.map_cons, List.cons_append, onFormula] using Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote h _ ih => exact .promote (theta.reusable h) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => rw [theta.weakeningContext] at ih; exact .allR ih
  | allL _ ih =>
    simp only [onContext, List.map_cons, theta.instantiation] at ih
    exact .allL ih
  | exR _ ih => rw [theta.instantiation] at ih; exact .exR ih
  | exL _ ih =>
    change Derives _ (theta.onFormula _ :: theta.onContext (weakenContext _ _))
      (theta.onFormula (weakenFormula _ _)) at ih
    rw [theta.weakeningContext, theta.weakening] at ih
    exact .exL ih
  | cut eq _ _ ih jh => simpa only [onContext, List.map_append] using Derives.cut eq ih jh

def identity : ObservationSubstitution S p where
  image := Formula.atom
  natural _ _ := rfl

theorem identityFormula {G} (A : Formula S p G) : identity.onFormula A = A := by
  induction A with
  | atom | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [onFormula, ih, jh]
  | bang A ih | all s A ih | ex s A ih => simp only [onFormula, ih]

def compose (theta eta : ObservationSubstitution S p) : ObservationSubstitution S p where
  image a := eta.onFormula (theta.image a)
  natural sigma a := by rw [theta.natural, eta.termSubstitution]

theorem compositionFormula (theta eta : ObservationSubstitution S p) {G} (A : Formula S p G) :
    (theta.compose eta).onFormula A = eta.onFormula (theta.onFormula A) := by
  induction A with
  | atom | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [onFormula, ih, jh]
  | bang A ih | all s A ih | ex s A ih => simp only [onFormula, ih]

/-- Substitute a term for the sole free parameter of an observation template. -/
def parameter {G} (t : Term S G p) : Substitution S [p] G
  | _, .here => t
  | _, .there v => nomatch v

def templateImage (B : Formula S p [p]) {G} : Linear.Atom S p G -> Formula S p G :=
  Quotient.lift (fun t => substituteFormula (parameter t) B) (by
    intro t u h
    apply substituteFormulaCongruence
    intro A v
    cases v with
    | here => exact h
    | there v => cases v)

/-- A finite resource formula with one observation parameter supplies a
    concrete natural replacement; it may contain connectives and quantifiers. -/
def template (B : Formula S p [p]) : ObservationSubstitution S p where
  image := templateImage B
  natural sigma a := by
    induction a using Quotient.inductionOn with
    | _ t =>
      change substituteFormula (parameter (subst sigma t)) B =
        substituteFormula sigma (substituteFormula (parameter t) B)
      rw [substituteFormulaComposition]
      congr 1
      funext A v
      cases v with
      | here => rfl
      | there v => cases v

theorem templateAtom (B : Formula S p [p]) {G} (t : Term S G p) :
    (template B).onFormula (atom t) = substituteFormula (parameter t) B := rfl

/-- Naturality determines every atomic image from the image of one fresh
    observation variable. Thus this API is exactly uniform template replacement. -/
theorem templateRepresentation (theta : ObservationSubstitution S p) {G} (A : Formula S p G) :
    (template (theta.onFormula (atom (Term.var (G := [p]) .here)))).onFormula A =
      theta.onFormula A := by
  induction A with
  | atom a =>
    induction a using Quotient.inductionOn with
    | _ t => exact (theta.natural (parameter t) (Quotient.mk _ (Term.var .here))).symm
  | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [onFormula, ih, jh]
  | bang A ih | all s A ih | ex s A ih => simp only [onFormula, ih]

theorem contextTemplateRepresentation (theta : ObservationSubstitution S p) {G}
    (V : Context S p G) :
    (template (theta.onFormula (atom (Term.var (G := [p]) .here)))).onContext V =
      theta.onContext V := by
  unfold onContext
  apply List.map_congr_left
  intro A _
  exact theta.templateRepresentation A

theorem cutFreeReplacement (theta : ObservationSubstitution S p) {G V A}
    (d : Provable (S := S) (p := p) (G := G) V A) :
    CutFree (theta.onContext V) (theta.onFormula A) := theta.derivation (cutElimination d)

/-- Instantiate a formula schema and then an ordinary term substitution before
    applying a saved theorem. Every replaced linear premise is retained. -/
theorem applyTheoremAt (theta : ObservationSubstitution S p) {G H}
    {V : Context S p G} {D : Context S p H} {A B : Formula S p G}
    (lemma : Provable V (.lolli A B)) (sigma : Substitution S G H)
    (argument : Provable D (substituteFormula sigma (theta.onFormula A))) :
    CutFree (substituteContext sigma (theta.onContext V) ++ D)
      (substituteFormula sigma (theta.onFormula B)) :=
  Quantified.applyTheoremAt (theta.derivation lemma) sigma argument

end ObservationSubstitution
end Lucifer.HigherOrder.Quantified
