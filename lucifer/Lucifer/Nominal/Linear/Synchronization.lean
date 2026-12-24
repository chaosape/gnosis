import Lucifer.Nominal.Linear.Countermodels

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

/-- Cofinite truth synchronizes finitely many assumptions after their resource
    split has been fixed. This is the sound direction of tensor interchange. -/
theorem synchronizationValid {G : List Ty} (s : Ty) (allowed : List.Mem s N)
    (A B : Formula N (s :: G)) :
    Valid [.nabla s allowed A, .nabla s allowed B] (.nabla s allowed (.tensor A B)) := by
  intro M env r input
  change M.resources.pcm.star (interp M (.nabla s allowed A) env)
    (interpContext M [.nabla s allowed B] env) r at input
  rw [interpContextSingleton] at input
  apply M.resources.pcm.starCases input
  intro x y join ha hb
  let .intro E he := ha
  let .intro F hf := hb
  refine .intro (E ++ F) (fun a fresh => ?_)
  have both := outsideAppend.mp fresh
  exact M.resources.pcm.starIntro join (he a both.1) (hf a both.2)

/-- An alternative syntactic erasure interprets each generic binder as an
    existential. It diagnoses a missing synchronization principle in the
    present single-assumption generic rules; it is not nominal semantics. -/
def eraseExists {G : List Ty} : Formula N G -> FirstOrder.Formula G
  | .atom p args => .atom p args
  | .one => .one
  | .tensor A B => .tensor (eraseExists A) (eraseExists B)
  | .lolli A B => .lolli (eraseExists A) (eraseExists B)
  | .conj A B => .conj (eraseExists A) (eraseExists B)
  | .plus A B => .plus (eraseExists A) (eraseExists B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (eraseExists A)
  | .all s A => .all s (eraseExists A)
  | .ex s A | .nabla s _ A => .ex s (eraseExists A)

theorem eraseExistsSubstitution {G H} (sigma : Substitution G H) (A : Formula N G) :
    eraseExists (substituteFormula sigma A) = FirstOrder.substituteFormula sigma (eraseExists A) := by
  induction A generalizing H <;> simp_all only [substituteFormula, eraseExists, FirstOrder.substituteFormula]

theorem eraseExistsWeaken {G} (s : Ty) (A : Formula N G) :
    eraseExists (weakenFormula s A) = FirstOrder.weakenFormula s (eraseExists A) := eraseExistsSubstitution _ _

theorem eraseExistsInstantiate {G} (s : Ty) (t : Term G s) (A : Formula N (s :: G)) :
    eraseExists (instantiate s t A) = FirstOrder.instantiate s t (eraseExists A) := eraseExistsSubstitution _ _

theorem eraseExistsWeakenContext {G} (s : Ty) (Gamma : Context N G) :
    (weakenContext s Gamma).map eraseExists = FirstOrder.weakenContext s (Gamma.map eraseExists) := by
  simp only [weakenContext, FirstOrder.weakenContext, List.map_map]
  exact List.map_congr_left (fun A _ => eraseExistsWeaken s A)

theorem eraseExistsReusable {G} {Gamma : Context N G} (h : Reusable Gamma) :
    FirstOrder.Reusable (Gamma.map eraseExists) := by
  intro A mem
  let .intro B (.intro member same) := List.mem_map.mp mem
  subst A
  let .intro C eq := h B member
  subst B
  exact .intro (eraseExists C) rfl

private theorem openRaised {G : List Ty} (s : Ty) (A : FirstOrder.Formula (s :: G)) :
    FirstOrder.instantiate s (freshTerm s)
      (FirstOrder.substituteFormula (liftSubstitution s (weakeningSubstitution s)) A) = A := by
  unfold FirstOrder.instantiate
  rw [FirstOrder.substituteFormulaComposition]
  have ident : composeSubstitution (liftSubstitution s (weakeningSubstitution s))
      (instantiateSubstitution s (freshTerm s)) = identitySubstitution (s :: G) := by
    funext ty i typed
    cases i using Fin.cases with
    | zero => cases typed; rfl
    | succ i =>
      change substitute (instantiateSubstitution s (freshTerm s))
        (weaken s (Term.var (context := s :: G) i.succ typed)) = Term.var (context := s :: G) i.succ typed
      exact instantiateWeakenTerm s (freshTerm s) (Term.var (context := s :: G) i.succ typed)
  rw [ident, FirstOrder.substituteFormulaIdentity]

theorem eraseExistsDerivation {G m} {Gamma : Context N G} {C : Formula N G}
    (proof : Derives m Gamma C) : FirstOrder.Derives m (Gamma.map eraseExists) (eraseExists C) := by
  induction proof with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map eraseExists) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [List.map_append, eraseExists] using FirstOrder.Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, eraseExists] using FirstOrder.Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (eraseExistsReusable reusable) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR (by simpa only [eraseExistsWeakenContext] using ih)
  | allL _ ih => exact .allL (by simpa only [List.map_cons, eraseExistsInstantiate, eraseExistsWeaken] using ih)
  | exR _ ih => exact .exR (by simpa only [eraseExistsInstantiate, eraseExistsWeaken] using ih)
  | exL _ ih => exact .exL (by simpa only [List.map_cons, eraseExistsWeakenContext, eraseExistsInstantiate, eraseExistsWeaken] using ih)
  | cut eq _ _ ih jh => simpa only [List.map_append] using FirstOrder.Derives.cut eq ih jh
  | @nablaR G Gamma s allowed A _ ih =>
    apply FirstOrder.Derives.exR (t := defaultTerm s)
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (defaultTerm s))
    simpa only [eraseExistsWeakenContext, FirstOrder.instantiateWeakenContext, FirstOrder.instantiate] using inst
  | @nablaL G Gamma s allowed A C _ ih =>
    apply FirstOrder.Derives.exL
    simpa only [List.map_cons, eraseExistsWeakenContext, eraseExistsWeaken,
      FirstOrder.instantiate, FirstOrder.instantiateWeakenFormula] using ih
  | @generic G Gamma s allowed A B _ ih =>
    apply FirstOrder.Derives.exL
    apply FirstOrder.Derives.exR (t := freshTerm s)
    change FirstOrder.Derives m
      (FirstOrder.instantiate s (freshTerm s) (FirstOrder.weakenFormula s (eraseExists A)) ::
        FirstOrder.weakenContext s (Gamma.map eraseExists))
      (FirstOrder.instantiate s (freshTerm s)
        (FirstOrder.substituteFormula (liftSubstitution s (weakeningSubstitution s)) (eraseExists B)))
    rw [FirstOrder.instantiate, FirstOrder.instantiateWeakenFormula]
    rw [openRaised]
    simpa only [List.map_cons, eraseExistsWeakenContext] using ih

/-- The single-assumption rules cannot synchronize two generic resources,
    even with cut. Existential erasure would require two distinct singleton
    bags to be the double of one singleton. -/
theorem noSynchronization (s : Ty) (allowed : List.Mem s N) :
    let A : Formula N [s] := namedToken s (freshTerm s)
    Not (Provable [.nabla s allowed A, .nabla s allowed A] (.nabla s allowed (.tensor A A))) := by
  intro A proof
  have old := eraseExistsDerivation proof
  let M := NameModel.model
  let r := Bag.add (Bag.single 0) (Bag.single 1)
  have input : FirstOrder.interpContext M
      ([.nabla s allowed A, .nabla s allowed A].map eraseExists) (fun i => nomatch i) r := by
    change M.resources.pcm.star (FirstOrder.interp M (.ex s (eraseExists A)) (fun i => nomatch i))
      (FirstOrder.interpContext M [.ex s (eraseExists A)] (fun i => nomatch i)) r
    rw [FirstOrder.interpContextSingleton]
    exact M.resources.pcm.starIntro rfl (.intro (0 : Name) rfl) (.intro (1 : Name) rfl)
  have output := FirstOrder.soundness old M (fun i => nomatch i) r input
  let .intro a (.intro x (.intro y (.intro join (.intro hx hy)))) := output
  change x = Bag.single a at hx
  change y = Bag.single a at hy
  subst x
  subst y
  have counts := congrArg (fun b : Bag => b.count 0) join
  change (Bag.add (Bag.single a) (Bag.single a)).count 0 = r.count 0 at counts
  by_cases same : a = (0 : Name)
  . simp [r, Bag.add, Bag.single, same] at counts
  . have reversed : Not ((0 : Name) = a) := fun h => same h.symm
    simp [r, Bag.add, Bag.single, reversed] at counts

/-- This core is sound and admits cut elimination, but is not yet complete
    for its cofinite model class. The missing direction is finite common-name
    synchronization, not the invalid reverse tensor interchange. -/
theorem cofiniteIncomplete (s : Ty) (allowed : List.Mem s N) :
    Exists fun Gamma : Context N [] => Exists fun C : Formula N [] =>
      Valid Gamma C /\ Not (Provable Gamma C) := by
  let A : Formula N [s] := namedToken s (freshTerm s)
  exact .intro [.nabla s allowed A, .nabla s allowed A]
    (.intro (.nabla s allowed (.tensor A A))
      (.intro (synchronizationValid s allowed A A) (noSynchronization s allowed)))

end Lucifer.Nominal.Linear
