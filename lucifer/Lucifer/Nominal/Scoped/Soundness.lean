import Lucifer.Nominal.Scoped.Semantics

namespace Lucifer.Nominal.Scoped
open FirstOrder
variable {N : List Ty}

theorem identitySound {G : List Ty} {hist : History N G} {A : Formula N G} : Valid hist [A] A := by
  intro M env legal r h
  rw [interpContextSingleton] at h
  exact h

theorem exchangeSound {G : List Ty} {hist : History N G} {Gamma Delta : Context N G} {C : Formula N G}
    (perm : Gamma.Perm Delta) (valid : Valid hist Gamma C) : Valid hist Delta C := by
  intro M env legal r h
  apply valid M env legal r
  rw [interpContextPerm M env perm]
  exact h


theorem oneRightSound {G : List Ty} {hist : History N G} : Valid hist ([] : Context N G) Formula.one := by
  intro M env legal r h
  exact h

theorem oneLeftSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {C : Formula N G}
    (valid : Valid hist Gamma C) : Valid hist (Formula.one :: Gamma) C := by
  intro M env legal r h
  have hstable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  change M.resources.pcm.star M.resources.discard (interpContext M Gamma env) r at h
  have hr : interpContext M Gamma env r := by
    have eq := M.resources.discardStar hstable
    rw [eq] at h
    exact h
  exact valid M env legal r hr


theorem allRightSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)}
    (premise : Valid (.ordinary s hist) (weakenContext s Gamma) A) :
    Valid hist Gamma (Formula.all s A) := by
  intro M env legal r h
  intro value
  have hctx := congrArg (fun P => P r) (weakenContextInterp M Gamma env s value)
  apply premise M (extendEnvironment s value env) legal r
  rw [hctx]
  exact h


theorem allLeftSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)}
    {t : Term G s} {C : Formula N G} (premise : Valid hist (instantiate s t A :: Gamma) C) :
    Valid hist (Formula.all s A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (interp M (Formula.all s A) env) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have body := ha (evaluate t env)
  have instEq := congrArg (fun P => P x) (interpInstantiate M s t A env)
  have inst := instEq.mpr body
  apply premise M env legal r
  change M.resources.pcm.star (interp M (instantiate s t A) env) (interpContext M Gamma env) r
  exact M.resources.pcm.starIntro join inst hg

theorem exRightSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {s : Ty}
    {A : Formula N (s :: G)} {t : Term G s}
    (premise : Valid hist Gamma (instantiate s t A)) : Valid hist Gamma (Formula.ex s A) := by
  intro M env legal r h
  refine Exists.intro (evaluate t env) ?_
  have eq := interpInstantiate M s t A env
  exact (congrArg (fun P => P r) eq).mp (premise M env legal r h)


theorem exLeftSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {s : Ty}
    {A : Formula N (s :: G)} {C : Formula N G}
    (premise : Valid (.ordinary s hist)
      (instantiate s (Term.var (Fin.mk 0 (by simp)) rfl) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C)) :
    Valid hist (Formula.ex s A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (interp M (Formula.ex s A) env) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hex hgamma
  cases hex with
  | intro value hbody =>
    let envFresh := extendEnvironment s value env
    have weakA := weakenFormulaInterp M A envFresh s value
    have premiseA : interp M
        (instantiate s (Term.var (Fin.mk 0 (by simp)) rfl) (weakenFormula s A)) envFresh x := by
      rw [interpInstantiate]
      change interp M (weakenFormula s A)
        (extendEnvironment s (evaluate (Term.var (Fin.mk 0 (by simp)) rfl) envFresh) envFresh) x
      rw [show evaluate (Term.var (Fin.mk 0 (by simp)) rfl) envFresh = value by rfl]
      rw [weakA]
      exact hbody
    have premiseGamma := congrArg (fun P => P y) (weakenContextInterp M Gamma env s value)
    have premiseC := premise M envFresh legal r
      (M.resources.pcm.starIntro join premiseA (premiseGamma.mpr hgamma))
    exact (congrArg (fun P => P r) (weakenFormulaInterp M C env s value)).mp premiseC


theorem tensorRightSound {G : List Ty} {hist : History N G} {Gamma Delta : Context N G} {A B : Formula N G}
    (left : Valid hist Gamma A) (right : Valid hist Delta B) :
    Valid hist (Gamma ++ Delta) (Formula.tensor A B) := by
  intro M env legal r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  exact M.resources.pcm.starIntro join (left M env legal x hx) (right M env legal y hy)

theorem cutSound {G : List Ty} {hist : History N G} {Gamma Delta : Context N G} {A C : Formula N G}
    (producer : Valid hist Gamma A) (consumer : Valid hist (A :: Delta) C) :
    Valid hist (Gamma ++ Delta) C := by
  intro M env legal r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  have ha := producer M env legal x hx
  have hconsumer : interpContext M (A :: Delta) env r := by
    change M.resources.pcm.star (interp M A env) (interpContext M Delta env) r
    exact M.resources.pcm.starIntro join ha hy
  exact consumer M env legal r hconsumer


theorem promoteSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A : Formula N G}
    (reusable : Reusable Gamma) (premise : Valid hist Gamma A) :
    Valid hist Gamma (Formula.bang A) := by
  intro M env legal r h
  exact M.resources.bangGreatest (interpContextPersistent M Gamma env reusable)
    (fun x hx => premise M env legal x hx) r h


theorem derelictSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A C : Formula N G}
    (premise : Valid hist (A :: Gamma) C) : Valid hist (Formula.bang A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  exact premise M env legal r (M.resources.pcm.starIntro join (M.resources.derelict ha) hg)

theorem weakenSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A C : Formula N G}
    (premise : Valid hist Gamma C) : Valid hist (Formula.bang A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have discardX := (M.resources.bangPersistent _).drop ha
  have stable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  exact premise M env legal r (stable join discardX hg)


theorem withRightSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A B : Formula N G}
    (left : Valid hist Gamma A) (right : Valid hist Gamma B) : Valid hist Gamma (Formula.conj A B) := by
  intro M env legal r h
  exact And.intro (left M env legal r h) (right M env legal r h)

theorem withLeftOneSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A B C : Formula N G}
    (premise : Valid hist (A :: Gamma) C) : Valid hist (Formula.conj A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env legal r (M.resources.pcm.starIntro join hab.1 hg)

theorem withLeftTwoSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A B C : Formula N G}
    (premise : Valid hist (B :: Gamma) C) : Valid hist (Formula.conj A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env legal r (M.resources.pcm.starIntro join hab.2 hg)

theorem plusRightOneSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A B : Formula N G}
    (premise : Valid hist Gamma A) : Valid hist Gamma (Formula.plus A B) := by
  intro M env legal r h
  exact Or.inl (premise M env legal r h)

theorem plusRightTwoSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A B : Formula N G}
    (premise : Valid hist Gamma B) : Valid hist Gamma (Formula.plus A B) := by
  intro M env legal r h
  exact Or.inr (premise M env legal r h)

theorem plusLeftSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A B C : Formula N G}
    (left : Valid hist (A :: Gamma) C) (right : Valid hist (B :: Gamma) C) :
    Valid hist (Formula.plus A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun q => Or (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  cases hab with
  | inl ha => exact left M env legal r (M.resources.pcm.starIntro join ha hg)
  | inr hb => exact right M env legal r (M.resources.pcm.starIntro join hb hg)

theorem topRightSound {G : List Ty} {hist : History N G} {Gamma : Context N G} : Valid hist Gamma Formula.top := by
  intro M env legal r h
  trivial

theorem zeroLeftSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {C : Formula N G} :
    Valid hist (Formula.zero :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun _ => False) (interpContext M Gamma env) r at h
  exact M.resources.pcm.starCases h (fun _ _ _ hz _ => hz.elim)


theorem tensorLeftSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A B C : Formula N G}
    (premise : Valid hist (A :: B :: Gamma) C) :
    Valid hist (Formula.tensor A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.pcm.star (interp M A env) (interp M B env))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro ab rest joinOuter hab hrest
  apply M.resources.pcm.starCases hab
  intro a b joinInner ha hb
  cases M.resources.pcm.reassoc joinInner joinOuter with
  | intro brest hjoins =>
    cases hjoins with
    | intro joinBR joinA =>
      apply premise M env legal r
      change M.resources.pcm.star (interp M A env)
        (M.resources.pcm.star (interp M B env) (interpContext M Gamma env)) r
      exact M.resources.pcm.starIntro joinA ha (M.resources.pcm.starIntro joinBR hb hrest)

theorem lolliRightSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A B : Formula N G}
    (premise : Valid hist (A :: Gamma) B) : Valid hist Gamma (Formula.lolli A B) := by
  intro M env legal r h x result join hx
  have combined := M.resources.pcm.starIntro join hx h
  have body := premise M env legal result combined
  exact body


theorem lolliLeftSound {G : List Ty} {hist : History N G} {Gamma Delta : Context N G} {A B C : Formula N G}
    (produce : Valid hist Gamma A) (consume : Valid hist (B :: Delta) C) :
    Valid hist (Formula.lolli A B :: Gamma ++ Delta) C := by
  intro M env legal r h
  rw [interpContextAppend] at h
  simp only [interpContext] at h
  change M.resources.pcm.star
    (M.resources.pcm.star (M.resources.pcm.wand (interp M A env) (interp M B env))
      (interpContext M Gamma env)) (interpContext M Delta env) r at h
  apply M.resources.pcm.starCases h
  intro fgdelta d joinOuter hfgdelta hdelta
  apply M.resources.pcm.starCases hfgdelta
  intro f g joinFG hfun hgamma
  have ha := produce M env legal g hgamma
  have hb := hfun g fgdelta (M.resources.pcm.comm joinFG) ha
  have hconsume : interpContext M (B :: Delta) env r := by
    change M.resources.pcm.star (interp M B env) (interpContext M Delta env) r
    exact M.resources.pcm.starIntro joinOuter hb hdelta
  exact consume M env legal r hconsume


theorem contractSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {A C : Formula N G}
    (premise : Valid hist (Formula.bang A :: Formula.bang A :: Gamma) C) :
    Valid hist (Formula.bang A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.bang (interp M A env))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y joinOuter hBang hGamma
  apply M.resources.pcm.starCases ((M.resources.bangPersistent _).copy hBang)
  intro x1 x2 joinCopy h1 h2
  cases M.resources.pcm.reassoc joinCopy joinOuter with
  | intro x2y hjoins =>
    cases hjoins with
    | intro join2y join1 =>
      apply premise M env legal r
      change M.resources.pcm.star (M.resources.bang (interp M A env))
        (M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env)) r
      exact M.resources.pcm.starIntro join1 h1 (M.resources.pcm.starIntro join2y h2 hGamma)


theorem nablaRightSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {s : Ty}
    {allowed : List.Mem s N} {A : Formula N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (weakenContext s Gamma) A) : Valid hist Gamma (.nabla s allowed A) := by
  intro M env legal r h
  let .intro E he := History.cofiniteLegal M allowed legal
  refine .intro E (fun a fresh => ?_)
  apply premise M (extendEnvironment s ((M.domains s allowed).atom a) env) (he a fresh) r
  rw [weakenContextInterp]
  exact h

theorem nablaLeftSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {s : Ty}
    {allowed : List.Mem s N} {A : Formula N (s :: G)} {C : Formula N G}
    (premise : Valid (.fresh s allowed hist) (A :: weakenContext s Gamma) (weakenFormula s C)) :
    Valid hist (.nabla s allowed A :: Gamma) C := by
  intro M env legal r h
  apply M.resources.pcm.starCases h
  intro x y j ha hg
  let .intro E he := ha
  let .intro F hf := History.cofiniteLegal M allowed legal
  let .intro a fresh := existsFresh (E ++ F)
  have both := outsideAppend.mp fresh
  have body := premise M (extendEnvironment s ((M.domains s allowed).atom a) env) (hf a both.2) r
  rw [weakenFormulaInterp] at body
  apply body
  apply M.resources.pcm.starIntro j (he a both.1)
  rw [weakenContextInterp]
  exact hg

theorem genericSound {G : List Ty} {hist : History N G} {Gamma : Context N G} {s : Ty}
    {allowed : List.Mem s N} {A B : Formula N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (A :: weakenContext s Gamma) B) :
    Valid hist (.nabla s allowed A :: Gamma) (.nabla s allowed B) := by
  intro M env legal r h
  apply M.resources.pcm.starCases h
  intro x y j ha hg
  let .intro E he := ha
  let .intro F hf := History.cofiniteLegal M allowed legal
  refine .intro (E ++ F) (fun a fresh => ?_)
  have both := outsideAppend.mp fresh
  apply premise M (extendEnvironment s ((M.domains s allowed).atom a) env) (hf a both.2) r
  apply M.resources.pcm.starIntro j (he a both.1)
  rw [weakenContextInterp]
  exact hg

theorem freshRightSound {G : List Ty} {hist : History N G} {s t} {allowed : List.Mem s N}
    {name : Term G s} {value : Term G t} {Gamma : Context N G}
    (evidence : Apart hist allowed name value) (premise : Valid hist Gamma .one) :
    Valid hist Gamma (.fresh s allowed name value) := by
  intro M env legal r input
  exact .intro (premise M env legal r input) (evidence.sound M env legal)

theorem equalRightSound {G : List Ty} {hist : History N G} {s} (term : Term G s)
    {Gamma : Context N G} (premise : Valid hist Gamma .one) : Valid hist Gamma (.equal term term) := by
  intro M env legal r input
  exact .intro (premise M env legal r input) rfl

theorem freshLeftSound {G : List Ty} {hist : History N G} {s t} {allowed : List.Mem s N}
    {name : Term G s} {value : Term G t} {Gamma : Context N G} {C : Formula N G}
    (premise : Valid hist Gamma C) : Valid hist (.fresh s allowed name value :: Gamma) C := by
  intro M env legal r input
  apply M.resources.pcm.starCases input
  intro x y split test ctx
  exact premise M env legal r (interpContextStable M Gamma env split test.1 ctx)

theorem equalLeftSound {G : List Ty} {hist : History N G} {s} {t u : Term G s}
    {Gamma : Context N G} {C : Formula N G} (premise : Valid hist Gamma C) :
    Valid hist (.equal t u :: Gamma) C := by
  intro M env legal r input
  apply M.resources.pcm.starCases input
  intro x y split test ctx
  exact premise M env legal r (interpContextStable M Gamma env split test.1 ctx)

/-- A common name is chosen only after fixing all splits in the context.
    The finite union of exceptional sets retains every resource occurrence. -/
theorem contextCofinite {G : List Ty} (M : Model N) (s : Ty)
    (allowed : List.Mem s N) (bodies : Context N (s :: G))
    (env : Environment M.base G) {r}
    (input : interpContext M (bodies.map (Formula.nabla s allowed)) env r) :
    Cofinite (fun a => interpContext M bodies
      (extendEnvironment s ((M.domains s allowed).atom a) env) r) := by
  induction bodies generalizing r with
  | nil => exact .intro [] (fun _ _ => input)
  | cons A bodies ih =>
    apply M.resources.pcm.starCases input
    intro x y split ha tail
    let .intro E he := ha
    let .intro F hf := ih tail
    refine .intro (E ++ F) (fun a fresh => ?_)
    have both := outsideAppend.mp fresh
    exact M.resources.pcm.starIntro split (he a both.1) (hf a both.2)

theorem blockRightSound {G : List Ty} {hist : History N G} {s : Ty} {allowed : List.Mem s N}
    {bodies : Context N (s :: G)} {Gamma : Context N G}
    {B : Formula N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (bodies ++ weakenContext s Gamma) B) :
    Valid hist (bodies.map (Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B) := by
  intro M env legal r input
  rw [interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M s allowed bodies env hb
  let .intro F hf := History.cofiniteLegal M allowed legal
  refine .intro (E ++ F) (fun a fresh => ?_)
  have both := outsideAppend.mp fresh
  apply premise M (extendEnvironment s ((M.domains s allowed).atom a) env) (hf a both.2) r
  rw [interpContextAppend, weakenContextInterp]
  exact M.resources.pcm.starIntro split (he a both.1) hg

theorem blockLeftSound {G : List Ty} {hist : History N G} {s : Ty} {allowed : List.Mem s N}
    {bodies : Context N (s :: G)} {Gamma : Context N G}
    {C : Formula N G}
    (premise : Valid (.fresh s allowed hist) (bodies ++ weakenContext s Gamma) (weakenFormula s C)) :
    Valid hist (bodies.map (Formula.nabla s allowed) ++ Gamma) C := by
  intro M env legal r input
  rw [interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M s allowed bodies env hb
  let .intro F hf := History.cofiniteLegal M allowed legal
  let .intro a fresh := existsFresh (E ++ F)
  have both := outsideAppend.mp fresh
  have body := premise M (extendEnvironment s ((M.domains s allowed).atom a) env) (hf a both.2) r
  rw [weakenFormulaInterp] at body
  apply body
  rw [interpContextAppend, weakenContextInterp]
  exact M.resources.pcm.starIntro split (he a both.1) hg

theorem soundness {m : Mode} {G : List Ty} {hist : History N G} {Gamma : Context N G} {C : Formula N G}
    (d : Derives m hist Gamma C) : Valid hist Gamma C := by
  induction d with
  | id => exact identitySound
  | exchange perm _ ih => exact exchangeSound perm ih
  | oneR => exact oneRightSound
  | oneL _ ih => exact oneLeftSound ih
  | tensorR _ _ ih1 ih2 => exact tensorRightSound ih1 ih2
  | tensorL _ ih => exact tensorLeftSound ih
  | lolliR _ ih => exact lolliRightSound ih
  | lolliL _ _ ih1 ih2 => exact lolliLeftSound ih1 ih2
  | withR _ _ ih1 ih2 => exact withRightSound ih1 ih2
  | withL1 _ ih => exact withLeftOneSound ih
  | withL2 _ ih => exact withLeftTwoSound ih
  | plusR1 _ ih => exact plusRightOneSound ih
  | plusR2 _ ih => exact plusRightTwoSound ih
  | plusL _ _ ih1 ih2 => exact plusLeftSound ih1 ih2
  | topR => exact topRightSound
  | zeroL => exact zeroLeftSound
  | promote reusable _ ih => exact promoteSound reusable ih
  | derelict _ ih => exact derelictSound ih
  | weaken _ ih => exact weakenSound ih
  | contract _ ih => exact contractSound ih
  | allR _ ih => exact allRightSound ih
  | allL _ ih => exact allLeftSound ih
  | exR _ ih => exact exRightSound ih
  | exL _ ih => exact exLeftSound ih
  | nablaR _ ih => exact nablaRightSound ih
  | nablaL _ ih => exact nablaLeftSound ih
  | generic _ ih => exact genericSound ih
  | freshR evidence _ ih => exact freshRightSound evidence ih
  | equalR term _ ih => exact equalRightSound term ih
  | freshL _ ih => exact freshLeftSound ih
  | equalL _ ih => exact equalLeftSound ih
  | blockR _ ih => exact blockRightSound ih
  | blockL _ ih => exact blockLeftSound ih
  | cut _ _ _ ih1 ih2 => exact cutSound ih1 ih2

end Lucifer.Nominal.Scoped
