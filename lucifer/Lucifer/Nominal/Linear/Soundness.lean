import Lucifer.Nominal.Linear.Semantics

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem identitySound {G : List Ty} {A : Formula N G} : Valid [A] A := by
  intro M env r h
  rw [interpContextSingleton] at h
  exact h

theorem exchangeSound {G : List Ty} {Gamma Delta : Context N G} {C : Formula N G}
    (perm : Gamma.Perm Delta) (valid : Valid Gamma C) : Valid Delta C := by
  intro M env r h
  apply valid M env r
  rw [interpContextPerm M env perm]
  exact h

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem oneRightSound {G : List Ty} : Valid ([] : Context N G) Formula.one := by
  intro M env r h
  exact h

theorem oneLeftSound {G : List Ty} {Gamma : Context N G} {C : Formula N G}
    (valid : Valid Gamma C) : Valid (Formula.one :: Gamma) C := by
  intro M env r h
  have hstable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  change M.resources.pcm.star M.resources.discard (interpContext M Gamma env) r at h
  have hr : interpContext M Gamma env r := by
    have eq := M.resources.discardStar hstable
    rw [eq] at h
    exact h
  exact valid M env r hr

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem allRightSound {G : List Ty} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)}
    (premise : Valid (weakenContext s Gamma) A) :
    Valid Gamma (Formula.all s A) := by
  intro M env r h
  intro value
  have hctx := congrArg (fun P => P r) (weakenContextInterp M Gamma env s value)
  apply premise M (extendEnvironment s value env) r
  rw [hctx]
  exact h

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem allLeftSound {G : List Ty} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)}
    {t : Term G s} {C : Formula N G} (premise : Valid (instantiate s t A :: Gamma) C) :
    Valid (Formula.all s A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (interp M (Formula.all s A) env) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have body := ha (evaluate t env)
  have instEq := congrArg (fun P => P x) (interpInstantiate M s t A env)
  have inst := instEq.mpr body
  apply premise M env r
  change M.resources.pcm.star (interp M (instantiate s t A) env) (interpContext M Gamma env) r
  exact M.resources.pcm.starIntro join inst hg

theorem exRightSound {G : List Ty} {Gamma : Context N G} {s : Ty}
    {A : Formula N (s :: G)} {t : Term G s}
    (premise : Valid Gamma (instantiate s t A)) : Valid Gamma (Formula.ex s A) := by
  intro M env r h
  refine Exists.intro (evaluate t env) ?_
  have eq := interpInstantiate M s t A env
  exact (congrArg (fun P => P r) eq).mp (premise M env r h)

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem exLeftSound {G : List Ty} {Gamma : Context N G} {s : Ty}
    {A : Formula N (s :: G)} {C : Formula N G}
    (premise : Valid
      (instantiate s (Term.var (Fin.mk 0 (by simp)) rfl) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C)) :
    Valid (Formula.ex s A :: Gamma) C := by
  intro M env r h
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
    have premiseC := premise M envFresh r
      (M.resources.pcm.starIntro join premiseA (premiseGamma.mpr hgamma))
    exact (congrArg (fun P => P r) (weakenFormulaInterp M C env s value)).mp premiseC

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem tensorRightSound {G : List Ty} {Gamma Delta : Context N G} {A B : Formula N G}
    (left : Valid Gamma A) (right : Valid Delta B) :
    Valid (Gamma ++ Delta) (Formula.tensor A B) := by
  intro M env r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  exact M.resources.pcm.starIntro join (left M env x hx) (right M env y hy)

theorem cutSound {G : List Ty} {Gamma Delta : Context N G} {A C : Formula N G}
    (producer : Valid Gamma A) (consumer : Valid (A :: Delta) C) :
    Valid (Gamma ++ Delta) C := by
  intro M env r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  have ha := producer M env x hx
  have hconsumer : interpContext M (A :: Delta) env r := by
    change M.resources.pcm.star (interp M A env) (interpContext M Delta env) r
    exact M.resources.pcm.starIntro join ha hy
  exact consumer M env r hconsumer

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem promoteSound {G : List Ty} {Gamma : Context N G} {A : Formula N G}
    (reusable : Reusable Gamma) (premise : Valid Gamma A) :
    Valid Gamma (Formula.bang A) := by
  intro M env r h
  exact M.resources.bangGreatest (interpContextPersistent M Gamma env reusable)
    (fun x hx => premise M env x hx) r h

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem derelictSound {G : List Ty} {Gamma : Context N G} {A C : Formula N G}
    (premise : Valid (A :: Gamma) C) : Valid (Formula.bang A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  exact premise M env r (M.resources.pcm.starIntro join (M.resources.derelict ha) hg)

theorem weakenSound {G : List Ty} {Gamma : Context N G} {A C : Formula N G}
    (premise : Valid Gamma C) : Valid (Formula.bang A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have discardX := (M.resources.bangPersistent _).drop ha
  have stable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  exact premise M env r (stable join discardX hg)

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem withRightSound {G : List Ty} {Gamma : Context N G} {A B : Formula N G}
    (left : Valid Gamma A) (right : Valid Gamma B) : Valid Gamma (Formula.conj A B) := by
  intro M env r h
  exact And.intro (left M env r h) (right M env r h)

theorem withLeftOneSound {G : List Ty} {Gamma : Context N G} {A B C : Formula N G}
    (premise : Valid (A :: Gamma) C) : Valid (Formula.conj A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env r (M.resources.pcm.starIntro join hab.1 hg)

theorem withLeftTwoSound {G : List Ty} {Gamma : Context N G} {A B C : Formula N G}
    (premise : Valid (B :: Gamma) C) : Valid (Formula.conj A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env r (M.resources.pcm.starIntro join hab.2 hg)

theorem plusRightOneSound {G : List Ty} {Gamma : Context N G} {A B : Formula N G}
    (premise : Valid Gamma A) : Valid Gamma (Formula.plus A B) := by
  intro M env r h
  exact Or.inl (premise M env r h)

theorem plusRightTwoSound {G : List Ty} {Gamma : Context N G} {A B : Formula N G}
    (premise : Valid Gamma B) : Valid Gamma (Formula.plus A B) := by
  intro M env r h
  exact Or.inr (premise M env r h)

theorem plusLeftSound {G : List Ty} {Gamma : Context N G} {A B C : Formula N G}
    (left : Valid (A :: Gamma) C) (right : Valid (B :: Gamma) C) :
    Valid (Formula.plus A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => Or (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  cases hab with
  | inl ha => exact left M env r (M.resources.pcm.starIntro join ha hg)
  | inr hb => exact right M env r (M.resources.pcm.starIntro join hb hg)

theorem topRightSound {G : List Ty} {Gamma : Context N G} : Valid Gamma Formula.top := by
  intro M env r h
  trivial

theorem zeroLeftSound {G : List Ty} {Gamma : Context N G} {C : Formula N G} :
    Valid (Formula.zero :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun _ => False) (interpContext M Gamma env) r at h
  exact M.resources.pcm.starCases h (fun _ _ _ hz _ => hz.elim)

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem tensorLeftSound {G : List Ty} {Gamma : Context N G} {A B C : Formula N G}
    (premise : Valid (A :: B :: Gamma) C) :
    Valid (Formula.tensor A B :: Gamma) C := by
  intro M env r h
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
      apply premise M env r
      change M.resources.pcm.star (interp M A env)
        (M.resources.pcm.star (interp M B env) (interpContext M Gamma env)) r
      exact M.resources.pcm.starIntro joinA ha (M.resources.pcm.starIntro joinBR hb hrest)

theorem lolliRightSound {G : List Ty} {Gamma : Context N G} {A B : Formula N G}
    (premise : Valid (A :: Gamma) B) : Valid Gamma (Formula.lolli A B) := by
  intro M env r h x result join hx
  have combined := M.resources.pcm.starIntro join hx h
  have body := premise M env result combined
  exact body

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem lolliLeftSound {G : List Ty} {Gamma Delta : Context N G} {A B C : Formula N G}
    (produce : Valid Gamma A) (consume : Valid (B :: Delta) C) :
    Valid (Formula.lolli A B :: Gamma ++ Delta) C := by
  intro M env r h
  rw [interpContextAppend] at h
  simp only [interpContext] at h
  change M.resources.pcm.star
    (M.resources.pcm.star (M.resources.pcm.wand (interp M A env) (interp M B env))
      (interpContext M Gamma env)) (interpContext M Delta env) r at h
  apply M.resources.pcm.starCases h
  intro fgdelta d joinOuter hfgdelta hdelta
  apply M.resources.pcm.starCases hfgdelta
  intro f g joinFG hfun hgamma
  have ha := produce M env g hgamma
  have hb := hfun g fgdelta (M.resources.pcm.comm joinFG) ha
  have hconsume : interpContext M (B :: Delta) env r := by
    change M.resources.pcm.star (interp M B env) (interpContext M Delta env) r
    exact M.resources.pcm.starIntro joinOuter hb hdelta
  exact consume M env r hconsume

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem contractSound {G : List Ty} {Gamma : Context N G} {A C : Formula N G}
    (premise : Valid (Formula.bang A :: Formula.bang A :: Gamma) C) :
    Valid (Formula.bang A :: Gamma) C := by
  intro M env r h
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
      apply premise M env r
      change M.resources.pcm.star (M.resources.bang (interp M A env))
        (M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env)) r
      exact M.resources.pcm.starIntro join1 h1 (M.resources.pcm.starIntro join2y h2 hGamma)

end Lucifer.Nominal.Linear

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

theorem nablaRightSound {G : List Ty} {Gamma : Context N G} {s : Ty}
    {allowed : List.Mem s N} {A : Formula N (s :: G)}
    (premise : Valid (weakenContext s Gamma) A) : Valid Gamma (.nabla s allowed A) := by
  intro M env r h
  refine .intro [] (fun a _ => ?_)
  apply premise M (extendEnvironment s ((M.domains s allowed).atom a) env) r
  rw [weakenContextInterp]
  exact h

theorem nablaLeftSound {G : List Ty} {Gamma : Context N G} {s : Ty}
    {allowed : List.Mem s N} {A : Formula N (s :: G)} {C : Formula N G}
    (premise : Valid (A :: weakenContext s Gamma) (weakenFormula s C)) :
    Valid (.nabla s allowed A :: Gamma) C := by
  intro M env r h
  apply M.resources.pcm.starCases h
  intro x y j ha hg
  let .intro E he := ha
  let .intro a fresh := existsFresh E
  have body := premise M (extendEnvironment s ((M.domains s allowed).atom a) env) r
  rw [weakenFormulaInterp] at body
  apply body
  apply M.resources.pcm.starIntro j (he a fresh)
  rw [weakenContextInterp]
  exact hg

theorem genericSound {G : List Ty} {Gamma : Context N G} {s : Ty}
    {allowed : List.Mem s N} {A B : Formula N (s :: G)}
    (premise : Valid (A :: weakenContext s Gamma) B) :
    Valid (.nabla s allowed A :: Gamma) (.nabla s allowed B) := by
  intro M env r h
  apply M.resources.pcm.starCases h
  intro x y j ha hg
  let .intro E he := ha
  refine .intro E (fun a fresh => ?_)
  apply premise M (extendEnvironment s ((M.domains s allowed).atom a) env) r
  apply M.resources.pcm.starIntro j (he a fresh)
  rw [weakenContextInterp]
  exact hg

theorem soundness {m : Mode} {G : List Ty} {Gamma : Context N G} {C : Formula N G}
    (d : Derives m Gamma C) : Valid Gamma C := by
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
  | cut _ _ _ ih1 ih2 => exact cutSound ih1 ih2

end Lucifer.Nominal.Linear
