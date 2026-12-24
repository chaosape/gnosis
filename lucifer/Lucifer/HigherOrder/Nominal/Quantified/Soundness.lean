import Lucifer.HigherOrder.Nominal.Quantified.Semantics

namespace Lucifer.HigherOrder.Nominal.Quantified
open Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity}

theorem identitySound {G : List (Ty S.arity)} {A : Lucifer.HigherOrder.Quantified.Formula S p G} : Valid [A] A := by
  intro M env r h
  rw [interpContextSingleton] at h
  exact h

theorem exchangeSound {G : List (Ty S.arity)} {Gamma Delta : Lucifer.HigherOrder.Quantified.Context S p G} {C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (perm : Gamma.Perm Delta) (valid : Valid Gamma C) : Valid Delta C := by
  intro M env r h
  apply valid M env r
  rw [interpContextPerm M env perm]
  exact h


theorem oneRightSound {G : List (Ty S.arity)} : Valid ([] : Lucifer.HigherOrder.Quantified.Context S p G) Lucifer.HigherOrder.Quantified.Formula.one := by
  intro M env r h
  exact h

theorem oneLeftSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (valid : Valid Gamma C) : Valid (Lucifer.HigherOrder.Quantified.Formula.one :: Gamma) C := by
  intro M env r h
  have hstable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  change M.resources.pcm.star M.resources.discard (interpContext M Gamma env) r at h
  have hr : interpContext M Gamma env r := by
    have eq := M.resources.discardStar hstable
    rw [eq] at h
    exact h
  exact valid M env r hr


theorem allRightSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {s : Ty S.arity} {A : Lucifer.HigherOrder.Quantified.Formula S p (s :: G)}
    (premise : Valid (Lucifer.HigherOrder.Quantified.weakenContext s Gamma) A) :
    Valid Gamma (Lucifer.HigherOrder.Quantified.Formula.all s A) := by
  intro M env r h
  intro value
  have hctx := congrArg (fun P => P r) (weakenContextInterp M Gamma env s value)
  apply premise M ((value,env)) r
  rw [hctx]
  exact h


theorem allLeftSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {s : Ty S.arity} {A : Lucifer.HigherOrder.Quantified.Formula S p (s :: G)}
    {t : Term S G s} {C : Lucifer.HigherOrder.Quantified.Formula S p G} (premise : Valid (Lucifer.HigherOrder.Quantified.instantiate s t A :: Gamma) C) :
    Valid (Lucifer.HigherOrder.Quantified.Formula.all s A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (interp M (Lucifer.HigherOrder.Quantified.Formula.all s A) env) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have body := ha (eval M.terms t env)
  have instEq := congrArg (fun P => P x) (interpInstantiate M s t A env)
  have inst := instEq.mpr body
  apply premise M env r
  change M.resources.pcm.star (interp M (Lucifer.HigherOrder.Quantified.instantiate s t A) env) (interpContext M Gamma env) r
  exact M.resources.pcm.starIntro join inst hg

theorem exRightSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {s : Ty S.arity}
    {A : Lucifer.HigherOrder.Quantified.Formula S p (s :: G)} {t : Term S G s}
    (premise : Valid Gamma (Lucifer.HigherOrder.Quantified.instantiate s t A)) : Valid Gamma (Lucifer.HigherOrder.Quantified.Formula.ex s A) := by
  intro M env r h
  refine Exists.intro (eval M.terms t env) ?_
  have eq := interpInstantiate M s t A env
  exact (congrArg (fun P => P r) eq).mp (premise M env r h)


theorem exLeftSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {s : Ty S.arity}
    {A : Lucifer.HigherOrder.Quantified.Formula S p (s :: G)} {C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid (A :: Lucifer.HigherOrder.Quantified.weakenContext s Gamma) (Lucifer.HigherOrder.Quantified.weakenFormula s C)) :
    Valid (Lucifer.HigherOrder.Quantified.Formula.ex s A :: Gamma) C := by
  intro M env r h
  apply M.resources.pcm.starCases h
  intro x y join hex hgamma
  let .intro value hbody := hex
  have premiseGamma := congrArg (fun P => P y) (weakenContextInterp M Gamma env s value)
  have premiseC := premise M ((value,env)) r
    (M.resources.pcm.starIntro join hbody (premiseGamma.mpr hgamma))
  exact (congrArg (fun P => P r) (weakenFormulaInterp M C env s value)).mp premiseC


theorem tensorRightSound {G : List (Ty S.arity)} {Gamma Delta : Lucifer.HigherOrder.Quantified.Context S p G} {A B : Lucifer.HigherOrder.Quantified.Formula S p G}
    (left : Valid Gamma A) (right : Valid Delta B) :
    Valid (Gamma ++ Delta) (Lucifer.HigherOrder.Quantified.Formula.tensor A B) := by
  intro M env r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  exact M.resources.pcm.starIntro join (left M env x hx) (right M env y hy)

theorem cutSound {G : List (Ty S.arity)} {Gamma Delta : Lucifer.HigherOrder.Quantified.Context S p G} {A C : Lucifer.HigherOrder.Quantified.Formula S p G}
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


theorem withRightSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A B : Lucifer.HigherOrder.Quantified.Formula S p G}
    (left : Valid Gamma A) (right : Valid Gamma B) : Valid Gamma (Lucifer.HigherOrder.Quantified.Formula.conj A B) := by
  intro M env r h
  exact And.intro (left M env r h) (right M env r h)

theorem withLeftOneSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A B C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid (A :: Gamma) C) : Valid (Lucifer.HigherOrder.Quantified.Formula.conj A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env r (M.resources.pcm.starIntro join hab.1 hg)

theorem withLeftTwoSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A B C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid (B :: Gamma) C) : Valid (Lucifer.HigherOrder.Quantified.Formula.conj A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env r (M.resources.pcm.starIntro join hab.2 hg)

theorem plusRightOneSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A B : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid Gamma A) : Valid Gamma (Lucifer.HigherOrder.Quantified.Formula.plus A B) := by
  intro M env r h
  exact Or.inl (premise M env r h)

theorem plusRightTwoSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A B : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid Gamma B) : Valid Gamma (Lucifer.HigherOrder.Quantified.Formula.plus A B) := by
  intro M env r h
  exact Or.inr (premise M env r h)

theorem plusLeftSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A B C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (left : Valid (A :: Gamma) C) (right : Valid (B :: Gamma) C) :
    Valid (Lucifer.HigherOrder.Quantified.Formula.plus A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => Or (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  cases hab with
  | inl ha => exact left M env r (M.resources.pcm.starIntro join ha hg)
  | inr hb => exact right M env r (M.resources.pcm.starIntro join hb hg)

theorem topRightSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} : Valid Gamma Lucifer.HigherOrder.Quantified.Formula.top := by
  intro M env r h
  trivial

theorem zeroLeftSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {C : Lucifer.HigherOrder.Quantified.Formula S p G} :
    Valid (Lucifer.HigherOrder.Quantified.Formula.zero :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun _ => False) (interpContext M Gamma env) r at h
  exact M.resources.pcm.starCases h (fun _ _ _ hz _ => hz.elim)


theorem tensorLeftSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A B C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid (A :: B :: Gamma) C) :
    Valid (Lucifer.HigherOrder.Quantified.Formula.tensor A B :: Gamma) C := by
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

theorem lolliRightSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A B : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid (A :: Gamma) B) : Valid Gamma (Lucifer.HigherOrder.Quantified.Formula.lolli A B) := by
  intro M env r h x result join hx
  have combined := M.resources.pcm.starIntro join hx h
  have body := premise M env result combined
  exact body


theorem lolliLeftSound {G : List (Ty S.arity)} {Gamma Delta : Lucifer.HigherOrder.Quantified.Context S p G} {A B C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (produce : Valid Gamma A) (consume : Valid (B :: Delta) C) :
    Valid (Lucifer.HigherOrder.Quantified.Formula.lolli A B :: Gamma ++ Delta) C := by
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


theorem promoteSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A : Lucifer.HigherOrder.Quantified.Formula S p G}
    (reusable : Lucifer.HigherOrder.Quantified.Reusable Gamma) (premise : Valid Gamma A) :
    Valid Gamma (Lucifer.HigherOrder.Quantified.Formula.bang A) := by
  intro M env r h
  exact M.resources.bangGreatest (interpContextPersistent M Gamma env reusable)
    (fun x hx => premise M env x hx) r h


theorem derelictSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid (A :: Gamma) C) : Valid (Lucifer.HigherOrder.Quantified.Formula.bang A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  exact premise M env r (M.resources.pcm.starIntro join (M.resources.derelict ha) hg)

theorem weakenSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid Gamma C) : Valid (Lucifer.HigherOrder.Quantified.Formula.bang A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have discardX := (M.resources.bangPersistent _).drop ha
  have stable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  exact premise M env r (stable join discardX hg)


theorem contractSound {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {A C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (premise : Valid (Lucifer.HigherOrder.Quantified.Formula.bang A :: Lucifer.HigherOrder.Quantified.Formula.bang A :: Gamma) C) :
    Valid (Lucifer.HigherOrder.Quantified.Formula.bang A :: Gamma) C := by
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


theorem resourceSoundness {m : Lucifer.Mode} {G : List (Ty S.arity)} {Gamma : Lucifer.HigherOrder.Quantified.Context S p G} {C : Lucifer.HigherOrder.Quantified.Formula S p G}
    (d : Lucifer.HigherOrder.Quantified.Derives m Gamma C) : Valid Gamma C := by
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
  | cut _ _ _ ih1 ih2 => exact cutSound ih1 ih2

end Lucifer.HigherOrder.Nominal.Quantified
