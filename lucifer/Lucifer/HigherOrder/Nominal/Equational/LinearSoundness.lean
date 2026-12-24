import Lucifer.HigherOrder.Nominal.Equational.Derivation
import Lucifer.HigherOrder.Nominal.Scoped.Semantics
import Lucifer.HigherOrder.Nominal.Equational.Environment

namespace Lucifer.HigherOrder.Nominal.Equational
open Scoped
open Lucifer.Nominal (Cofinite existsFresh outsideAppend)
variable {S : Signature} {N : List (Ty S.arity)}

def Valid {G} (hist : World S N G) (Gamma : Scoped.Context S N G) (C : Scoped.Formula S N G) : Prop :=
  forall (M : Scoped.Model S N) (env : Environment M.toModel G), World.Legal M.toScopedModel hist env ->
    forall r, Scoped.interpContext M Gamma env r -> Scoped.interp M C env r

theorem identitySound {G : List (Ty S.arity)} {hist : World S N G} {A : Scoped.Formula S N G} : Valid hist [A] A := by
  intro M env legal r h
  rw [Scoped.interpContextSingleton] at h
  exact h

theorem exchangeSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (perm : Gamma.Perm Delta) (valid : Valid hist Gamma C) : Valid hist Delta C := by
  intro M env legal r h
  apply valid M env legal r
  rw [Scoped.interpContextPerm M env perm]
  exact h


theorem oneRightSound {G : List (Ty S.arity)} {hist : World S N G} : Valid hist ([] : Scoped.Context S N G) Scoped.Formula.one := by
  intro M env legal r h
  exact h

theorem oneLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (valid : Valid hist Gamma C) : Valid hist (Scoped.Formula.one :: Gamma) C := by
  intro M env legal r h
  have hstable : M.resources.Stable (Scoped.interpContext M Gamma env) := Scoped.interpContextStable M Gamma env
  change M.resources.pcm.star M.resources.discard (Scoped.interpContext M Gamma env) r at h
  have hr : Scoped.interpContext M Gamma env r := by
    have eq := M.resources.discardStar hstable
    rw [eq] at h
    exact h
  exact valid M env legal r hr


theorem allRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)} {A : Scoped.Formula S N (s :: G)}
    (premise : Valid (.ordinary s hist) (Scoped.weakenContext s Gamma) A) :
    Valid hist Gamma (Scoped.Formula.all s A) := by
  intro M env legal r h
  intro value
  have hctx := congrArg (fun P => P r) (Scoped.weakenContextInterp M Gamma env s value)
  apply premise M (extendEnvironment M s value env) (World.legalOrdinary M.toScopedModel hist env legal s value) r
  rw [hctx]
  exact h


theorem allLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)} {A : Scoped.Formula S N (s :: G)}
    {t : Term S G s} {C : Scoped.Formula S N G} (premise : Valid hist (Scoped.instantiate s t A :: Gamma) C) :
    Valid hist (Scoped.Formula.all s A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (Scoped.interp M (Scoped.Formula.all s A) env) (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have body := ha ((eval M.toModel) t env)
  have instEq := congrArg (fun P => P x) (Scoped.interpInstantiate M s t A env)
  have inst := instEq.mpr body
  apply premise M env legal r
  change M.resources.pcm.star (Scoped.interp M (Scoped.instantiate s t A) env) (Scoped.interpContext M Gamma env) r
  exact M.resources.pcm.starIntro join inst hg

theorem exRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {A : Scoped.Formula S N (s :: G)} {t : Term S G s}
    (premise : Valid hist Gamma (Scoped.instantiate s t A)) : Valid hist Gamma (Scoped.Formula.ex s A) := by
  intro M env legal r h
  refine Exists.intro ((eval M.toModel) t env) ?_
  have eq := Scoped.interpInstantiate M s t A env
  exact (congrArg (fun P => P r) eq).mp (premise M env legal r h)


theorem exLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {A : Scoped.Formula S N (s :: G)} {C : Scoped.Formula S N G}
    (premise : Valid (.ordinary s hist)
      (Scoped.instantiate s (Term.var .here) (Scoped.weakenFormula s A) ::
        Scoped.weakenContext s Gamma) (Scoped.weakenFormula s C)) :
    Valid hist (Scoped.Formula.ex s A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (Scoped.interp M (Scoped.Formula.ex s A) env) (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hex hgamma
  cases hex with
  | intro value hbody =>
    let envFresh := extendEnvironment M s value env
    have weakA := Scoped.weakenFormulaInterp M A envFresh s value
    have premiseA : Scoped.interp M
        (Scoped.instantiate s (Term.var .here) (Scoped.weakenFormula s A)) envFresh x := by
      rw [Scoped.interpInstantiate]
      change Scoped.interp M (Scoped.weakenFormula s A)
        (extendEnvironment M s ((eval M.toModel) (Term.var .here) envFresh) envFresh) x
      rw [show (eval M.toModel) (Term.var .here) envFresh = value by rfl]
      rw [weakA]
      exact hbody
    have premiseGamma := congrArg (fun P => P y) (Scoped.weakenContextInterp M Gamma env s value)
    have premiseC := premise M envFresh (World.legalOrdinary M.toScopedModel hist env legal s value) r
      (M.resources.pcm.starIntro join premiseA (premiseGamma.mpr hgamma))
    exact (congrArg (fun P => P r) (Scoped.weakenFormulaInterp M C env s value)).mp premiseC


theorem tensorRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (left : Valid hist Gamma A) (right : Valid hist Delta B) :
    Valid hist (Gamma ++ Delta) (Scoped.Formula.tensor A B) := by
  intro M env legal r h
  rw [Scoped.interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  exact M.resources.pcm.starIntro join (left M env legal x hx) (right M env legal y hy)

theorem cutSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Scoped.Context S N G} {A C : Scoped.Formula S N G}
    (producer : Valid hist Gamma A) (consumer : Valid hist (A :: Delta) C) :
    Valid hist (Gamma ++ Delta) C := by
  intro M env legal r h
  rw [Scoped.interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  have ha := producer M env legal x hx
  have hconsumer : Scoped.interpContext M (A :: Delta) env r := by
    change M.resources.pcm.star (Scoped.interp M A env) (Scoped.interpContext M Delta env) r
    exact M.resources.pcm.starIntro join ha hy
  exact consumer M env legal r hconsumer


theorem promoteSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A : Scoped.Formula S N G}
    (reusable : Scoped.Reusable Gamma) (premise : Valid hist Gamma A) :
    Valid hist Gamma (Scoped.Formula.bang A) := by
  intro M env legal r h
  exact M.resources.bangGreatest (Scoped.interpContextPersistent M Gamma env reusable)
    (fun x hx => premise M env legal x hx) r h


theorem derelictSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A C : Scoped.Formula S N G}
    (premise : Valid hist (A :: Gamma) C) : Valid hist (Scoped.Formula.bang A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.bang (Scoped.interp M A env)) (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  exact premise M env legal r (M.resources.pcm.starIntro join (M.resources.derelict ha) hg)

theorem weakenSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A C : Scoped.Formula S N G}
    (premise : Valid hist Gamma C) : Valid hist (Scoped.Formula.bang A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.bang (Scoped.interp M A env)) (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have discardX := (M.resources.bangPersistent _).drop ha
  have stable : M.resources.Stable (Scoped.interpContext M Gamma env) := Scoped.interpContextStable M Gamma env
  exact premise M env legal r (stable join discardX hg)


theorem withRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (left : Valid hist Gamma A) (right : Valid hist Gamma B) : Valid hist Gamma (Scoped.Formula.conj A B) := by
  intro M env legal r h
  exact And.intro (left M env legal r h) (right M env legal r h)

theorem withLeftOneSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B C : Scoped.Formula S N G}
    (premise : Valid hist (A :: Gamma) C) : Valid hist (Scoped.Formula.conj A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun q => And (Scoped.interp M A env q) (Scoped.interp M B env q))
    (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env legal r (M.resources.pcm.starIntro join hab.1 hg)

theorem withLeftTwoSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B C : Scoped.Formula S N G}
    (premise : Valid hist (B :: Gamma) C) : Valid hist (Scoped.Formula.conj A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun q => And (Scoped.interp M A env q) (Scoped.interp M B env q))
    (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env legal r (M.resources.pcm.starIntro join hab.2 hg)

theorem plusRightOneSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (premise : Valid hist Gamma A) : Valid hist Gamma (Scoped.Formula.plus A B) := by
  intro M env legal r h
  exact Or.inl (premise M env legal r h)

theorem plusRightTwoSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (premise : Valid hist Gamma B) : Valid hist Gamma (Scoped.Formula.plus A B) := by
  intro M env legal r h
  exact Or.inr (premise M env legal r h)

theorem plusLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B C : Scoped.Formula S N G}
    (left : Valid hist (A :: Gamma) C) (right : Valid hist (B :: Gamma) C) :
    Valid hist (Scoped.Formula.plus A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun q => Or (Scoped.interp M A env q) (Scoped.interp M B env q))
    (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  cases hab with
  | inl ha => exact left M env legal r (M.resources.pcm.starIntro join ha hg)
  | inr hb => exact right M env legal r (M.resources.pcm.starIntro join hb hg)

theorem topRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} : Valid hist Gamma Scoped.Formula.top := by
  intro M env legal r h
  trivial

theorem zeroLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G} :
    Valid hist (Scoped.Formula.zero :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun _ => False) (Scoped.interpContext M Gamma env) r at h
  exact M.resources.pcm.starCases h (fun _ _ _ hz _ => hz.elim)


theorem tensorLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B C : Scoped.Formula S N G}
    (premise : Valid hist (A :: B :: Gamma) C) :
    Valid hist (Scoped.Formula.tensor A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.pcm.star (Scoped.interp M A env) (Scoped.interp M B env))
    (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro ab rest joinOuter hab hrest
  apply M.resources.pcm.starCases hab
  intro a b joinInner ha hb
  cases M.resources.pcm.reassoc joinInner joinOuter with
  | intro brest hjoins =>
    cases hjoins with
    | intro joinBR joinA =>
      apply premise M env legal r
      change M.resources.pcm.star (Scoped.interp M A env)
        (M.resources.pcm.star (Scoped.interp M B env) (Scoped.interpContext M Gamma env)) r
      exact M.resources.pcm.starIntro joinA ha (M.resources.pcm.starIntro joinBR hb hrest)

theorem lolliRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (premise : Valid hist (A :: Gamma) B) : Valid hist Gamma (Scoped.Formula.lolli A B) := by
  intro M env legal r h x result join hx
  have combined := M.resources.pcm.starIntro join hx h
  have body := premise M env legal result combined
  exact body


theorem lolliLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Scoped.Context S N G} {A B C : Scoped.Formula S N G}
    (produce : Valid hist Gamma A) (consume : Valid hist (B :: Delta) C) :
    Valid hist (Scoped.Formula.lolli A B :: Gamma ++ Delta) C := by
  intro M env legal r h
  rw [Scoped.interpContextAppend] at h
  simp only [Scoped.interpContext] at h
  change M.resources.pcm.star
    (M.resources.pcm.star (M.resources.pcm.wand (Scoped.interp M A env) (Scoped.interp M B env))
      (Scoped.interpContext M Gamma env)) (Scoped.interpContext M Delta env) r at h
  apply M.resources.pcm.starCases h
  intro fgdelta d joinOuter hfgdelta hdelta
  apply M.resources.pcm.starCases hfgdelta
  intro f g joinFG hfun hgamma
  have ha := produce M env legal g hgamma
  have hb := hfun g fgdelta (M.resources.pcm.comm joinFG) ha
  have hconsume : Scoped.interpContext M (B :: Delta) env r := by
    change M.resources.pcm.star (Scoped.interp M B env) (Scoped.interpContext M Delta env) r
    exact M.resources.pcm.starIntro joinOuter hb hdelta
  exact consume M env legal r hconsume


theorem contractSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A C : Scoped.Formula S N G}
    (premise : Valid hist (Scoped.Formula.bang A :: Scoped.Formula.bang A :: Gamma) C) :
    Valid hist (Scoped.Formula.bang A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.bang (Scoped.interp M A env))
    (Scoped.interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y joinOuter hBang hGamma
  apply M.resources.pcm.starCases ((M.resources.bangPersistent _).copy hBang)
  intro x1 x2 joinCopy h1 h2
  cases M.resources.pcm.reassoc joinCopy joinOuter with
  | intro x2y hjoins =>
    cases hjoins with
    | intro join2y join1 =>
      apply premise M env legal r
      change M.resources.pcm.star (M.resources.bang (Scoped.interp M A env))
        (M.resources.pcm.star (M.resources.bang (Scoped.interp M A env)) (Scoped.interpContext M Gamma env)) r
      exact M.resources.pcm.starIntro join1 h1 (M.resources.pcm.starIntro join2y h2 hGamma)


theorem nablaRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {A : Scoped.Formula S N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (Scoped.weakenContext s Gamma) A) : Valid hist Gamma (.nabla s allowed A) := by
  intro M env legal r h
  let .intro E he := World.cofiniteLegal M.toScopedModel allowed legal
  refine .intro E (fun a fresh => ?_)
  apply premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (he a fresh) r
  rw [Scoped.weakenContextInterp]
  exact h

theorem nablaLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {A : Scoped.Formula S N (s :: G)} {C : Scoped.Formula S N G}
    (premise : Valid (.fresh s allowed hist) (A :: Scoped.weakenContext s Gamma) (Scoped.weakenFormula s C)) :
    Valid hist (.nabla s allowed A :: Gamma) C := by
  intro M env legal r h
  apply M.resources.pcm.starCases h
  intro x y j ha hg
  let .intro E he := ha
  let .intro F hf := World.cofiniteLegal M.toScopedModel allowed legal
  let .intro a fresh := existsFresh (E ++ F)
  have both := outsideAppend.mp fresh
  have body := premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (hf a both.2) r
  rw [Scoped.weakenFormulaInterp] at body
  apply body
  apply M.resources.pcm.starIntro j (he a both.1)
  rw [Scoped.weakenContextInterp]
  exact hg

theorem genericSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {A B : Scoped.Formula S N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (A :: Scoped.weakenContext s Gamma) B) :
    Valid hist (.nabla s allowed A :: Gamma) (.nabla s allowed B) := by
  intro M env legal r h
  apply M.resources.pcm.starCases h
  intro x y j ha hg
  let .intro E he := ha
  let .intro F hf := World.cofiniteLegal M.toScopedModel allowed legal
  refine .intro (E ++ F) (fun a fresh => ?_)
  have both := outsideAppend.mp fresh
  apply premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (hf a both.2) r
  apply M.resources.pcm.starIntro j (he a both.1)
  rw [Scoped.weakenContextInterp]
  exact hg

theorem freshRightSound {G : List (Ty S.arity)} {hist : World S N G} {s t} {allowed : List.Mem s N}
    {n : Term S G s} {value : Term S G t} {Gamma : Scoped.Context S N G}
    (evidence : hist.Proves (.fresh allowed n value)) (premise : Valid hist Gamma .one) :
    Valid hist Gamma (.fresh s allowed n value) := by
  intro M env legal r input
  exact .intro (premise M env legal r input) (evidence.sound M.toScopedModel env legal.1 legal.2)

theorem equalRightSound {G : List (Ty S.arity)} {hist : World S N G} {s} {t u : Term S G s}
    {Gamma : Scoped.Context S N G} (evidence : hist.Proves (.equal t u))
    (premise : Valid hist Gamma .one) : Valid hist Gamma (.equal t u) := by
  intro M env legal r input
  exact .intro (premise M env legal r input) (evidence.sound M.toScopedModel env legal.1 legal.2)

theorem freshLeftSound {G : List (Ty S.arity)} {hist : World S N G} {s t} {allowed : List.Mem s N}
    {name : Term S G s} {value : Term S G t} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (premise : Valid hist Gamma C) : Valid hist (.fresh s allowed name value :: Gamma) C := by
  intro M env legal r input
  apply M.resources.pcm.starCases input
  intro x y split test ctx
  exact premise M env legal r (Scoped.interpContextStable M Gamma env split test.1 ctx)

theorem equalLeftSound {G : List (Ty S.arity)} {hist : World S N G} {s} {t u : Term S G s}
    {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G} (premise : Valid hist Gamma C) :
    Valid hist (.equal t u :: Gamma) C := by
  intro M env legal r input
  apply M.resources.pcm.starCases input
  intro x y split test ctx
  exact premise M env legal r (Scoped.interpContextStable M Gamma env split test.1 ctx)

/-- A common name is chosen only after fixing all splits in the context.
    The finite union of exceptional sets retains every resource occurrence. -/
theorem contextCofinite {G : List (Ty S.arity)} (M : Scoped.Model S N) (s : (Ty S.arity))
    (allowed : List.Mem s N) (bodies : Scoped.Context S N (s :: G))
    (env : Environment M.toModel G) {r}
    (input : Scoped.interpContext M (bodies.map (Scoped.Formula.nabla s allowed)) env r) :
    Cofinite (fun a => Scoped.interpContext M bodies
      (extendEnvironment M s ((M.domain s allowed).atom a) env) r) := by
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

theorem blockRightSound {G : List (Ty S.arity)} {hist : World S N G} {s : (Ty S.arity)} {allowed : List.Mem s N}
    {bodies : Scoped.Context S N (s :: G)} {Gamma : Scoped.Context S N G}
    {B : Scoped.Formula S N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (bodies ++ Scoped.weakenContext s Gamma) B) :
    Valid hist (bodies.map (Scoped.Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B) := by
  intro M env legal r input
  rw [Scoped.interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M s allowed bodies env hb
  let .intro F hf := World.cofiniteLegal M.toScopedModel allowed legal
  refine .intro (E ++ F) (fun a fresh => ?_)
  have both := outsideAppend.mp fresh
  apply premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (hf a both.2) r
  rw [Scoped.interpContextAppend, Scoped.weakenContextInterp]
  exact M.resources.pcm.starIntro split (he a both.1) hg

theorem blockLeftSound {G : List (Ty S.arity)} {hist : World S N G} {s : (Ty S.arity)} {allowed : List.Mem s N}
    {bodies : Scoped.Context S N (s :: G)} {Gamma : Scoped.Context S N G}
    {C : Scoped.Formula S N G}
    (premise : Valid (.fresh s allowed hist) (bodies ++ Scoped.weakenContext s Gamma) (Scoped.weakenFormula s C)) :
    Valid hist (bodies.map (Scoped.Formula.nabla s allowed) ++ Gamma) C := by
  intro M env legal r input
  rw [Scoped.interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M s allowed bodies env hb
  let .intro F hf := World.cofiniteLegal M.toScopedModel allowed legal
  let .intro a fresh := existsFresh (E ++ F)
  have both := outsideAppend.mp fresh
  have body := premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (hf a both.2) r
  rw [Scoped.weakenFormulaInterp] at body
  apply body
  rw [Scoped.interpContextAppend, Scoped.weakenContextInterp]
  exact M.resources.pcm.starIntro split (he a both.1) hg

theorem testFormulaInterp {G} (M : Scoped.Model S N) (env : Environment M.toModel G) (f : Fact S N G) (r) :
    Scoped.interp M (testFormula f) env r <-> M.resources.discard r /\ f.Holds M.toScopedModel env := by
  cases f <;> rfl

theorem testLeftSound {G} {hist : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (f : Fact S N G) (premise : Valid (hist.assume f) Gamma C) : Valid hist (testFormula f :: Gamma) C := by
  intro M env legal r input
  let .intro x (.intro y (.intro join (.intro test rest))) := input
  have data := (testFormulaInterp M env f x).mp test
  exact Scoped.interpStable M C env join data.1
    (premise M env (World.legalAssume M.toScopedModel hist f env legal data.2) y rest)

theorem atomEqSound {G} {hist : World S N G} {p : PredicateSymbol S}
    {args args' : (i : Fin p.arity) -> Term S G (p.domain i)} (related : AtomsEq hist p args args') :
    Valid hist [.atom p args] (.atom p args') := by
  intro M env legal r input
  rw [Scoped.interpContextSingleton] at input
  have same : (fun i => (eval M.toModel) (args i) env) = (fun i => (eval M.toModel) (args' i) env) :=
    funext (fun i => (related i).sound M.toScopedModel env legal.1 legal.2)
  change M.predicate p (fun i => (eval M.toModel) (args' i) env) r
  change M.predicate p (fun i => (eval M.toModel) (args i) env) r at input
  rw [<- same]
  exact input

theorem absurdSound {G} {hist : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (p : hist.Inconsistent) : Valid hist Gamma C := by
  intro M env legal r input
  exact (p.refutes M.toScopedModel env legal.1 legal.2).elim

theorem soundness {m : Mode} {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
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
  | atomEq related => exact atomEqSound related
  | testL f _ ih => exact testLeftSound f ih
  | absurd p => exact absurdSound p
  | cut _ _ _ ih1 ih2 => exact cutSound ih1 ih2

end Lucifer.HigherOrder.Nominal.Equational
