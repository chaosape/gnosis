import Lucifer.HigherOrder.Nominal.Inductive.Positive.Derivation
import Lucifer.HigherOrder.Nominal.Inductive.Positive.SemanticContext
import Lucifer.HigherOrder.Nominal.Equational.Environment

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Kernel.Predicate (Slot)
open Scoped (PredicateSymbol)
open Lucifer.Nominal (Cofinite existsFresh outsideAppend)
variable {S : Signature} {N : List (Ty S.arity)}

def Valid {G} (hist : World S N G) (Gamma : Context S N G) (C : Formula S N G) : Prop :=
  forall (M : Scoped.SupportedModel S N) (env : Environment M.toModel G), World.Legal M.toScopedModel hist env ->
    forall r, interpContext M Gamma env r -> interp M C env r

theorem identitySound {G : List (Ty S.arity)} {hist : World S N G} {A : Formula S N G} : Valid hist [A] A := by
  intro M env legal r h
  rw [interpContextSingleton] at h
  exact h

theorem exchangeSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Context S N G} {C : Formula S N G}
    (perm : Gamma.Perm Delta) (valid : Valid hist Gamma C) : Valid hist Delta C := by
  intro M env legal r h
  apply valid M env legal r
  rw [interpContextPerm M env perm]
  exact h


theorem oneRightSound {G : List (Ty S.arity)} {hist : World S N G} : Valid hist ([] : Context S N G) Formula.one := by
  intro M env legal r h
  exact h

theorem oneLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {C : Formula S N G}
    (valid : Valid hist Gamma C) : Valid hist (Formula.one :: Gamma) C := by
  intro M env legal r h
  have hstable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  change M.resources.pcm.star M.resources.discard (interpContext M Gamma env) r at h
  have hr : interpContext M Gamma env r := by
    have eq := M.resources.discardStar hstable
    rw [eq] at h
    exact h
  exact valid M env legal r hr


theorem allRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {A : Formula S N (s :: G)}
    (premise : Valid (.ordinary s hist) (weakenContext s Gamma) A) :
    Valid hist Gamma (Formula.all s A) := by
  intro M env legal r h
  intro value
  have hctx := congrArg (fun P => P r) (weakenContextInterp M Gamma env s value)
  apply premise M (extendEnvironment M s value env) (World.legalOrdinary M.toScopedModel hist env legal s value) r
  rw [hctx]
  exact h


theorem allLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {A : Formula S N (s :: G)}
    {t : Term S G s} {C : Formula S N G} (premise : Valid hist (instantiate s t A :: Gamma) C) :
    Valid hist (Formula.all s A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (interp M (Formula.all s A) env) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have body := ha ((eval M.toModel) t env)
  have instEq := congrArg (fun P => P x) (interpInstantiate M s t A env)
  have inst := instEq.mpr body
  apply premise M env legal r
  change M.resources.pcm.star (interp M (instantiate s t A) env) (interpContext M Gamma env) r
  exact M.resources.pcm.starIntro join inst hg

theorem exRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)}
    {A : Formula S N (s :: G)} {t : Term S G s}
    (premise : Valid hist Gamma (instantiate s t A)) : Valid hist Gamma (Formula.ex s A) := by
  intro M env legal r h
  refine Exists.intro ((eval M.toModel) t env) ?_
  have eq := interpInstantiate M s t A env
  exact (congrArg (fun P => P r) eq).mp (premise M env legal r h)


theorem exLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)}
    {A : Formula S N (s :: G)} {C : Formula S N G}
    (premise : Valid (.ordinary s hist)
      (instantiate s (Term.var .here) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C)) :
    Valid hist (Formula.ex s A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (interp M (Formula.ex s A) env) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hex hgamma
  cases hex with
  | intro value hbody =>
    let envFresh := extendEnvironment M s value env
    have weakA := weakenFormulaInterp M A envFresh s value
    have premiseA : interp M
        (instantiate s (Term.var .here) (weakenFormula s A)) envFresh x := by
      rw [interpInstantiate]
      change interp M (weakenFormula s A)
        (extendEnvironment M s ((eval M.toModel) (Term.var .here) envFresh) envFresh) x
      rw [show (eval M.toModel) (Term.var .here) envFresh = value by rfl]
      rw [weakA]
      exact hbody
    have premiseGamma := congrArg (fun P => P y) (weakenContextInterp M Gamma env s value)
    have premiseC := premise M envFresh (World.legalOrdinary M.toScopedModel hist env legal s value) r
      (M.resources.pcm.starIntro join premiseA (premiseGamma.mpr hgamma))
    exact (congrArg (fun P => P r) (weakenFormulaInterp M C env s value)).mp premiseC


theorem tensorRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Context S N G} {A B : Formula S N G}
    (left : Valid hist Gamma A) (right : Valid hist Delta B) :
    Valid hist (Gamma ++ Delta) (Formula.tensor A B) := by
  intro M env legal r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  exact M.resources.pcm.starIntro join (left M env legal x hx) (right M env legal y hy)

theorem cutSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Context S N G} {A C : Formula S N G}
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


theorem promoteSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A : Formula S N G}
    (reusable : Reusable Gamma) (premise : Valid hist Gamma A) :
    Valid hist Gamma (Formula.bang A) := by
  intro M env legal r h
  exact M.resources.bangGreatest (interpContextPersistent M Gamma env reusable)
    (fun x hx => premise M env legal x hx) r h


theorem derelictSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A C : Formula S N G}
    (premise : Valid hist (A :: Gamma) C) : Valid hist (Formula.bang A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  exact premise M env legal r (M.resources.pcm.starIntro join (M.resources.derelict ha) hg)

theorem weakenSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A C : Formula S N G}
    (premise : Valid hist Gamma C) : Valid hist (Formula.bang A :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have discardX := (M.resources.bangPersistent _).drop ha
  have stable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  exact premise M env legal r (stable join discardX hg)


theorem withRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A B : Formula S N G}
    (left : Valid hist Gamma A) (right : Valid hist Gamma B) : Valid hist Gamma (Formula.conj A B) := by
  intro M env legal r h
  exact And.intro (left M env legal r h) (right M env legal r h)

theorem withLeftOneSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A B C : Formula S N G}
    (premise : Valid hist (A :: Gamma) C) : Valid hist (Formula.conj A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env legal r (M.resources.pcm.starIntro join hab.1 hg)

theorem withLeftTwoSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A B C : Formula S N G}
    (premise : Valid hist (B :: Gamma) C) : Valid hist (Formula.conj A B :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env legal r (M.resources.pcm.starIntro join hab.2 hg)

theorem plusRightOneSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A B : Formula S N G}
    (premise : Valid hist Gamma A) : Valid hist Gamma (Formula.plus A B) := by
  intro M env legal r h
  exact Or.inl (premise M env legal r h)

theorem plusRightTwoSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A B : Formula S N G}
    (premise : Valid hist Gamma B) : Valid hist Gamma (Formula.plus A B) := by
  intro M env legal r h
  exact Or.inr (premise M env legal r h)

theorem plusLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A B C : Formula S N G}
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

theorem topRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} : Valid hist Gamma Formula.top := by
  intro M env legal r h
  trivial

theorem zeroLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {C : Formula S N G} :
    Valid hist (Formula.zero :: Gamma) C := by
  intro M env legal r h
  change M.resources.pcm.star (fun _ => False) (interpContext M Gamma env) r at h
  exact M.resources.pcm.starCases h (fun _ _ _ hz _ => hz.elim)


theorem tensorLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A B C : Formula S N G}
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

theorem lolliRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A B : Formula S N G}
    (premise : Valid hist (A :: Gamma) B) : Valid hist Gamma (Formula.lolli A B) := by
  intro M env legal r h x result join hx
  have combined := M.resources.pcm.starIntro join hx h
  have body := premise M env legal result combined
  exact body


theorem lolliLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Context S N G} {A B C : Formula S N G}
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


theorem contractSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {A C : Formula S N G}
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


theorem nablaRightSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {A : Formula S N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (weakenContext s Gamma) A) : Valid hist Gamma (.nabla s allowed A) := by
  intro M env legal r h
  let .intro E he := World.cofiniteLegal M.toScopedModel allowed legal
  refine .intro E (fun a fresh => ?_)
  apply premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (he a fresh) r
  rw [weakenContextInterp]
  exact h

theorem nablaLeftSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {A : Formula S N (s :: G)} {C : Formula S N G}
    (premise : Valid (.fresh s allowed hist) (A :: weakenContext s Gamma) (weakenFormula s C)) :
    Valid hist (.nabla s allowed A :: Gamma) C := by
  intro M env legal r h
  apply M.resources.pcm.starCases h
  intro x y j ha hg
  let .intro E he := ha
  let .intro F hf := World.cofiniteLegal M.toScopedModel allowed legal
  let .intro a fresh := existsFresh (E ++ F)
  have both := outsideAppend.mp fresh
  have body := premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (hf a both.2) r
  rw [weakenFormulaInterp] at body
  apply body
  apply M.resources.pcm.starIntro j (he a both.1)
  rw [weakenContextInterp]
  exact hg

theorem genericSound {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {A B : Formula S N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (A :: weakenContext s Gamma) B) :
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
  rw [weakenContextInterp]
  exact hg

theorem freshRightSound {G : List (Ty S.arity)} {hist : World S N G} {s t} {allowed : List.Mem s N}
    {n : Term S G s} {value : Term S G t} {Gamma : Context S N G}
    (evidence : hist.Proves (.fresh allowed n value)) (premise : Valid hist Gamma .one) :
    Valid hist Gamma (.fresh s allowed n value) := by
  intro M env legal r input
  exact .intro (premise M env legal r input) (evidence.sound M.toScopedModel env legal.1 legal.2)

theorem equalRightSound {G : List (Ty S.arity)} {hist : World S N G} {s} {t u : Term S G s}
    {Gamma : Context S N G} (evidence : hist.Proves (.equal t u))
    (premise : Valid hist Gamma .one) : Valid hist Gamma (.equal t u) := by
  intro M env legal r input
  exact .intro (premise M env legal r input) (evidence.sound M.toScopedModel env legal.1 legal.2)

theorem freshLeftSound {G : List (Ty S.arity)} {hist : World S N G} {s t} {allowed : List.Mem s N}
    {name : Term S G s} {value : Term S G t} {Gamma : Context S N G} {C : Formula S N G}
    (premise : Valid hist Gamma C) : Valid hist (.fresh s allowed name value :: Gamma) C := by
  intro M env legal r input
  apply M.resources.pcm.starCases input
  intro x y split test ctx
  exact premise M env legal r (interpContextStable M Gamma env split test.1 ctx)

theorem equalLeftSound {G : List (Ty S.arity)} {hist : World S N G} {s} {t u : Term S G s}
    {Gamma : Context S N G} {C : Formula S N G} (premise : Valid hist Gamma C) :
    Valid hist (.equal t u :: Gamma) C := by
  intro M env legal r input
  apply M.resources.pcm.starCases input
  intro x y split test ctx
  exact premise M env legal r (interpContextStable M Gamma env split test.1 ctx)

/-- A common name is chosen only after fixing all splits in the context.
    The finite union of exceptional sets retains every resource occurrence. -/
theorem contextCofinite {G : List (Ty S.arity)} (M : Scoped.SupportedModel S N) (s : (Ty S.arity))
    (allowed : List.Mem s N) (bodies : Context S N (s :: G))
    (env : Environment M.toModel G) {r}
    (input : interpContext M (bodies.map (Formula.nabla s allowed)) env r) :
    Cofinite (fun a => interpContext M bodies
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
    {bodies : Context S N (s :: G)} {Gamma : Context S N G}
    {B : Formula S N (s :: G)}
    (premise : Valid (.fresh s allowed hist) (bodies ++ weakenContext s Gamma) B) :
    Valid hist (bodies.map (Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B) := by
  intro M env legal r input
  rw [interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M s allowed bodies env hb
  let .intro F hf := World.cofiniteLegal M.toScopedModel allowed legal
  refine .intro (E ++ F) (fun a fresh => ?_)
  have both := outsideAppend.mp fresh
  apply premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (hf a both.2) r
  rw [interpContextAppend, weakenContextInterp]
  exact M.resources.pcm.starIntro split (he a both.1) hg

theorem blockLeftSound {G : List (Ty S.arity)} {hist : World S N G} {s : (Ty S.arity)} {allowed : List.Mem s N}
    {bodies : Context S N (s :: G)} {Gamma : Context S N G}
    {C : Formula S N G}
    (premise : Valid (.fresh s allowed hist) (bodies ++ weakenContext s Gamma) (weakenFormula s C)) :
    Valid hist (bodies.map (Formula.nabla s allowed) ++ Gamma) C := by
  intro M env legal r input
  rw [interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M s allowed bodies env hb
  let .intro F hf := World.cofiniteLegal M.toScopedModel allowed legal
  let .intro a fresh := existsFresh (E ++ F)
  have both := outsideAppend.mp fresh
  have body := premise M (extendEnvironment M s ((M.domain s allowed).atom a) env) (hf a both.2) r
  rw [weakenFormulaInterp] at body
  apply body
  rw [interpContextAppend, weakenContextInterp]
  exact M.resources.pcm.starIntro split (he a both.1) hg

theorem testFormulaInterp {G} (M : Scoped.SupportedModel S N) (env : Environment M.toModel G) (f : Fact S N G) (r) :
    interp M (testFormula f) env r <-> M.resources.discard r /\ f.Holds M.toScopedModel env := by
  cases f <;> rfl

theorem testLeftSound {G} {hist : World S N G} {Gamma : Context S N G} {C : Formula S N G}
    (f : Fact S N G) (premise : Valid (hist.assume f) Gamma C) : Valid hist (testFormula f :: Gamma) C := by
  intro M env legal r input
  let .intro x (.intro y (.intro join (.intro test rest))) := input
  have data := (testFormulaInterp M env f x).mp test
  exact interpStable M C env join data.1
    (premise M env (World.legalAssume M.toScopedModel hist f env legal data.2) y rest)

theorem atomEqSound {G} {hist : World S N G} {p : PredicateSymbol S}
    {args args' : (i : Fin p.arity) -> Term S G (p.domain i)} (related : AtomsEq hist p args args') :
    Valid hist [.atom p args] (.atom p args') := by
  intro M env legal r input
  rw [interpContextSingleton] at input
  have same : (fun i => (eval M.toModel) (args i) env) = (fun i => (eval M.toModel) (args' i) env) :=
    funext (fun i => (related i).sound M.toScopedModel env legal.1 legal.2)
  change ((M.predicate p).toFun (fun i => (eval M.toModel) (args' i) env)).predicate.toFun r
  change ((M.predicate p).toFun (fun i => (eval M.toModel) (args i) env)).predicate.toFun r at input
  rw [<- same]
  exact input

theorem absurdSound {G} {hist : World S N G} {Gamma : Context S N G} {C : Formula S N G}
    (p : hist.Inconsistent) : Valid hist Gamma C := by
  intro M env legal r input
  exact (p.refutes M.toScopedModel env legal.1 legal.2).elim

/-- Equality in a legal shared world identifies the whole typed argument
    environment. No resource assumptions are consumed to establish it. -/
theorem argumentEquality {G K} {w : World S N G} {args args' : Substitution S K G}
    (related : SubstitutionsEqual w args args') (M : Scoped.SupportedModel S N)
    (env : Environment M.toModel G) (legal : World.Legal M.toScopedModel w env) :
    substituteEnvironment M.toModel args env = substituteEnvironment M.toModel args' env := by
  apply environmentExt M.toModel
  intro s z
  simp only [substituteEnvironment, lookupPack]
  exact (related z).sound M.toScopedModel env legal.1 legal.2

theorem muRightSound {P G K} {w : World S N G} {b : Family S N P} {i : Slot P K} {args : Substitution S K G}
    {gamma : Context S N G} (premise : Valid w gamma (substituteFormula args ((b i).fill (definition b)))) :
    Valid w gamma (.mu b i args) := by
  intro M env legal r h
  have result := premise M env legal r h
  rw [interpSubstitution, Pattern.evaluateFill] at result
  have formal : @Eq ({J : List (Ty S.arity)} -> Slot P J -> Environment M.toModel J -> M.resources.pcm.Pred)
      (fun j => interp M (definition b j)) (fun j env => ((familyLeast M b j).toFun env).predicate.toFun) := by
    funext J j env
    simp only [definition, interp, substitutionIdentity]
  rw [formal, <- familyOperatorAgreement] at result
  have fixed := congrArg (fun p : ResourceValuation M P => p i) (familyLeastFixed M b)
  rw [fixed] at result
  exact result

theorem parameterLegal {K} (M : ScopedModel S N) (env : Environment M.toModel K) :
    World.Legal M (parameterWorld K) env := by
  refine .intro ?_ (fun _ mem => nomatch mem)
  induction K with
  | nil => trivial
  | cons s K ih => exact ih env.2

theorem muLeftSound {P G K} {w : World S N G} {b : Family S N P} {selected : Slot P K} {args args' : Substitution S K G}
    {i : Assignment S N P} {gamma : Context S N G} {c : Formula S N G}
    (step : forall {J} (j : Slot P J), Valid (parameterWorld J) [(b j).fill i] (i j))
    (related : SubstitutionsEqual w args args')
    (consumer : Valid w (substituteFormula args' (i selected) :: gamma) c) : Valid w (.mu b selected args :: gamma) c := by
  intro M env legal r input
  apply M.resources.pcm.starCases input
  intro x y join hx hy
  have induction : Kernel.Predicate.Family.Below M (familyLeast M b) (fun j => Formula.meaning M (i j)) :=
    familyLeastInduction M b (fun j => Formula.meaning M (i j)) (by
      intro J j formal resource h
      have eq : @Eq ({L : List (Ty S.arity)} -> Slot P L -> Environment M.toModel L -> M.resources.pcm.Pred)
          (fun k env => ((Formula.meaning M (i k)).toFun env).predicate.toFun) (fun k => interp M (i k)) := by
        funext L k env
        exact agreement M (i k) env
      rw [eq, <- Pattern.evaluateFill] at h
      rw [agreement]
      exact step j M formal (parameterLegal M.toScopedModel formal) resource (by rw [interpContextSingleton]; exact h))
  have invariant := induction selected (substituteEnvironment M.toModel args env) x hx
  rw [agreement, argumentEquality related M env legal] at invariant
  apply consumer M env legal r
  apply M.resources.pcm.starIntro join _ hy
  rw [interpSubstitution]
  exact invariant

theorem soundness {m : Mode} {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Context S N G} {C : Formula S N G}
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
  | muR _ ih => exact muRightSound ih
  | muL _ related _ ih jh => exact muLeftSound ih related jh
  | cut _ _ _ ih1 ih2 => exact cutSound ih1 ih2

end Lucifer.HigherOrder.Nominal.Inductive.Positive
