import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Derivation
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.SemanticContext
import Lucifer.HigherOrder.Nominal.Equational.Soundness

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Inductive.Kernel.Predicate (Valuation)
open Lucifer.Nominal (Cofinite existsFresh outsideAppend)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Independent validity over the original supported resource model class.
    Shared generic blocks use cofinite names fresh for the mixed environment.
    History-generated facts use the term projection of a legal mixed history. -/
def Valid {P G} (h : History S N P G) (g : Context S N P G) (c : Formula S N P G) : Prop :=
  forall (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G),
    Legal M h rho env -> forall r, interpContext M rho g env r -> interp M rho c env r

theorem identitySound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {A : Formula S N P G} : Valid hist [A] A := by
  intro M rho env legal r h
  rw [interpContextSingleton] at h
  exact h

theorem exchangeSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma Delta : Context S N P G} {C : Formula S N P G}
    (perm : Gamma.Perm Delta) (valid : Valid hist Gamma C) : Valid hist Delta C := by
  intro M rho env legal r h
  apply valid M rho env legal r
  rw [interpContextPerm M rho env perm]
  exact h

theorem oneRightSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} : Valid hist ([] : Context S N P G) (Formula.fixed .one) := by
  intro M rho env legal r h
  exact h

theorem oneLeftSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {C : Formula S N P G}
    (valid : Valid hist Gamma C) : Valid hist ((Formula.fixed .one) :: Gamma) C := by
  intro M rho env legal r h
  have hstable : M.resources.Stable (interpContext M rho Gamma env) := interpContextStable M rho Gamma env
  change M.resources.pcm.star M.resources.discard (interpContext M rho Gamma env) r at h
  have hr : interpContext M rho Gamma env r := by
    have eq := M.resources.discardStar hstable
    rw [eq] at h
    exact h
  exact valid M rho env legal r hr

theorem tensorRightSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma Delta : Context S N P G} {A B : Formula S N P G}
    (left : Valid hist Gamma A) (right : Valid hist Delta B) :
    Valid hist (Gamma ++ Delta) (Formula.tensor A B) := by
  intro M rho env legal r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  exact M.resources.pcm.starIntro join (left M rho env legal x hx) (right M rho env legal y hy)

theorem cutSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma Delta : Context S N P G} {A C : Formula S N P G}
    (producer : Valid hist Gamma A) (consumer : Valid hist (A :: Delta) C) :
    Valid hist (Gamma ++ Delta) C := by
  intro M rho env legal r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  have ha := producer M rho env legal x hx
  have hconsumer : interpContext M rho (A :: Delta) env r := by
    change M.resources.pcm.star (interp M rho A env) (interpContext M rho Delta env) r
    exact M.resources.pcm.starIntro join ha hy
  exact consumer M rho env legal r hconsumer

theorem promoteSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A : Formula S N P G}
    (reusable : Reusable Gamma) (premise : Valid hist Gamma A) :
    Valid hist Gamma (Formula.bang A) := by
  intro M rho env legal r h
  exact M.resources.bangGreatest (interpContextPersistent M rho Gamma env reusable)
    (fun x hx => premise M rho env legal x hx) r h

theorem derelictSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G}
    (premise : Valid hist (A :: Gamma) C) : Valid hist (Formula.bang A :: Gamma) C := by
  intro M rho env legal r h
  change M.resources.pcm.star (M.resources.bang (interp M rho A env)) (interpContext M rho Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  exact premise M rho env legal r (M.resources.pcm.starIntro join (M.resources.derelict ha) hg)

theorem weakenSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G}
    (premise : Valid hist Gamma C) : Valid hist (Formula.bang A :: Gamma) C := by
  intro M rho env legal r h
  change M.resources.pcm.star (M.resources.bang (interp M rho A env)) (interpContext M rho Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have discardX := (M.resources.bangPersistent _).drop ha
  have stable : M.resources.Stable (interpContext M rho Gamma env) := interpContextStable M rho Gamma env
  exact premise M rho env legal r (stable join discardX hg)

theorem withRightSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G}
    (left : Valid hist Gamma A) (right : Valid hist Gamma B) : Valid hist Gamma (Formula.conj A B) := by
  intro M rho env legal r h
  exact And.intro (left M rho env legal r h) (right M rho env legal r h)

theorem withLeftOneSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G}
    (premise : Valid hist (A :: Gamma) C) : Valid hist (Formula.conj A B :: Gamma) C := by
  intro M rho env legal r h
  change M.resources.pcm.star (fun q => And (interp M rho A env q) (interp M rho B env q))
    (interpContext M rho Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M rho env legal r (M.resources.pcm.starIntro join hab.1 hg)

theorem withLeftTwoSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G}
    (premise : Valid hist (B :: Gamma) C) : Valid hist (Formula.conj A B :: Gamma) C := by
  intro M rho env legal r h
  change M.resources.pcm.star (fun q => And (interp M rho A env q) (interp M rho B env q))
    (interpContext M rho Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M rho env legal r (M.resources.pcm.starIntro join hab.2 hg)

theorem plusRightOneSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G}
    (premise : Valid hist Gamma A) : Valid hist Gamma (Formula.plus A B) := by
  intro M rho env legal r h
  exact Or.inl (premise M rho env legal r h)

theorem plusRightTwoSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G}
    (premise : Valid hist Gamma B) : Valid hist Gamma (Formula.plus A B) := by
  intro M rho env legal r h
  exact Or.inr (premise M rho env legal r h)

theorem plusLeftSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G}
    (left : Valid hist (A :: Gamma) C) (right : Valid hist (B :: Gamma) C) :
    Valid hist (Formula.plus A B :: Gamma) C := by
  intro M rho env legal r h
  change M.resources.pcm.star (fun q => Or (interp M rho A env q) (interp M rho B env q))
    (interpContext M rho Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  cases hab with
  | inl ha => exact left M rho env legal r (M.resources.pcm.starIntro join ha hg)
  | inr hb => exact right M rho env legal r (M.resources.pcm.starIntro join hb hg)

theorem topRightSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} : Valid hist Gamma (Formula.fixed .top) := by
  intro M rho env legal r h
  trivial

theorem zeroLeftSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {C : Formula S N P G} :
    Valid hist ((Formula.fixed .zero) :: Gamma) C := by
  intro M rho env legal r h
  change M.resources.pcm.star (fun _ => False) (interpContext M rho Gamma env) r at h
  exact M.resources.pcm.starCases h (fun _ _ _ hz _ => hz.elim)

theorem tensorLeftSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G}
    (premise : Valid hist (A :: B :: Gamma) C) :
    Valid hist (Formula.tensor A B :: Gamma) C := by
  intro M rho env legal r h
  change M.resources.pcm.star (M.resources.pcm.star (interp M rho A env) (interp M rho B env))
    (interpContext M rho Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro ab rest joinOuter hab hrest
  apply M.resources.pcm.starCases hab
  intro a b joinInner ha hb
  cases M.resources.pcm.reassoc joinInner joinOuter with
  | intro brest hjoins =>
    cases hjoins with
    | intro joinBR joinA =>
      apply premise M rho env legal r
      change M.resources.pcm.star (interp M rho A env)
        (M.resources.pcm.star (interp M rho B env) (interpContext M rho Gamma env)) r
      exact M.resources.pcm.starIntro joinA ha (M.resources.pcm.starIntro joinBR hb hrest)

theorem lolliRightSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G}
    (premise : Valid hist (A :: Gamma) B) : Valid hist Gamma (Formula.lolli A B) := by
  intro M rho env legal r h x result join hx
  have combined := M.resources.pcm.starIntro join hx h
  have body := premise M rho env legal result combined
  exact body

theorem lolliLeftSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma Delta : Context S N P G} {A B C : Formula S N P G}
    (produce : Valid hist Gamma A) (consume : Valid hist (B :: Delta) C) :
    Valid hist (Formula.lolli A B :: Gamma ++ Delta) C := by
  intro M rho env legal r h
  rw [interpContextAppend] at h
  simp only [interpContext] at h
  change M.resources.pcm.star
    (M.resources.pcm.star (M.resources.pcm.wand (interp M rho A env) (interp M rho B env))
      (interpContext M rho Gamma env)) (interpContext M rho Delta env) r at h
  apply M.resources.pcm.starCases h
  intro fgdelta d joinOuter hfgdelta hdelta
  apply M.resources.pcm.starCases hfgdelta
  intro f g joinFG hfun hgamma
  have ha := produce M rho env legal g hgamma
  have hb := hfun g fgdelta (M.resources.pcm.comm joinFG) ha
  have hconsume : interpContext M rho (B :: Delta) env r := by
    change M.resources.pcm.star (interp M rho B env) (interpContext M rho Delta env) r
    exact M.resources.pcm.starIntro joinOuter hb hdelta
  exact consume M rho env legal r hconsume

theorem contractSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G}
    (premise : Valid hist (Formula.bang A :: Formula.bang A :: Gamma) C) :
    Valid hist (Formula.bang A :: Gamma) C := by
  intro M rho env legal r h
  change M.resources.pcm.star (M.resources.bang (interp M rho A env))
    (interpContext M rho Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y joinOuter hBang hGamma
  apply M.resources.pcm.starCases ((M.resources.bangPersistent _).copy hBang)
  intro x1 x2 joinCopy h1 h2
  cases M.resources.pcm.reassoc joinCopy joinOuter with
  | intro x2y hjoins =>
    cases hjoins with
    | intro join2y join1 =>
      apply premise M rho env legal r
      change M.resources.pcm.star (M.resources.bang (interp M rho A env))
        (M.resources.pcm.star (M.resources.bang (interp M rho A env)) (interpContext M rho Gamma env)) r
      exact M.resources.pcm.starIntro join1 h1 (M.resources.pcm.starIntro join2y h2 hGamma)

theorem allRightSound {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
    (premise : Valid (.ordinary s h) (weakenTerm s g) a) : Valid h g (.all s a) := by
  intro M rho env legal r hg value
  apply premise M rho (value,env) legal r
  rw [termWeakenContext]
  exact hg

theorem allLeftSound {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
    {c : Formula S N P G} (t : Term S G s) (premise : Valid h (a.instantiateTerm t :: g) c) :
    Valid h (.all s a :: g) c := by
  intro M rho env legal r hg
  apply M.resources.pcm.starCases hg
  intro x y join ha rest
  apply premise M rho env legal r
  apply M.resources.pcm.starIntro join _ rest
  rw [termInstantiateMeaning]
  exact ha (eval M.toModel t env)

theorem exRightSound {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
    (t : Term S G s) (premise : Valid h g (a.instantiateTerm t)) : Valid h g (.ex s a) := by
  intro M rho env legal r hg
  refine .intro (eval M.toModel t env) ?_
  have p := premise M rho env legal r hg
  rw [termInstantiateMeaning] at p
  exact p

theorem exLeftSound {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
    {c : Formula S N P G} (premise : Valid (.ordinary s h) (a :: weakenTerm s g)
      (c.substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s))) : Valid h (.ex s a :: g) c := by
  intro M rho env legal r hg
  apply M.resources.pcm.starCases hg
  intro x y join hex rest
  let .intro value body := hex
  have p := premise M rho (value,env) legal r
  rw [termWeakenMeaning] at p
  apply p
  apply M.resources.pcm.starIntro join body
  rw [termWeakenContext]
  exact rest

theorem allPredicateRightSound {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
    (premise : Valid (.predicate K h) (weakenPredicate K g) a) : Valid h g (.allPred K a) := by
  intro M rho env legal r hg value
  apply premise M (cons value rho) env legal r
  rw [predicateWeakenContext]
  exact hg

theorem allPredicateLeftSound {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
    {c : Formula S N P G} (value : Formula S N P (K ++ G))
    (premise : Valid h (a.instantiatePredicate value :: g) c) : Valid h (.allPred K a :: g) c := by
  intro M rho env legal r hg
  apply M.resources.pcm.starCases hg
  intro x y join ha rest
  exact premise M rho env legal r
    (M.resources.pcm.starIntro join (a.allPredEliminate M value rho env x ha) rest)

theorem exPredicateRightSound {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
    (value : Formula S N P (K ++ G)) (premise : Valid h g (a.instantiatePredicate value)) : Valid h g (.exPred K a) := by
  intro M rho env legal r hg
  exact a.exPredIntroduce M value rho env r (premise M rho env legal r hg)

theorem exPredicateLeftSound {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
    {c : Formula S N P G} (premise : Valid (.predicate K h) (a :: weakenPredicate K g)
      (c.rename (fun i => .there i))) : Valid h (.exPred K a :: g) c := by
  intro M rho env legal r hg
  apply M.resources.pcm.starCases hg
  intro x y join hex rest
  let .intro value body := hex
  have p := premise M (cons value rho) env legal r
  rw [predicateWeakenMeaning] at p
  apply p
  apply M.resources.pcm.starIntro join body
  rw [predicateWeakenContext]
  exact rest

/-- A common name is chosen only after fixing all splits in the context.
    The finite union of exceptional sets retains every resource occurrence. -/
theorem contextCofinite {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} (M : Scoped.SupportedModel S N) (rho : Valuation M P) (s : (Ty S.arity))
    (allowed : List.Mem s N) (bodies : Context S N P (s :: G))
    (env : Environment M.toModel G) {r}
    (input : interpContext M rho (bodies.map (Formula.nabla s allowed)) env r) :
    Cofinite (fun a => interpContext M rho bodies
      ((M.domain s allowed).atom a,env) r) := by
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

theorem blockRightSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {s : (Ty S.arity)} {allowed : List.Mem s N}
    {bodies : Context S N P (s :: G)} {Gamma : Context S N P G}
    {B : Formula S N P (s :: G)}
    (premise : Valid (.fresh s allowed hist) (bodies ++ weakenTerm s Gamma) B) :
    Valid hist (bodies.map (Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B) := by
  intro M rho env legal r input
  rw [interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M rho s allowed bodies env hb
  let .intro F hf := PredicateWorld.cofiniteLegal M allowed legal
  refine .intro (E ++ F) (fun a fresh => ?_)
  have both := outsideAppend.mp fresh
  apply premise M rho ((M.domain s allowed).atom a,env) (hf a both.2) r
  rw [interpContextAppend, termWeakenContext]
  exact M.resources.pcm.starIntro split (he a both.1) hg

theorem blockLeftSound {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {hist : History S N P G} {s : (Ty S.arity)} {allowed : List.Mem s N}
    {bodies : Context S N P (s :: G)} {Gamma : Context S N P G}
    {C : Formula S N P G}
    (premise : Valid (.fresh s allowed hist) (bodies ++ weakenTerm s Gamma) (C.substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s))) :
    Valid hist (bodies.map (Formula.nabla s allowed) ++ Gamma) C := by
  intro M rho env legal r input
  rw [interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M rho s allowed bodies env hb
  let .intro F hf := PredicateWorld.cofiniteLegal M allowed legal
  let .intro a fresh := existsFresh (E ++ F)
  have both := outsideAppend.mp fresh
  have body := premise M rho ((M.domain s allowed).atom a,env) (hf a both.2) r
  rw [termWeakenMeaning] at body
  apply body
  rw [interpContextAppend, termWeakenContext]
  exact M.resources.pcm.starIntro split (he a both.1) hg

theorem factRightSound {P G} {h : History S N P G} {g : Context S N P G} {f : Equational.Fact S N G}
    (fact : HistoryProves h f) (premise : Valid h g (.fixed .one)) : Valid h g (.fact f) := by
  intro M rho env legal r input
  apply (factMeaning M rho env f r).mpr
  exact .intro (premise M rho env legal r input)
    (fact.sound M.toScopedModel env (legalTerms M h rho env legal) (fun _ member => nomatch member))

theorem factLeftSound {P G} {h : History S N P G} {g : Context S N P G} {c}
    (f : Equational.Fact S N G) (premise : Valid h g c) : Valid h (.fact f :: g) c := by
  intro M rho env legal r input
  apply M.resources.pcm.starCases input
  intro x y split hx hy
  have discard := ((factMeaning M rho env f x).mp hx).1
  have context : M.resources.pcm.star M.resources.discard (interpContext M rho g env) r :=
    M.resources.pcm.starIntro split discard hy
  rw [M.resources.discardStar (interpContextStable M rho g env)] at context
  exact premise M rho env legal r context

theorem contractFactSound {P G} {h : History S N P G} {g : Context S N P G} {c}
    (f : Equational.Fact S N G) (premise : Valid h (.fact f :: .fact f :: g) c) :
    Valid h (.fact f :: g) c := by
  intro M rho env legal r input
  apply M.resources.pcm.starCases input
  intro x y outer hx hy
  apply M.resources.pcm.starCases ((factPersistent M rho env f).copy hx)
  intro a b split ha hb
  let .intro by' (.intro inner combined) := M.resources.pcm.reassoc split outer
  exact premise M rho env legal r
    (M.resources.pcm.starIntro combined ha (M.resources.pcm.starIntro inner hb hy))

theorem factContextMeaning {P G} (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (fs : List (Equational.Fact S N G)) {r}
    (input : interpContext M rho (fs.map Formula.fact) env r) :
    M.resources.discard r /\ forall f, List.Mem f fs -> f.Holds M.toScopedModel env := by
  induction fs generalizing r with
  | nil => exact .intro input (fun _ member => nomatch member)
  | cons f fs ih =>
    apply M.resources.pcm.starCases input
    intro x y split hx hy
    have first := (factMeaning M rho env f x).mp hx
    have rest := ih hy
    refine .intro (M.resources.discardPersistent.stable split first.1 rest.1) ?_
    intro a member
    cases member with
    | head => exact first.2
    | tail _ mem => exact rest.2 a mem

theorem factsSound {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)} {f}
    (pf : Equational.Entails h.terms fs f) : Valid h (fs.map Formula.fact) (.fact f) := by
  intro M rho env legal r input
  have facts := factContextMeaning M rho env fs input
  exact (factMeaning M rho env f r).mpr (.intro facts.1
    (pf.sound M.toScopedModel env (legalTerms M h rho env legal) facts.2))

theorem absurdFactsSound {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
    (pf : Equational.Inconsistent h.terms fs) (g : Context S N P G) (c) : Valid h (fs.map Formula.fact ++ g) c := by
  intro M rho env legal r input
  rw [interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hx hy
  exact (pf.refutes M.toScopedModel env (legalTerms M h rho env legal)
    (factContextMeaning M rho env fs hx).2).elim

theorem InstanceEquality.meaning {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {a b : Formula S N P G}
    (eq : InstanceEquality h fs a b) (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (legal : Legal M h rho env)
    (facts : forall f, List.Mem f fs -> f.Holds M.toScopedModel env) :
    interp M rho a env = interp M rho b env := by
  cases eq with
  | substitute body sigma tau labels related =>
    change ((body.substitute sigma).replace labels).interp M rho env =
      ((body.substitute tau).replace labels).interp M rho env
    rw [Formula.interpReplace, Formula.interpReplace, Formula.interpSubstitution, Formula.interpSubstitution]
    have environments : substituteEnvironment M.toModel sigma env = substituteEnvironment M.toModel tau env := by
      apply environmentExt M.toModel
      intro s v
      simp only [substituteEnvironment, lookupPack]
      exact (related v).sound M.toScopedModel env (legalTerms M h rho env legal) facts
    rw [environments]

theorem rewriteSound {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
    {g : Context S N P G} {a b : Formula S N P G} (eq : InstanceEquality h fs a b)
    (premise : Valid h g a) : Valid h (fs.map Formula.fact ++ g) b := by
  intro M rho env legal r input
  rw [interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hx hy
  have facts := factContextMeaning M rho env fs hx
  have context : M.resources.pcm.star M.resources.discard (interpContext M rho g env) r :=
    M.resources.pcm.starIntro split facts.1 hy
  rw [M.resources.discardStar (interpContextStable M rho g env)] at context
  rw [<- eq.meaning M rho env legal facts.2]
  exact premise M rho env legal r context

/-- Soundness for every rule of the development binding core, including
    arbitrary impredicative predicate instantiation and cut. This proof is
    independent of candidate interpretation and cut elimination. -/
theorem soundness {mode : Mode} {P G} {h : History S N P G} {g c} (p : Derives mode h g c) : Valid h g c := by
  induction p with
  | id => exact identitySound
  | exchange perm _ ih => exact exchangeSound perm ih
  | oneR => exact oneRightSound
  | oneL _ ih => exact oneLeftSound ih
  | factR fact _ ih => exact factRightSound fact ih
  | factL fact _ ih => exact factLeftSound fact ih
  | facts pf => exact factsSound pf
  | contractFact fact _ ih => exact contractFactSound fact ih
  | absurdFacts pf => exact absurdFactsSound pf _ _
  | rewrite eq _ ih => exact rewriteSound eq ih
  | tensorR _ _ ih jh => exact tensorRightSound ih jh
  | tensorL _ ih => exact tensorLeftSound ih
  | lolliR _ ih => exact lolliRightSound ih
  | lolliL _ _ ih jh => exact lolliLeftSound ih jh
  | withR _ _ ih jh => exact withRightSound ih jh
  | withL1 _ ih => exact withLeftOneSound ih
  | withL2 _ ih => exact withLeftTwoSound ih
  | plusR1 _ ih => exact plusRightOneSound ih
  | plusR2 _ ih => exact plusRightTwoSound ih
  | plusL _ _ ih jh => exact plusLeftSound ih jh
  | topR => exact topRightSound
  | zeroL => exact zeroLeftSound
  | promote reusable _ ih => exact promoteSound reusable ih
  | derelict _ ih => exact derelictSound ih
  | weaken _ ih => exact weakenSound ih
  | contract _ ih => exact contractSound ih
  | allR _ ih => exact allRightSound ih
  | allL t _ ih => exact allLeftSound t ih
  | exR t _ ih => exact exRightSound t ih
  | exL _ ih => exact exLeftSound ih
  | allPredR _ ih => exact allPredicateRightSound ih
  | allPredL value _ ih => exact allPredicateLeftSound value ih
  | exPredR value _ ih => exact exPredicateRightSound value ih
  | exPredL _ ih => exact exPredicateLeftSound ih
  | blockR _ ih => exact blockRightSound ih
  | blockL _ ih => exact blockLeftSound ih
  | cut _ _ _ ih jh => exact cutSound ih jh

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
