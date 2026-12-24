import Lucifer.HigherOrder.Nominal.Equational.Transport
import Lucifer.Metatheory.Occurrence
import Lucifer.HigherOrder.Nominal.Equational.Atomic

/-! Scoped.Context S N permutation helpers for higher-order nominal cut reductions. These operate
    on typed formula contexts without unfolding the formula syntax. -/
namespace Lucifer.HigherOrder.Nominal.Equational.Reduction
open Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

open Lucifer.Occurrence

/-- A producer can be cut into any substitution instance of a consumer. -/
def Substitutes {G : List (Ty S.arity)} (hist : World S N G) (Gamma : Scoped.Context S N G) (A : Scoped.Formula S N G) : Prop :=
  forall {H : List (Ty S.arity)} {target : World S N H} (sigma : Substitution S G H),
    Admissible hist target sigma -> forall {D : Scoped.Context S N H} {C : Scoped.Formula S N H},
    Derives .free target (Scoped.substituteFormula sigma A :: D) C ->
    Derives .free target (substituteContext sigma Gamma ++ D) C

theorem identitySubstitutes {G : List (Ty S.arity)} {hist : World S N G} {A : Scoped.Formula S N G} : Substitutes hist [A] A := by
  intro H target sigma legal D C e
  exact e

@[simp] theorem substituteContextAppend {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (Gamma Delta : Scoped.Context S N G) :
    substituteContext sigma (Gamma ++ Delta) =
      substituteContext sigma Gamma ++ substituteContext sigma Delta := by
  simp [substituteContext]

def extendTargetSubstitution {G H : List (Ty S.arity)} (sigma : Substitution S G H) (s : (Ty S.arity)) :
    Substitution S G (s :: H) :=
  composeSubstitution sigma (weakeningSubstitution s)

@[simp] theorem substituteExtendTarget {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (s : (Ty S.arity)) (A : Scoped.Formula S N G) :
    Scoped.substituteFormula (extendTargetSubstitution sigma s) A =
      Scoped.weakenFormula s (Scoped.substituteFormula sigma A) := by
  unfold extendTargetSubstitution Scoped.weakenFormula
  exact (Scoped.substituteFormulaComposition sigma (weakeningSubstitution s) A).symm

@[simp] theorem contextSubstituteExtendTarget {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (s : (Ty S.arity)) (Gamma : Scoped.Context S N G) :
    substituteContext (extendTargetSubstitution sigma s) Gamma =
      Scoped.weakenContext s (substituteContext sigma Gamma) := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [substituteContext, List.map_cons]
    rw [substituteExtendTarget]
    exact congrArg (List.cons (Scoped.weakenFormula s (Scoped.substituteFormula sigma A))) ih

@[simp] theorem substituteContextComposition {G H K : List (Ty S.arity)}
    (sigma : Substitution S G H) (tau : Substitution S H K) (Gamma : Scoped.Context S N G) :
    substituteContext tau (substituteContext sigma Gamma) =
      substituteContext (composeSubstitution sigma tau) Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    change Scoped.substituteFormula tau (Scoped.substituteFormula sigma A) ::
        substituteContext tau (substituteContext sigma Gamma) =
      Scoped.substituteFormula (composeSubstitution sigma tau) A ::
        substituteContext (composeSubstitution sigma tau) Gamma
    rw [Scoped.substituteFormulaComposition, ih]

private inductive TestTruth {G} (hist : World S N G) : Scoped.Formula S N G -> Prop where
  | equal {s} {t u : Term S G s} : hist.Proves (.equal t u) -> TestTruth hist (.equal t u)
  | fresh {s t} {allowed : List.Mem s N} {n : Term S G s} {v : Term S G t} :
      hist.Proves (.fresh allowed n v) -> TestTruth hist (.fresh s allowed n v)

private theorem testNotBang {G} (f : Fact S N G) (X : Scoped.Formula S N G) :
    Not (testFormula f = .bang X) := by cases f <;> intro eq <;> cases eq

private def PrincipalAt {G : List (Ty S.arity)} (hist : World S N G) (Gamma : Scoped.Context S N G) : Scoped.Formula S N G -> Prop
  | .atom _ _ | .top => True
  | A@(.equal _ _) | A@(.fresh _ _ _ _) =>
      forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G},
        (TestTruth hist A -> CutFree hist D C) -> CutFree hist (Gamma ++ D) C
  | .one => forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G},
      CutFree hist D C -> CutFree hist (Gamma ++ D) C
  | .tensor A B => forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G},
      CutFree hist (A :: B :: D) C -> CutFree hist (Gamma ++ D) C
  | .lolli A B => forall {V D : Scoped.Context S N G} {C : Scoped.Formula S N G},
      CutFree hist V A -> CutFree hist (B :: D) C -> CutFree hist (Gamma ++ (V ++ D)) C
  | .conj A B =>
      (forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G},
        CutFree hist (A :: D) C -> CutFree hist (Gamma ++ D) C) /\
      (forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G},
        CutFree hist (B :: D) C -> CutFree hist (Gamma ++ D) C)
  | .plus A B => forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G},
      CutFree hist (A :: D) C -> CutFree hist (B :: D) C -> CutFree hist (Gamma ++ D) C
  | .zero => forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G}, CutFree hist (Gamma ++ D) C
  | .bang _ => False
  | .all s A => forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G} (term : Term S G s),
      CutFree hist (Scoped.instantiate s term A :: D) C -> CutFree hist (Gamma ++ D) C
  | .ex s A => forall {D : Scoped.Context S N G} {C : Scoped.Formula S N G},
      CutFree (.ordinary s hist) (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A) :: Scoped.weakenContext s D)
        (Scoped.weakenFormula s C) -> CutFree hist (Gamma ++ D) C
  | .nabla s allowed A =>
      (forall {Xi : Scoped.Context S N (s :: G)} {D : Scoped.Context S N G} {C : Scoped.Formula S N G},
        CutFree (.fresh s allowed hist) (A :: Xi ++ Scoped.weakenContext s D) (Scoped.weakenFormula s C) ->
        CutFree hist (Gamma ++ (Xi.map (Scoped.Formula.nabla s allowed) ++ D)) C) /\
      (forall {Xi : Scoped.Context S N (s :: G)} {D : Scoped.Context S N G} {B : Scoped.Formula S N (s :: G)},
        CutFree (.fresh s allowed hist) (A :: Xi ++ Scoped.weakenContext s D) B ->
        CutFree hist (Gamma ++ (Xi.map (Scoped.Formula.nabla s allowed) ++ D)) (.nabla s allowed B))

private theorem testPrincipal {G} {hist : World S N G} {Gamma D : Scoped.Context S N G}
    {C : Scoped.Formula S N G} (f : Fact S N G) (red : PrincipalAt hist Gamma (testFormula f))
    (use : hist.Proves f -> CutFree hist D C) : CutFree hist (Gamma ++ D) C := by
  cases f with
  | equal t u => exact red (fun truth => by cases truth with | equal p => exact use p)
  | fresh allowed n v => exact red (fun truth => by cases truth with | fresh p => exact use p)

private def Principal {G : List (Ty S.arity)} (hist : World S N G) (Gamma : Scoped.Context S N G) (A : Scoped.Formula S N G) : Prop :=
  forall {H : List (Ty S.arity)} {target : World S N H} (sigma : Substitution S G H),
    Admissible hist target sigma -> PrincipalAt target (substituteContext sigma Gamma) (Scoped.substituteFormula sigma A)

private theorem atomPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G}
    {p : PredicateSymbol S} {args : (i : Fin p.arity) -> Term S G (p.domain i)} :
    Principal hist Gamma (.atom p args) := by
  intro H target sigma legal
  trivial

private theorem topPrincipal {G : List (Ty S.arity)} {hist : World S N G} (Gamma : Scoped.Context S N G) :
    Principal hist Gamma (Scoped.Formula.top : Scoped.Formula S N G) := by
  intro H target sigma legal
  trivial

private theorem oneRightPrincipal {G : List (Ty S.arity)} {hist : World S N G} :
    Principal hist ([] : Scoped.Context S N G) (Scoped.Formula.one : Scoped.Formula S N G) := by
  intro H target sigma legal
  intro D C e
  exact e

private theorem zeroLeftPrincipal {G : List (Ty S.arity)} {hist : World S N G} (Gamma : Scoped.Context S N G) :
    Principal hist (Scoped.Formula.zero :: Gamma) (Scoped.Formula.zero : Scoped.Formula S N G) := by
  intro H target sigma legal
  intro D C
  exact .zeroL

private theorem cutsBelowSubstitution {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    {A : Scoped.Formula S N G} (smaller : CutsBelow S N (Scoped.formulaSize A)) :
    CutsBelow S N (Scoped.formulaSize (Scoped.substituteFormula sigma A)) := by
  intro K hist D B C Gamma hsize producer consumer
  have hsize' : Scoped.formulaSize B < Scoped.formulaSize A := by
    simpa only [Scoped.substituteFormulaSize] using hsize
  exact smaller hsize' producer consumer

private theorem allProducerPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {A : Scoped.Formula S N (s :: G)}
    (producer : CutFree (.ordinary s hist) (Scoped.weakenContext s Gamma) A)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.all s A))) :
    Principal hist Gamma (Scoped.Formula.all s A) := by
  intro H target sigma legal
  have bodyProducer := substituteWith producer (liftSubstitution s sigma) (legal.liftOrdinary s)
  rw [substituteWeakeningContext] at bodyProducer
  have smaller' : CutsBelow S N
      (Scoped.formulaSize (Scoped.substituteFormula sigma (Scoped.Formula.all s A))) :=
    @cutsBelowSubstitution S N G H sigma (Scoped.Formula.all s A) smaller
  intro D C term consumer
  exact Lucifer.HigherOrder.Nominal.Equational.allPrincipalReduction term bodyProducer consumer smaller'

private theorem exProducerPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {A : Scoped.Formula S N (s :: G)} (term : Term S G s)
    (producer : CutFree hist Gamma (Scoped.instantiate s term A))
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.ex s A))) :
    Principal hist Gamma (Scoped.Formula.ex s A) := by
  intro H target sigma legal
  have producer' := substituteWith producer sigma legal
  have smaller' : CutsBelow S N
      (Scoped.formulaSize (Scoped.substituteFormula sigma (Scoped.Formula.ex s A))) :=
    @cutsBelowSubstitution S N G H sigma (Scoped.Formula.ex s A) smaller
  intro D C consumer
  have producer'' : CutFree target (substituteContext sigma Gamma)
      (Scoped.instantiate s (substitute sigma term) (Scoped.substituteFormula (liftSubstitution s sigma) A) ) := by
    simpa only [Scoped.substituteInstantiate] using producer'
  exact Lucifer.HigherOrder.Nominal.Equational.exPrincipalReduction (substitute sigma term) producer'' consumer smaller'

private theorem blockProducerPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {bodies : Scoped.Context S N (s :: G)} {A : Scoped.Formula S N (s :: G)}
    (producer : CutFree (.fresh s allowed hist) (bodies ++ Scoped.weakenContext s Gamma) A)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.nabla s allowed A))) :
    Principal hist (bodies.map (Scoped.Formula.nabla s allowed) ++ Gamma) (Scoped.Formula.nabla s allowed A) := by
  intro H target sigma legal
  let Ps := substituteContext (liftSubstitution s sigma) bodies
  let W := substituteContext sigma Gamma
  have body : CutFree (.fresh s allowed target) (Ps ++ Scoped.weakenContext s W) (Scoped.substituteFormula (liftSubstitution s sigma) A) := by
    have h := substituteWith producer (liftSubstitution s sigma) (legal.liftFresh s allowed)
    rw [substituteContextAppend, substituteWeakeningContext] at h
    exact h
  have bound : Scoped.formulaSize (Scoped.substituteFormula (liftSubstitution s sigma) A) <
      Scoped.formulaSize (Scoped.Formula.nabla s allowed A) := by rw [Scoped.substituteFormulaSize]; simp [Scoped.formulaSize]
  have rearrange {Xi : Scoped.Context S N (s :: H)} {D : Scoped.Context S N H} {B : Scoped.Formula S N (s :: H)}
      (use : CutFree (.fresh s allowed target) (Scoped.substituteFormula (liftSubstitution s sigma) A :: Xi ++ Scoped.weakenContext s D) B) :
      CutFree (.fresh s allowed target) ((Ps ++ Xi) ++ Scoped.weakenContext s (W ++ D)) B := by
    have reduced := smaller bound body use
    simp only [List.append_assoc, Scoped.weakenContext] at reduced
    simp only [List.append_assoc, Scoped.weakenContext, List.map_append]
    exact .exchange ((List.perm_append_comm_assoc _ _ _).append_left Ps) reduced
  have resultPerm (Xi : Scoped.Context S N (s :: H)) (D : Scoped.Context S N H) :
      ((Ps ++ Xi).map (Scoped.Formula.nabla s allowed) ++ (W ++ D)).Perm
        (substituteContext sigma (bodies.map (Scoped.Formula.nabla s allowed) ++ Gamma) ++
          (Xi.map (Scoped.Formula.nabla s allowed) ++ D)) := by
    rw [substituteContextAppend, substituteNablaContext]
    simp only [List.map_append, List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _
  constructor
  . intro Xi D C use
    exact .exchange (resultPerm Xi D) (.blockL (rearrange use))
  . intro Xi D B use
    exact .exchange (resultPerm Xi D) (.blockR (rearrange use))

private theorem nablaProducerPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {A : Scoped.Formula S N (s :: G)}
    (producer : CutFree (.fresh s allowed hist) (Scoped.weakenContext s Gamma) A)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.nabla s allowed A))) :
    Principal hist Gamma (Scoped.Formula.nabla s allowed A) :=
  blockProducerPrincipal (bodies := []) producer smaller

private theorem genericProducerPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {s : (Ty S.arity)}
    {allowed : List.Mem s N} {F A : Scoped.Formula S N (s :: G)}
    (producer : CutFree (.fresh s allowed hist) (F :: Scoped.weakenContext s Gamma) A)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.nabla s allowed A))) :
    Principal hist (Scoped.Formula.nabla s allowed F :: Gamma) (Scoped.Formula.nabla s allowed A) :=
  blockProducerPrincipal (bodies := [F]) producer smaller

private theorem tensorPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma Delta : Scoped.Context S N G}
    {A B : Scoped.Formula S N G} (left : CutFree hist Gamma A) (right : CutFree hist Delta B)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.tensor A B))) :
    Principal hist (Gamma ++ Delta) (Scoped.Formula.tensor A B) := by
  intro H target sigma legal D C consumer
  have left' := substituteWith left sigma legal
  have right' := substituteWith right sigma legal
  have parentSize :
      Scoped.formulaSize (Scoped.Formula.tensor (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B)) =
        Scoped.formulaSize (Scoped.Formula.tensor A B) := by
    simpa [Scoped.substituteFormula] using
      (Scoped.substituteFormulaSize sigma (A := Scoped.Formula.tensor A B))
  have smallerLeft :
      Scoped.formulaSize (Scoped.substituteFormula sigma A) <
        Scoped.formulaSize (Scoped.Formula.tensor (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B)) := by
    calc
      Scoped.formulaSize (Scoped.substituteFormula sigma A) = Scoped.formulaSize A := Scoped.substituteFormulaSize sigma
      _ < Scoped.formulaSize (Scoped.Formula.tensor A B) := tensorLeftSmaller A B
      _ = Scoped.formulaSize (Scoped.Formula.tensor (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B)) :=
        parentSize.symm
  have smallerRight :
      Scoped.formulaSize (Scoped.substituteFormula sigma B) <
        Scoped.formulaSize (Scoped.Formula.tensor (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B)) := by
    calc
      Scoped.formulaSize (Scoped.substituteFormula sigma B) = Scoped.formulaSize B := Scoped.substituteFormulaSize sigma
      _ < Scoped.formulaSize (Scoped.Formula.tensor A B) := tensorRightSmaller A B
      _ = Scoped.formulaSize (Scoped.Formula.tensor (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B)) :=
        parentSize.symm
  have smaller' : CutsBelow S N
      (Scoped.formulaSize (Scoped.Formula.tensor (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B))) := by
    rw [parentSize]
    exact smaller
  have afterRight := smaller' smallerRight right'
    (.exchange (.swap _ _ _) consumer)
  have afterLeft := smaller' smallerLeft left' (.exchange List.perm_middle afterRight)
  simpa only [substituteContextAppend, List.append_assoc] using afterLeft


private theorem withPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (left : CutFree hist Gamma A) (right : CutFree hist Gamma B)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.conj A B))) :
    Principal hist Gamma (Scoped.Formula.conj A B) := by
  intro H target sigma legal
  have left' := substituteWith left sigma legal
  have right' := substituteWith right sigma legal
  have smaller' : CutsBelow S N
      (Scoped.formulaSize (Scoped.substituteFormula sigma (Scoped.Formula.conj A B))) :=
    @cutsBelowSubstitution S N G H sigma (Scoped.Formula.conj A B) smaller
  constructor
  . intro D C consumer
    exact smaller' (conjLeftSmaller (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B))
      left' consumer
  . intro D C consumer
    exact smaller' (conjRightSmaller (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B))
      right' consumer

private theorem plusLeftPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (producer : CutFree hist Gamma A)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.plus A B))) :
    Principal hist Gamma (Scoped.Formula.plus A B) := by
  intro H target sigma legal
  have producer' := substituteWith producer sigma legal
  have smaller' : CutsBelow S N
      (Scoped.formulaSize (Scoped.substituteFormula sigma (Scoped.Formula.plus A B))) :=
    @cutsBelowSubstitution S N G H sigma (Scoped.Formula.plus A B) smaller
  intro D C left right
  exact smaller' (plusLeftSmaller (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B))
    producer' left

private theorem plusRightPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (producer : CutFree hist Gamma B)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.plus A B))) :
    Principal hist Gamma (Scoped.Formula.plus A B) := by
  intro H target sigma legal
  have producer' := substituteWith producer sigma legal
  have smaller' : CutsBelow S N
      (Scoped.formulaSize (Scoped.substituteFormula sigma (Scoped.Formula.plus A B))) :=
    @cutsBelowSubstitution S N G H sigma (Scoped.Formula.plus A B) smaller
  intro D C left right
  exact smaller' (plusRightSmaller (Scoped.substituteFormula sigma A) (Scoped.substituteFormula sigma B))
    producer' right

private theorem lolliPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma V D : Scoped.Context S N G}
    {A B C : Scoped.Formula S N G} (producer : CutFree hist (A :: Gamma) B)
    (argument : CutFree hist V A) (consumer : CutFree hist (B :: D) C)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.lolli A B))) :
    CutFree hist (Gamma ++ (V ++ D)) C := by
  have afterA := smaller (lolliLeftSmaller A B) argument producer
  have afterB := smaller (lolliRightSmaller A B) afterA consumer
  apply Derives.exchange (List.perm_append_comm_assoc V Gamma D)
  rw [<- List.append_assoc]
  exact afterB

private theorem onLeft {H : List (Ty S.arity)} {hist : World S N H} {G W D : Scoped.Context S N H} {A X C : Scoped.Formula S N H}
    (p : (X :: W).Perm (A :: D))
    (red : PrincipalAt hist G A)
    (main : PrincipalAt hist G X -> Derives .free hist (G ++ W) C)
    (commute : forall {T : Scoped.Context S N H}, W.Perm (A :: T) ->
      Derives .free hist (X :: (G ++ T)) C) :
    Derives .free hist (G ++ D) C := by
  rcases Lucifer.Occurrence.cons p with head | tail
  . let .intro eq q := head
    subst A
    exact .exchange (q.append_left G) (main red)
  . let .intro T (.intro q r) := tail
    exact .exchange (List.perm_middle.symm.trans (r.append_left G)) (commute q)

private theorem under {H : List (Ty S.arity)} {hist : World S N H} {G W D : Scoped.Context S N H} {A C : Scoped.Formula S N H}
    (L : Scoped.Context S N H)
    (ih : forall {T : Scoped.Context S N H}, (L ++ W).Perm (A :: T) ->
      Derives .free hist (G ++ T) C)
    (p : W.Perm (A :: D)) :
    Derives .free hist (L ++ (G ++ D)) C :=
  .exchange (List.perm_append_comm_assoc G L D)
    (ih ((p.append_left L).trans List.perm_middle))

/-- Weakening by the assumptions in a reusable context. -/
private theorem weakenReusable {H : List (Ty S.arity)} {hist : World S N H} {G D : Scoped.Context S N H} {C : Scoped.Formula S N H}
    (reusable : Scoped.Reusable G) (derivation : CutFree hist D C) : CutFree hist (G ++ D) C := by
  induction G with
  | nil => exact derivation
  | cons A G ih =>
    cases reusable A (List.Mem.head G) with
    | intro B eq =>
      cases eq
      exact .weaken (ih (fun X mem => reusable X (List.Mem.tail _ mem)))

/-- Contract two adjacent copies of a reusable context, preserving the linear tail. -/
private theorem contractReusable {H : List (Ty S.arity)} {hist : World S N H} {G D : Scoped.Context S N H} {C : Scoped.Formula S N H}
    (reusable : Scoped.Reusable G) (derivation : CutFree hist (G ++ (G ++ D)) C) :
    CutFree hist (G ++ D) C := by
  induction G generalizing D with
  | nil => exact derivation
  | cons A G ih =>
    cases reusable A (List.Mem.head G) with
    | intro B eq =>
      cases eq
      have contracted : CutFree hist (Scoped.Formula.bang B :: (G ++ (G ++ D))) C :=
        .contract (.exchange (List.perm_middle.cons (Scoped.Formula.bang B)) derivation)
      apply Derives.exchange List.perm_middle
      apply ih (fun X mem => reusable X (List.Mem.tail _ mem))
      rw [<- List.append_assoc]
      apply Derives.exchange List.perm_middle.symm
      rw [List.append_assoc]
      exact contracted

/-- Remove every occurrence of one promoted body from a context. -/
private noncomputable def strip {H : List (Ty S.arity)} (X : Scoped.Formula S N H) (W : Scoped.Context S N H) : Scoped.Context S N H := by
  classical
  exact W.filter (fun B => decide (Not (B = Scoped.Formula.bang X)))

private theorem stripPerm {H : List (Ty S.arity)} (X : Scoped.Formula S N H) {W V : Scoped.Context S N H}
    (p : W.Perm V) : (strip X W).Perm (strip X V) := by
  classical
  unfold strip
  induction p with
  | nil => exact .rfl
  | cons B _ ih =>
    simp only [List.filter_cons]
    split
    . exact ih.cons B
    . exact ih
  | swap B A W =>
    simp only [List.filter_cons]
    split <;> split <;> first | exact .rfl | exact .swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem dropBang {H : List (Ty S.arity)} (X : Scoped.Formula S N H) (W : Scoped.Context S N H) :
    strip X (Scoped.Formula.bang X :: W) = strip X W := by
  classical
  unfold strip
  exact List.filter_cons_of_neg (fun h => of_decide_eq_true h rfl)

private theorem keepHead {H : List (Ty S.arity)} {X B : Scoped.Formula S N H}
    (ne : Not (B = Scoped.Formula.bang X)) (W : Scoped.Context S N H) :
    strip X (B :: W) = B :: strip X W := by
  classical
  unfold strip
  exact List.filter_cons_of_pos (decide_eq_true ne)

/-- Restore an assumption omitted by strip; an omitted bang can be recreated by weakening. -/
private theorem restoreHead {H : List (Ty S.arity)} {hist : World S N H} {G W : Scoped.Context S N H} {X B C : Scoped.Formula S N H}
    (derivation : CutFree hist (G ++ strip X (B :: W)) C) :
    CutFree hist (B :: (G ++ strip X W)) C := by
  classical
  cases decEq B (Scoped.Formula.bang X) with
  | isTrue eq =>
    subst B
    rw [dropBang] at derivation
    exact .weaken derivation
  | isFalse ne =>
    rw [keepHead ne] at derivation
    exact .exchange List.perm_middle derivation

private theorem restore {H : List (Ty S.arity)} {hist : World S N H} {G W : Scoped.Context S N H} {X C : Scoped.Formula S N H}
    (derivation : CutFree hist (G ++ strip X W) C) : CutFree hist (G ++ W) C := by
  induction W generalizing G with
  | nil => exact derivation
  | cons B W ih =>
    exact .exchange List.perm_middle.symm (ih (G := B :: G) (restoreHead derivation))



/-- Restore extra omissions after extending the variable scope. No reflection
    of formula equality under weakening is required: any extra omitted
    assumption is an exponential, so structural weakening can restore it. -/
private theorem restoreStripWeaken {H : List (Ty S.arity)} (s : Ty S.arity)
    (X : Scoped.Formula S N H) (W : Scoped.Context S N H)
    {hist : World S N (s :: H)} {G : Scoped.Context S N (s :: H)} {C : Scoped.Formula S N (s :: H)}
    (d : CutFree hist (G ++ strip (Scoped.weakenFormula s X) (Scoped.weakenContext s W)) C) :
    CutFree hist (G ++ Scoped.weakenContext s (strip X W)) C := by
  induction W generalizing G with
  | nil => exact d
  | cons B W ih =>
    by_cases eq : B = Scoped.Formula.bang X
    . subst B
      change CutFree hist (G ++ strip (Scoped.weakenFormula s X)
        (Scoped.Formula.bang (Scoped.weakenFormula s X) :: Scoped.weakenContext s W)) C at d
      rw [dropBang] at d
      rw [dropBang]
      exact ih d
    . rw [keepHead eq]
      have h := restoreHead (W := Scoped.weakenContext s W) (B := Scoped.weakenFormula s B) d
      have k := ih (G := Scoped.weakenFormula s B :: G) h
      exact .exchange List.perm_middle.symm k

private theorem stripAppend {H : List (Ty S.arity)} (X : Scoped.Formula S N H) (L W : Scoped.Context S N H) :
    strip X (L ++ W) = strip X L ++ strip X W := by
  unfold strip
  exact List.filter_append ..

private theorem stripNabla {H : List (Ty S.arity)} (s : (Ty S.arity)) (allowed : List.Mem s N)
    (X : Scoped.Formula S N H) (bodies : Scoped.Context S N (s :: H)) :
    strip X (bodies.map (Scoped.Formula.nabla s allowed)) = bodies.map (Scoped.Formula.nabla s allowed) := by
  induction bodies with
  | nil => rfl
  | cons A bodies ih =>
    rw [List.map_cons, keepHead (by intro eq; cases eq), ih]

/-- Restore bound assumptions selected by bang multicut without restoring
    the surrounding assumptions that the multicut is meant to remove. -/
private theorem restorePrefix {H : List (Ty S.arity)} {hist : World S N H} {X C : Scoped.Formula S N H} (L : Scoped.Context S N H)
    {G W : Scoped.Context S N H} (p : CutFree hist (G ++ (strip X L ++ W)) C) :
    CutFree hist (L ++ (G ++ W)) C := by
  classical
  induction L generalizing G with
  | nil => exact p
  | cons A L ih =>
    by_cases eq : A = Scoped.Formula.bang X
    . subst A
      rw [dropBang] at p
      exact .weaken (ih p)
    . rw [keepHead eq] at p
      have moved : CutFree hist ((A :: G) ++ (strip X L ++ W)) C :=
        .exchange List.perm_middle p
      exact .exchange List.perm_middle (ih moved)

/-- Multiplicative rules receive one producer context per premise. -/
private theorem mergeBranches {H : List (Ty S.arity)} {hist : World S N H} {G W V : Scoped.Context S N H} {C : Scoped.Formula S N H} (L : Scoped.Context S N H) (g : Scoped.Reusable G)
    (d : CutFree hist (L ++ ((G ++ W) ++ (G ++ V))) C) :
    CutFree hist (G ++ (L ++ (W ++ V))) C := by
  rw [List.append_assoc G W] at d
  apply contractReusable g
  apply Derives.exchange ((List.perm_append_comm_assoc L G _).append_left G)
  apply Derives.exchange (List.perm_append_comm_assoc L G _)
  exact .exchange (((List.perm_append_comm_assoc W G V).append_left G).append_left L) d

private theorem substituteAll {H : List (Ty S.arity)} {hist : World S N H} {G W : Scoped.Context S N H} {X C : Scoped.Formula S N H}
    (g : Scoped.Reusable G) (d : CutFree hist G X) (smaller : CutsBelow S N (Scoped.formulaSize X + 1))
    (e : CutFree hist W C) : CutFree hist (G ++ strip X W) C := by
  classical
  induction e with
  | @id H hist B =>
    cases decEq B (Scoped.Formula.bang X) with
    | isTrue eq =>
      subst B
      rw [dropBang, show strip X [] = [] from rfl, List.append_nil]
      exact .promote g d
    | isFalse ne =>
      rw [keepHead ne]
      exact weakenReusable g .id
  | exchange p _ ih =>
    specialize ih g d smaller
    exact .exchange ((stripPerm X p).append_left G) ih
  | oneR =>
    exact weakenReusable g .oneR
  | oneL _ ih =>
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.oneL ih)
  | @tensorR H hist V W A B _ _ ih1 ih2 =>
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [] g (.tensorR (Gamma := G ++ strip X V) (Delta := G ++ strip X W) ih1 ih2)
  | @tensorL H hist W A B C _ ih =>
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    have h := restoreHead ih
    have k := restoreHead (G := A :: G) (W := W) (X := X) (B := B) h
    exact .exchange List.perm_middle.symm (.tensorL (.exchange (.swap _ _ _) k))
  | lolliR _ ih =>
    specialize ih g d smaller
    exact .lolliR (restoreHead ih)
  | @lolliL H hist V W A B C _ _ ih1 ih2 =>
    change CutFree hist (G ++ strip X (Scoped.Formula.lolli A B :: (V ++ W))) C
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    rw [keepHead (B := Scoped.Formula.lolli A B) (by intro eq; cases eq)]
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [Scoped.Formula.lolli A B] g
      (.lolliL (Gamma := G ++ strip X V) (Delta := G ++ strip X W) ih1 (restoreHead ih2))
  | withR _ _ ih1 ih2 =>
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    exact .withR ih1 ih2
  | withL1 _ ih =>
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.withL1 (restoreHead ih))
  | withL2 _ ih =>
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.withL2 (restoreHead ih))
  | plusR1 _ ih =>
    specialize ih g d smaller
    exact .plusR1 ih
  | plusR2 _ ih =>
    specialize ih g d smaller
    exact .plusR2 ih
  | plusL _ _ ih1 ih2 =>
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.plusL (restoreHead ih1) (restoreHead ih2))
  | topR =>
    exact .topR
  | zeroL =>
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm .zeroL
  | promote w _ ih =>
    specialize ih g d smaller
    apply Derives.promote _ ih
    intro F mem
    rcases List.mem_append.mp mem with l | r
    . exact g F l
    . exact w F (List.mem_filter.mp r).1
  | @derelict H hist W A C _ ih =>
    specialize ih g d smaller
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact contractReusable g (smaller (Nat.lt_succ_self _) d (restoreHead ih))
    | isFalse ne =>
      rw [keepHead (fun eq => ne (Scoped.Formula.bang.inj eq))]
      exact .exchange List.perm_middle.symm (.derelict (restoreHead ih))
  | @weaken H hist W A C _ ih =>
    specialize ih g d smaller
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact ih
    | isFalse ne =>
      rw [keepHead (fun eq => ne (Scoped.Formula.bang.inj eq))]
      exact .exchange List.perm_middle.symm (.weaken ih)
  | @contract H hist W A C _ ih =>
    specialize ih g d smaller
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang, dropBang] at ih
      rw [dropBang]
      exact ih
    | isFalse ne =>
      have keep : Not (Scoped.Formula.bang A = Scoped.Formula.bang X) := fun eq => ne (Scoped.Formula.bang.inj eq)
      rw [keepHead keep, keepHead keep] at ih
      rw [keepHead keep]
      apply Derives.exchange List.perm_middle.symm
      apply Derives.contract
      exact .exchange (List.perm_middle.trans (List.perm_middle.cons _)) ih
  | @allL H hist W s F t C _ ih =>
    rw [keepHead (B := Scoped.Formula.all s F) (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.allL (restoreHead (ih g d smaller)))
  | exR _ ih => exact .exR (ih g d smaller)
  | @allR H hist W s F _ ih =>
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteWith d (weakeningSubstitution s) (Admissible.ordinary hist s))
      (X := Scoped.weakenFormula s X) (by rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]; exact smaller)
    have h := restoreStripWeaken s X _ h
    apply Derives.allR
    simp only [Scoped.weakenContext, List.map_append]; exact h
  | @nablaR H hist W s allowed F _ ih =>
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteWith d (weakeningSubstitution s) (Admissible.fresh hist s allowed))
      (X := Scoped.weakenFormula s X) (by rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]; exact smaller)
    have h := restoreStripWeaken s X _ h
    apply Derives.nablaR
    simp only [Scoped.weakenContext, List.map_append]; exact h
  | @exL H hist W s F C _ ih =>
    rw [keepHead (B := Scoped.Formula.ex s F) (by intro eq; cases eq)]
    apply Derives.exchange List.perm_middle.symm
    apply Derives.exL
    have h := restoreHead (ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteWith d (weakeningSubstitution s) (Admissible.ordinary hist s))
      (X := Scoped.weakenFormula s X) (by rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]; exact smaller))
    have h := restoreStripWeaken s X W (G := _ :: substituteContext (weakeningSubstitution s) G) h
    simp only [Scoped.weakenContext, List.map_append]; exact h
  | @nablaL H hist W s allowed F C _ ih =>
    rw [keepHead (B := Scoped.Formula.nabla s allowed F) (by intro eq; cases eq)]
    apply Derives.exchange List.perm_middle.symm
    apply Derives.nablaL
    have h := restoreHead (ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteWith d (weakeningSubstitution s) (Admissible.fresh hist s allowed))
      (X := Scoped.weakenFormula s X) (by rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]; exact smaller))
    have h := restoreStripWeaken s X W (G := _ :: substituteContext (weakeningSubstitution s) G) h
    simp only [Scoped.weakenContext, List.map_append]; exact h
  | @generic H hist W s allowed F C _ ih =>
    rw [keepHead (B := Scoped.Formula.nabla s allowed F) (by intro eq; cases eq)]
    apply Derives.exchange List.perm_middle.symm
    apply Derives.generic
    have h := restoreHead (ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteWith d (weakeningSubstitution s) (Admissible.fresh hist s allowed))
      (X := Scoped.weakenFormula s X) (by rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]; exact smaller))
    have h := restoreStripWeaken s X W (G := _ :: substituteContext (weakeningSubstitution s) G) h
    simp only [Scoped.weakenContext, List.map_append]; exact h
  | @blockR H hist W s allowed bodies C _ ih =>
    rw [stripAppend, stripNabla]
    apply Derives.exchange (List.perm_append_comm_assoc _ _ _)
    apply Derives.blockR (Gamma := G ++ strip X W)
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteWith d (weakeningSubstitution s) (Admissible.fresh hist s allowed))
      (X := Scoped.weakenFormula s X) (by rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]; exact smaller)
    rw [stripAppend] at h
    rw [show substituteContext (weakeningSubstitution s) G = Scoped.weakenContext s G from rfl] at h
    have restored := restorePrefix bodies h
    rw [<- List.append_assoc] at restored
    have restored := restoreStripWeaken s X W (G := bodies ++ Scoped.weakenContext s G) restored
    simpa only [Scoped.weakenContext, List.map_append, List.append_assoc] using restored
  | @blockL H hist W s allowed bodies C _ ih =>
    rw [stripAppend, stripNabla]
    apply Derives.exchange (List.perm_append_comm_assoc _ _ _)
    apply Derives.blockL (Gamma := G ++ strip X W)
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteWith d (weakeningSubstitution s) (Admissible.fresh hist s allowed))
      (X := Scoped.weakenFormula s X) (by rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]; exact smaller)
    rw [stripAppend] at h
    rw [show substituteContext (weakeningSubstitution s) G = Scoped.weakenContext s G from rfl] at h
    have restored := restorePrefix bodies h
    rw [<- List.append_assoc] at restored
    have restored := restoreStripWeaken s X W (G := bodies ++ Scoped.weakenContext s G) restored
    simpa only [Scoped.weakenContext, List.map_append, List.append_assoc] using restored
  | freshR evidence _ ih => exact .freshR evidence (ih g d smaller)
  | equalR term _ ih => exact .equalR term (ih g d smaller)
  | freshL _ ih =>
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.freshL (ih g d smaller))
  | equalL _ ih =>
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.equalL (ih g d smaller))
  | atomEq p =>
    rw [keepHead (by intro eq; cases eq)]
    exact weakenReusable g (.atomEq p)
  | testL f _ ih =>
    rw [keepHead (testNotBang f _)]
    exact .exchange List.perm_middle.symm (.testL f (ih g (assumeDerivation d f) smaller))
  | absurd p => exact .absurd p
  | cut h => cases h

end Lucifer.HigherOrder.Nominal.Equational.Reduction

namespace Lucifer.HigherOrder.Nominal.Equational.Reduction
open Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

private theorem lolliProducerPrincipal {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G}
    {A B : Scoped.Formula S N G} (producer : CutFree hist (A :: Gamma) B)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.lolli A B))) :
    Principal hist Gamma (Scoped.Formula.lolli A B) := by
  intro H target sigma legal
  have producer' := substituteWith producer sigma legal
  have smaller' : CutsBelow S N
      (Scoped.formulaSize (Scoped.substituteFormula sigma (Scoped.Formula.lolli A B))) :=
    @cutsBelowSubstitution S N G H sigma (Scoped.Formula.lolli A B) smaller
  intro V D C argument consumer
  have producer'' : CutFree target
      (Scoped.substituteFormula sigma A :: substituteContext sigma Gamma)
      (Scoped.substituteFormula sigma B) := by
    simpa [substituteContext] using producer'
  exact lolliPrincipal producer'' argument consumer smaller'

private theorem consumer {G : List (Ty S.arity)} {hist : World S N G} {Gamma : Scoped.Context S N G} {A : Scoped.Formula S N G}
    (producer : CutFree hist Gamma A) (principal : Principal hist Gamma A) :
    Substitutes hist Gamma A := by
  intro H target
  suffices h : forall {W : Scoped.Context S N H} {C : Scoped.Formula S N H} (e : CutFree target W C)
      {sigma : Substitution S G H} {D : Scoped.Context S N H},
      Admissible hist target sigma -> W.Perm (Scoped.substituteFormula sigma A :: D) ->
      CutFree target (substituteContext sigma Gamma ++ D) C from
    fun sigma legal {D C} e => h e legal List.Perm.rfl
  intro W C e
  induction e with
  | id =>
    intro sigma D legal p
    cases p.singleton_eq
    simpa using substituteWith producer sigma legal
  | exchange p _ ih =>
    intro sigma D legal occurrence
    exact ih legal (p.trans occurrence)
  | oneR =>
    intro sigma D legal occurrence
    cases occurrence.nil_eq
  | oneL e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red e) (fun q => .oneL (ih (sigma := sigma) legal q))
  | tensorR e f ihE ihF =>
    intro sigma D legal occurrence
    rcases Lucifer.Occurrence.append occurrence with left | right
    . let .intro T (.intro q r) := left
      apply Derives.exchange (r.append_left (substituteContext sigma Gamma))
      rw [<- List.append_assoc]
      exact .tensorR (ihE (sigma := sigma) legal q) f
    . let .intro T (.intro q r) := right
      exact .exchange ((List.perm_append_comm_assoc _ _ _).trans
        (r.append_left (substituteContext sigma Gamma)))
        (.tensorR e (ihF (sigma := sigma) legal q))
  | @tensorL H target W X Y C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red e)
      (fun q => .tensorL (under [X, Y] (ih (sigma := sigma) legal) q))
  | @lolliR H target W X Y _ ih =>
    intro sigma D legal occurrence
    exact .lolliR (under [X] (ih (sigma := sigma) legal) occurrence)
  | @lolliL H target V W X Y C e f ihE ihF =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red e f)
      (fun q => by
        rcases Lucifer.Occurrence.append q with left | right
        . let .intro U (.intro t r) := left
          apply Derives.exchange ((r.append_left (substituteContext sigma Gamma)).cons
            (Scoped.Formula.lolli X Y))
          rw [<- List.append_assoc]
          exact .lolliL (ihE (sigma := sigma) legal t) f
        . let .intro U (.intro t r) := right
          apply Derives.exchange (((List.perm_append_comm_assoc _ _ _).trans
            (r.append_left (substituteContext sigma Gamma))).cons (Scoped.Formula.lolli X Y))
          exact .lolliL e (under [Y] (ihF (sigma := sigma) legal) t))
  | withR e f ihE ihF =>
    intro sigma D legal occurrence
    exact .withR (ihE (sigma := sigma) legal occurrence) (ihF (sigma := sigma) legal occurrence)
  | @withL1 H target W X Y C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red.1 e)
      (fun q => .withL1 (under [X] (ih (sigma := sigma) legal) q))
  | @withL2 H target W X Y C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red.2 e)
      (fun q => .withL2 (under [Y] (ih (sigma := sigma) legal) q))
  | plusR1 e ih =>
    intro sigma D legal occurrence
    exact .plusR1 (ih (sigma := sigma) legal occurrence)
  | plusR2 e ih =>
    intro sigma D legal occurrence
    exact .plusR2 (ih (sigma := sigma) legal occurrence)
  | @plusL H target W X Y C e f ihE ihF =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red e f)
      (fun q => .plusL (under [X] (ihE (sigma := sigma) legal) q)
        (under [Y] (ihF (sigma := sigma) legal) q))
  | topR =>
    intro sigma D legal occurrence
    exact .topR
  | zeroL =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red) (fun _ => .zeroL)
  | @promote H target W X reusable e ih =>
    intro sigma D legal occurrence
    have memD : List.Mem (Scoped.substituteFormula sigma A)
        (Scoped.substituteFormula sigma A :: D) := List.mem_cons_self ..
    have mem : List.Mem (Scoped.substituteFormula sigma A) W :=
      occurrence.symm.mem_iff.mp memD
    have hbang := reusable _ mem
    cases hbang with
    | intro B eq =>
      have red := principal sigma legal
      rw [eq] at red
      change False at red
      exact False.elim red
  | @derelict H target W X C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red.elim)
      (fun q => .derelict (under [X] (ih (sigma := sigma) legal) q))
  | @weaken H target W X C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red.elim) (fun q => .weaken (ih (sigma := sigma) legal q))
  | @contract H target W X C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red.elim)
      (fun q => .contract (under [Scoped.Formula.bang X, Scoped.Formula.bang X]
        (ih (sigma := sigma) legal) q))
  | @allR H target W s X e ih =>
    intro sigma D legal occurrence
    let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
    have legalRaised := legal.compose (Admissible.ordinary target s)
    have q := occurrence.map (Scoped.weakenFormula s)
    have q' : (W.map (Scoped.weakenFormula s)).Perm
        (Scoped.substituteFormula sigma' A :: Scoped.weakenContext s D) := by
      have q0 : (W.map (Scoped.weakenFormula s)).Perm
          (Scoped.weakenFormula s (Scoped.substituteFormula sigma A) :: Scoped.weakenContext s D) := by
        simpa [Scoped.weakenContext] using q
      have eqA : Scoped.substituteFormula sigma' A = Scoped.weakenFormula s (Scoped.substituteFormula sigma A) := by
        exact substituteExtendTarget sigma s A
      rw [eqA]
      exact q0
    have result := ih (sigma := sigma') legalRaised (D := Scoped.weakenContext s D) q'
    rw [contextSubstituteExtendTarget] at result
    exact .allR (by simpa [Scoped.weakenContext] using result)
  | @nablaR H target W s allowed X e ih =>
    intro sigma D legal occurrence
    let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
    have legalRaised := legal.compose (Admissible.fresh target s allowed)
    have q := occurrence.map (Scoped.weakenFormula s)
    have q' : (W.map (Scoped.weakenFormula s)).Perm
        (Scoped.substituteFormula sigma' A :: Scoped.weakenContext s D) := by
      have q0 : (W.map (Scoped.weakenFormula s)).Perm
          (Scoped.weakenFormula s (Scoped.substituteFormula sigma A) :: Scoped.weakenContext s D) := by
        simpa [Scoped.weakenContext] using q
      have eqA : Scoped.substituteFormula sigma' A = Scoped.weakenFormula s (Scoped.substituteFormula sigma A) := by
        exact substituteExtendTarget sigma s A
      rw [eqA]
      exact q0
    have result := ih (sigma := sigma') legalRaised (D := Scoped.weakenContext s D) q'
    rw [contextSubstituteExtendTarget] at result
    exact .nablaR (by simpa [Scoped.weakenContext] using result)
  | @allL H target W s X t C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red t e) (fun q => .allL (under [Scoped.instantiate s t X]
        (ih (sigma := sigma) legal) q))
  | @exR H target W s X t e ih =>
    intro sigma D legal occurrence
    exact .exR (ih (sigma := sigma) legal occurrence)
  | @exL H target W s X C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red e) (fun {T} q => by
        let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
        have legalRaised := legal.compose (Admissible.ordinary target s)
        have q' := q.map (Scoped.weakenFormula s)
        have q'' :
            (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s X) :: Scoped.weakenContext s W).Perm
              (Scoped.substituteFormula sigma' A ::
                (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s X) :: Scoped.weakenContext s T)) := by
          have q0 := (q'.cons (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s X))).trans
            (.swap _ _ _)
          have eqA : Scoped.substituteFormula sigma' A = Scoped.weakenFormula s (Scoped.substituteFormula sigma A) := by
            exact substituteExtendTarget sigma s A
          rw [eqA]
          exact q0
        have result := ih (sigma := sigma') legalRaised q''
        rw [contextSubstituteExtendTarget] at result
        have moveFresh :
            (Scoped.weakenContext s (substituteContext sigma Gamma) ++
              Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s X) :: Scoped.weakenContext s T).Perm
            (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s X) ::
              Scoped.weakenContext s (substituteContext sigma Gamma ++ T)) := by
          simp only [Scoped.weakenContext, List.map_append]
          exact List.perm_middle
        exact .exL (.exchange moveFresh
          (by simpa [Scoped.weakenContext, List.append_assoc] using result)))
  | @nablaL H target W s allowed X C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red.1 (Xi := []) e) (fun {T} q => by
        let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
        have legalRaised := legal.compose (Admissible.fresh target s allowed)
        have q' := q.map (Scoped.weakenFormula s)
        have q'' :
            (X :: Scoped.weakenContext s W).Perm
              (Scoped.substituteFormula sigma' A ::
                (X :: Scoped.weakenContext s T)) := by
          have q0 := (q'.cons (X)).trans
            (.swap _ _ _)
          have eqA : Scoped.substituteFormula sigma' A = Scoped.weakenFormula s (Scoped.substituteFormula sigma A) := by
            exact substituteExtendTarget sigma s A
          rw [eqA]
          exact q0
        have result := ih (sigma := sigma') legalRaised q''
        rw [contextSubstituteExtendTarget] at result
        have moveFresh :
            (Scoped.weakenContext s (substituteContext sigma Gamma) ++
              X :: Scoped.weakenContext s T).Perm
            (X ::
              Scoped.weakenContext s (substituteContext sigma Gamma ++ T)) := by
          simp only [Scoped.weakenContext, List.map_append]
          exact List.perm_middle
        exact .nablaL (.exchange moveFresh
          (by simpa [Scoped.weakenContext, List.append_assoc] using result)))
  | @generic H target W s allowed X C e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => red.2 (Xi := []) e) (fun {T} q => by
        let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
        have legalRaised := legal.compose (Admissible.fresh target s allowed)
        have q' := q.map (Scoped.weakenFormula s)
        have q'' :
            (X :: Scoped.weakenContext s W).Perm
              (Scoped.substituteFormula sigma' A ::
                (X :: Scoped.weakenContext s T)) := by
          have q0 := (q'.cons (X)).trans
            (.swap _ _ _)
          have eqA : Scoped.substituteFormula sigma' A = Scoped.weakenFormula s (Scoped.substituteFormula sigma A) := by
            exact substituteExtendTarget sigma s A
          rw [eqA]
          exact q0
        have result := ih (sigma := sigma') legalRaised q''
        rw [contextSubstituteExtendTarget] at result
        have moveFresh :
            (Scoped.weakenContext s (substituteContext sigma Gamma) ++
              X :: Scoped.weakenContext s T).Perm
            (X ::
              Scoped.weakenContext s (substituteContext sigma Gamma ++ T)) := by
          simp only [Scoped.weakenContext, List.map_append]
          exact List.perm_middle
        exact .generic (.exchange moveFresh
          (by simpa [Scoped.weakenContext, List.append_assoc] using result)))
  | @blockR H target W s allowed bodies C e ih =>
    intro sigma D legal occurrence
    rcases Lucifer.Occurrence.append occurrence with main | side
    . let .intro T (.intro q r) := main
      have mem := q.mem_iff.mpr (List.mem_cons_self ..)
      let .intro X (.intro member eq) := List.mem_map.mp mem
      let .intro L (.intro R atBody) := List.append_of_mem member
      let Xi := L ++ R
      have bodyPerm : bodies.Perm (X :: Xi) := by
        rw [atBody]
        exact List.perm_middle
      have mapped := bodyPerm.map (Scoped.Formula.nabla s allowed)
      rw [List.map_cons, eq] at mapped
      have rest := (mapped.symm.trans q).cons_inv
      have red := principal sigma legal
      rw [<- eq] at red
      have opened := Derives.exchange (bodyPerm.append_right (Scoped.weakenContext s W)) e
      have result := red.2 (Xi := Xi) (D := W) opened
      exact .exchange (((rest.append_right W).trans r).append_left (substituteContext sigma Gamma)) result
    . let .intro T (.intro q r) := side
      let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
      have legalRaised := legal.compose (Admissible.fresh target s allowed)
      have q' : (bodies ++ Scoped.weakenContext s W).Perm
          (Scoped.substituteFormula sigma' A :: (bodies ++ Scoped.weakenContext s T)) := by
        rw [substituteExtendTarget]
        exact ((q.map (Scoped.weakenFormula s)).append_left bodies).trans List.perm_middle
      have result := ih (sigma := sigma') legalRaised q'
      rw [contextSubstituteExtendTarget] at result
      have moved := Derives.exchange (List.perm_append_comm_assoc _ _ _) result
      have rebuilt := Derives.blockR (allowed := allowed) (bodies := bodies)
        (Gamma := substituteContext sigma Gamma ++ T)
        (by simpa only [Scoped.weakenContext, List.map_append] using moved)
      exact .exchange ((List.perm_append_comm_assoc _ _ _).trans
        (r.append_left (substituteContext sigma Gamma))) rebuilt
  | @blockL H target W s allowed bodies C e ih =>
    intro sigma D legal occurrence
    rcases Lucifer.Occurrence.append occurrence with main | side
    . let .intro T (.intro q r) := main
      have mem := q.mem_iff.mpr (List.mem_cons_self ..)
      let .intro X (.intro member eq) := List.mem_map.mp mem
      let .intro L (.intro R atBody) := List.append_of_mem member
      let Xi := L ++ R
      have bodyPerm : bodies.Perm (X :: Xi) := by
        rw [atBody]
        exact List.perm_middle
      have mapped := bodyPerm.map (Scoped.Formula.nabla s allowed)
      rw [List.map_cons, eq] at mapped
      have rest := (mapped.symm.trans q).cons_inv
      have red := principal sigma legal
      rw [<- eq] at red
      have opened := Derives.exchange (bodyPerm.append_right (Scoped.weakenContext s W)) e
      have result := red.1 (Xi := Xi) (D := W) opened
      exact .exchange (((rest.append_right W).trans r).append_left (substituteContext sigma Gamma)) result
    . let .intro T (.intro q r) := side
      let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
      have legalRaised := legal.compose (Admissible.fresh target s allowed)
      have q' : (bodies ++ Scoped.weakenContext s W).Perm
          (Scoped.substituteFormula sigma' A :: (bodies ++ Scoped.weakenContext s T)) := by
        rw [substituteExtendTarget]
        exact ((q.map (Scoped.weakenFormula s)).append_left bodies).trans List.perm_middle
      have result := ih (sigma := sigma') legalRaised q'
      rw [contextSubstituteExtendTarget] at result
      have moved := Derives.exchange (List.perm_append_comm_assoc _ _ _) result
      have rebuilt := Derives.blockL (allowed := allowed) (bodies := bodies)
        (Gamma := substituteContext sigma Gamma ++ T)
        (by simpa only [Scoped.weakenContext, List.map_append] using moved)
      exact .exchange ((List.perm_append_comm_assoc _ _ _).trans
        (r.append_left (substituteContext sigma Gamma))) rebuilt
  | freshR evidence _ ih =>
    intro sigma D legal occurrence
    exact .freshR evidence (ih legal occurrence)
  | equalR term _ ih =>
    intro sigma D legal occurrence
    exact .equalR term (ih legal occurrence)
  | freshL e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal) (fun red => red (fun _ => e))
      (fun q => .freshL (ih legal q))
  | equalL e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal) (fun red => red (fun _ => e))
      (fun q => .equalL (ih legal q))
  | atomEq related =>
    intro sigma D legal occurrence
    have equalities := List.cons.inj occurrence.singleton_eq
    have empty : D = [] := equalities.2.symm
    subst D
    simpa only [List.append_nil] using convertAtom (substituteWith producer sigma legal) _ _ equalities.1.symm _ related
  | @testL H target W C f e ih =>
    intro sigma D legal occurrence
    exact onLeft occurrence (principal sigma legal)
      (fun red => testPrincipal f red (fun evidence => dischargeDerivation e evidence))
      (fun q => .testL f (ih (sigma := sigma) (legal.assume f) q))
  | absurd p => intro sigma D legal occurrence; exact .absurd p
  | cut hcut _ _ ihProducer ihConsumer => cases hcut

end Lucifer.HigherOrder.Nominal.Equational.Reduction


namespace Lucifer.HigherOrder.Nominal.Equational.Reduction
open Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Commute left rules through the producer. A right introduction instead
    reduces against the consumer using cuts of strictly smaller formula size. -/
private theorem producer {H : List (Ty S.arity)} {hist : World S N H} {G : Scoped.Context S N H} {X : Scoped.Formula S N H}
    (d : CutFree hist G X) : CutsBelow S N (Scoped.formulaSize X) -> Substitutes hist G X := by
  induction d with
  | id => exact fun _ => identitySubstitutes
  | exchange p _ ih =>
    intro small K target sigma legal D C e
    exact .exchange ((p.map _).append_right D) (ih small sigma legal e)
  | oneR => exact fun _ => consumer .oneR oneRightPrincipal
  | oneL _ ih => intro h K target sigma legal D C e; exact .oneL (ih h sigma legal e)
  | tensorR p q _ _ => exact fun h => consumer (.tensorR p q) (tensorPrincipal p q h)
  | tensorL _ ih => intro h K target sigma legal D C e; exact .tensorL (ih h sigma legal e)
  | lolliR p _ => exact fun h => consumer (.lolliR p) (lolliProducerPrincipal p h)
  | lolliL p _ _ ih =>
    intro h K target sigma legal D C e
    simp only [substituteContext, List.map_cons, List.map_append, List.cons_append,
      List.append_assoc, Scoped.substituteFormula]
    exact .lolliL (substituteWith p sigma legal) (ih h sigma legal e)
  | withR p q _ _ => exact fun h => consumer (.withR p q) (withPrincipal p q h)
  | withL1 _ ih => intro h K target sigma legal D C e; exact .withL1 (ih h sigma legal e)
  | withL2 _ ih => intro h K target sigma legal D C e; exact .withL2 (ih h sigma legal e)
  | plusR1 p _ => exact fun h => consumer (.plusR1 p) (plusLeftPrincipal p h)
  | plusR2 p _ => exact fun h => consumer (.plusR2 p) (plusRightPrincipal p h)
  | plusL _ _ ih jh => intro h K target sigma legal D C e; exact .plusL (ih h sigma legal e) (jh h sigma legal e)
  | topR => exact fun _ => consumer .topR (topPrincipal _)
  | zeroL => intro h K target sigma legal D C e; exact .zeroL
  | @promote H hist G X g p _ =>
    intro small K target sigma legal D C e
    have bound : CutsBelow S N (Scoped.formulaSize (Scoped.substituteFormula sigma X) + 1) := by
      rw [Scoped.substituteFormulaSize, Nat.add_comm]
      exact small
    have h := substituteAll (reusableSubstitute sigma g) (substituteWith p sigma legal) bound e
    change CutFree target (_ ++ strip _ (Scoped.Formula.bang (Scoped.substituteFormula sigma X) :: D)) C at h
    rw [dropBang] at h
    exact restore h
  | derelict _ ih => intro h K target sigma legal D C e; exact .derelict (ih h sigma legal e)
  | weaken _ ih => intro h K target sigma legal D C e; exact .weaken (ih h sigma legal e)
  | contract _ ih => intro h K target sigma legal D C e; exact .contract (ih h sigma legal e)
  | allR p _ => exact fun h => consumer (.allR p) (allProducerPrincipal p h)
  | exR p _ => exact fun h => consumer (.exR p) (exProducerPrincipal _ p h)
  | @allL H hist G s A t X _ ih =>
    intro h K target sigma legal D C e
    apply Derives.allL (t := substitute sigma t)
    have k := ih h sigma legal e
    change CutFree target (Scoped.instantiate s (substitute sigma t)
      (Scoped.substituteFormula (liftSubstitution s sigma) A) :: (substituteContext sigma G ++ D)) C
    change CutFree target (Scoped.substituteFormula sigma (Scoped.instantiate s t A) ::
      (substituteContext sigma G ++ D)) C at k
    rw [Scoped.substituteInstantiate] at k
    exact k
  | @exL H hist G s A X p ih =>
    intro h K target sigma legal D C e
    apply Derives.exL
    have bound : CutsBelow S N (Scoped.formulaSize (Scoped.weakenFormula s X)) := by
      rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]
      exact h
    have e' := substituteWith e (weakeningSubstitution s) (Admissible.ordinary target s)
    have k := ih bound (liftSubstitution s sigma) (legal.liftOrdinary s) (D := Scoped.weakenContext s D)
      (C := Scoped.weakenFormula s C) (by rw [substituteWeakeningCommutes]; exact e')
    change CutFree (.ordinary s target) (Scoped.substituteFormula (liftSubstitution s sigma)
      (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A)) ::
      (substituteContext (liftSubstitution s sigma) (Scoped.weakenContext s G) ++ Scoped.weakenContext s D))
      (Scoped.weakenFormula s C) at k
    rw [Scoped.substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext] at k
    change CutFree (.ordinary s target) (Scoped.instantiate s (freshTerm s)
      (Scoped.weakenFormula s (Scoped.substituteFormula (liftSubstitution s sigma) A)) ::
      Scoped.weakenContext s (substituteContext sigma G ++ D)) (Scoped.weakenFormula s C)
    simp only [Scoped.weakenContext, List.map_append]
    exact k
  | @nablaL H hist G s allowed A X p ih =>
    intro h K target sigma legal D C e
    apply Derives.nablaL (Gamma := substituteContext sigma G ++ D)
    have bound : CutsBelow S N (Scoped.formulaSize (Scoped.weakenFormula s X)) := by
      rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]
      exact h
    have e' := substituteWith e (weakeningSubstitution s) (Admissible.fresh target s allowed)
    have k := ih bound (liftSubstitution s sigma) (legal.liftFresh s allowed) (D := Scoped.weakenContext s D)
      (C := Scoped.weakenFormula s C) (by rw [substituteWeakeningCommutes]; exact e')
    change CutFree (.fresh s allowed target) (Scoped.substituteFormula (liftSubstitution s sigma) A ::
      (substituteContext (liftSubstitution s sigma) (Scoped.weakenContext s G) ++ Scoped.weakenContext s D))
      (Scoped.weakenFormula s C) at k
    rw [substituteWeakeningContext] at k
    simpa only [Scoped.weakenContext, List.map_append] using k
  | nablaR p _ => exact fun h => consumer (.nablaR p) (nablaProducerPrincipal p h)
  | generic p _ => exact fun h => consumer (.generic p) (genericProducerPrincipal p h)
  | blockR p _ => exact fun h => consumer (.blockR p) (blockProducerPrincipal p h)
  | @blockL H hist G s allowed bodies X p ih =>
    intro h K target sigma legal D C e
    have bound : CutsBelow S N (Scoped.formulaSize (Scoped.weakenFormula s X)) := by
      rw [Scoped.weakenFormula, Scoped.substituteFormulaSize]
      exact h
    have e' := substituteWith e (weakeningSubstitution s) (Admissible.fresh target s allowed)
    have k := ih bound (liftSubstitution s sigma) (legal.liftFresh s allowed) (D := Scoped.weakenContext s D)
      (C := Scoped.weakenFormula s C) (by rw [substituteWeakeningCommutes]; exact e')
    rw [substituteContextAppend, substituteWeakeningContext] at k
    have body : CutFree (.fresh s allowed target) (substituteContext (liftSubstitution s sigma) bodies ++
        Scoped.weakenContext s (substituteContext sigma G ++ D)) (Scoped.weakenFormula s C) := by
      simpa only [Scoped.weakenContext, List.map_append, List.append_assoc] using k
    have result := Derives.blockL (allowed := allowed) body
    simpa only [substituteContextAppend, substituteNablaContext, List.append_assoc] using result
  | freshR evidence p ih =>
    intro smaller
    apply consumer (.freshR evidence p)
    intro H target sigma legal D C use
    let .intro map eq := legal
    simp only [<- eq] at *
    exact ih smaller map.terms (Admissible.ofMap map)
      (.oneL (use (.fresh (map.transport evidence))))
  | equalR term p ih =>
    intro smaller
    apply consumer (.equalR term p)
    intro H target sigma legal D C use
    exact ih smaller sigma legal (.oneL (use (.equal (by
      let .intro map eq := legal
      simp only [<- eq] at *
      exact map.transport term))))
  | freshL _ ih => intro h K target sigma legal D C e; exact .freshL (ih h sigma legal e)
  | equalL _ ih => intro h K target sigma legal D C e; exact .equalL (ih h sigma legal e)
  | atomEq related => exact fun _ => consumer (.atomEq related) atomPrincipal
  | @testL H hist G X f p ih =>
    intro h K target sigma legal D C e
    let .intro map eq := legal
    simp only [<- eq] at *
    have result := ih h (map.liftAssume f).terms (Admissible.ofMap _) (assumeDerivation e (f.substitute map.terms))
    simp only [World.Map.liftAssumeTerms] at result
    simpa only [substituteContext, List.map_cons, List.cons_append, testFormulaSubstitution] using
      Derives.testL (f.substitute map.terms) result
  | absurd p =>
    intro h K target sigma legal D C e
    let .intro map eq := legal
    exact .absurd (map.inconsistent p)
  | cut eq => cases eq

private theorem cutsBelow (n : Nat) : CutsBelow S N n := by
  induction n with
  | zero => intro H hist D B C G lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro H hist D B C G lt p e
    have bound : CutsBelow S N (Scoped.formulaSize B) := by
      intro K history V A F W ltA
      exact ih (Nat.lt_of_lt_of_le ltA (Nat.le_of_lt_succ lt))
    have k := producer p bound (identitySubstitution H) (Admissible.identity hist) (D := D) (C := C)
      (by rw [Scoped.substituteFormulaIdentity]; exact e)
    have ctx : substituteContext (identitySubstitution H) G = G := by
      unfold substituteContext
      simp only [show Scoped.substituteFormula (identitySubstitution H) = id from
        funext Scoped.substituteFormulaIdentity, List.map_id]
    rw [ctx] at k
    exact k

end Lucifer.HigherOrder.Nominal.Equational.Reduction

namespace Lucifer.HigherOrder.Nominal.Equational
open Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Replace one displayed linear assumption by its cut-free producer. -/
theorem cutAdmissible {H : List (Ty S.arity)} {hist : World S N H} {G D : Scoped.Context S N H} {A C : Scoped.Formula S N H}
    (p : CutFree hist G A) (e : CutFree hist (A :: D) C) : CutFree hist (G ++ D) C :=
  Reduction.cutsBelow (Scoped.formulaSize A + 1) (Nat.lt_succ_self _) p e

/-- Every derivable higher-order nominal sequent has a cut-free derivation. -/
theorem cutElimination {H : List (Ty S.arity)} {hist : World S N H} {G : Scoped.Context S N H} {C : Scoped.Formula S N H}
    (d : Provable hist G C) : CutFree hist G C := by
  induction d with
  | id => exact .id
  | exchange p _ ih => exact .exchange p ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih1 ih2 => exact .tensorR ih1 ih2
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih1 ih2 => exact .lolliL ih1 ih2
  | withR _ _ ih1 ih2 => exact .withR ih1 ih2
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih1 ih2 => exact .plusL ih1 ih2
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote g _ ih => exact .promote g ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR ih
  | allL _ ih => exact .allL ih
  | exR _ ih => exact .exR ih
  | exL _ ih => exact .exL ih
  | nablaR _ ih => exact .nablaR ih
  | nablaL _ ih => exact .nablaL ih
  | generic _ ih => exact .generic ih
  | blockR _ ih => exact .blockR ih
  | blockL _ ih => exact .blockL ih
  | freshR evidence _ ih => exact .freshR evidence ih
  | equalR term _ ih => exact .equalR term ih
  | freshL _ ih => exact .freshL ih
  | equalL _ ih => exact .equalL ih
  | atomEq related => exact .atomEq related
  | testL f _ ih => exact .testL f ih
  | absurd p => exact .absurd p
  | cut _ _ _ ih1 ih2 => exact cutAdmissible ih1 ih2

end Lucifer.HigherOrder.Nominal.Equational
