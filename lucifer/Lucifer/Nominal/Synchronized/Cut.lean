import Lucifer.Nominal.Synchronized.Derivation
import Lucifer.Metatheory.Occurrence

/-! Linear.Context N permutation helpers for first-order cut reductions. These operate
    on typed formula contexts without unfolding the formula syntax. -/
namespace Lucifer.Nominal.Synchronized.Reduction
open FirstOrder
variable {N : List Ty}

open Lucifer.Occurrence

/-- A producer can be cut into any substitution instance of a consumer. -/
def Substitutes {G : List Ty} (Gamma : Linear.Context N G) (A : Linear.Formula N G) : Prop :=
  forall {H : List Ty} (sigma : Substitution G H) {D : Linear.Context N H} {C : Linear.Formula N H},
    Derives .free (Linear.substituteFormula sigma A :: D) C ->
    Derives .free (substituteContext sigma Gamma ++ D) C

theorem identitySubstitutes {G : List Ty} {A : Linear.Formula N G} : Substitutes [A] A := by
  intro H sigma D C e
  exact e

@[simp] theorem substituteContextAppend {G H : List Ty} (sigma : Substitution G H)
    (Gamma Delta : Linear.Context N G) :
    substituteContext sigma (Gamma ++ Delta) =
      substituteContext sigma Gamma ++ substituteContext sigma Delta := by
  simp [substituteContext]

def extendTargetSubstitution {G H : List Ty} (sigma : Substitution G H) (s : Ty) :
    Substitution G (s :: H) :=
  composeSubstitution sigma (weakeningSubstitution s)

@[simp] theorem substituteExtendTarget {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (A : Linear.Formula N G) :
    Linear.substituteFormula (extendTargetSubstitution sigma s) A =
      Linear.weakenFormula s (Linear.substituteFormula sigma A) := by
  unfold extendTargetSubstitution Linear.weakenFormula
  exact (Linear.substituteFormulaComposition sigma (weakeningSubstitution s) A).symm

@[simp] theorem contextSubstituteExtendTarget {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (Gamma : Linear.Context N G) :
    substituteContext (extendTargetSubstitution sigma s) Gamma =
      Linear.weakenContext s (substituteContext sigma Gamma) := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [substituteContext, List.map_cons]
    rw [substituteExtendTarget]
    exact congrArg (List.cons (Linear.weakenFormula s (Linear.substituteFormula sigma A))) ih

@[simp] theorem substituteContextComposition {G H K : List Ty}
    (sigma : Substitution G H) (tau : Substitution H K) (Gamma : Linear.Context N G) :
    substituteContext tau (substituteContext sigma Gamma) =
      substituteContext (composeSubstitution sigma tau) Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    change Linear.substituteFormula tau (Linear.substituteFormula sigma A) ::
        substituteContext tau (substituteContext sigma Gamma) =
      Linear.substituteFormula (composeSubstitution sigma tau) A ::
        substituteContext (composeSubstitution sigma tau) Gamma
    rw [Linear.substituteFormulaComposition, ih]

theorem substitutesWeaken {G : List Ty} {Gamma : Linear.Context N G} {A : Linear.Formula N G}
    (substitutes : Substitutes Gamma A) (s : Ty) :
    Substitutes (Linear.weakenContext s Gamma) (Linear.weakenFormula s A) := by
  intro H tau D C consumer
  have consumer' : Derives .free
      (Linear.substituteFormula (composeSubstitution (weakeningSubstitution s) tau) A :: D) C := by
    simpa [Linear.weakenFormula, Linear.substituteFormulaComposition] using consumer
  have result := substitutes (composeSubstitution (weakeningSubstitution s) tau) consumer'
  rw [show substituteContext tau (Linear.weakenContext s Gamma) =
      substituteContext (composeSubstitution (weakeningSubstitution s) tau) Gamma by
        exact substituteContextComposition (weakeningSubstitution s) tau Gamma]
  exact result

theorem substitutesSubstitute {G H : List Ty} {Gamma : Linear.Context N G} {A : Linear.Formula N G}
    (substitutes : Substitutes Gamma A) (sigma : Substitution G H) :
    Substitutes (substituteContext sigma Gamma) (Linear.substituteFormula sigma A) := by
  intro K tau D C consumer
  have consumer' : Derives .free
      (Linear.substituteFormula (composeSubstitution sigma tau) A :: D) C := by
    simpa [Linear.substituteFormulaComposition] using consumer
  have result := substitutes (composeSubstitution sigma tau) consumer'
  have hctx := substituteContextComposition sigma tau Gamma
  rw [hctx.symm] at result
  exact result

private def PrincipalAt {G : List Ty} (Gamma : Linear.Context N G) : Linear.Formula N G -> Prop
  | .atom _ _ | .top => True
  | .one => forall {D : Linear.Context N G} {C : Linear.Formula N G},
      CutFree D C -> CutFree (Gamma ++ D) C
  | .tensor A B => forall {D : Linear.Context N G} {C : Linear.Formula N G},
      CutFree (A :: B :: D) C -> CutFree (Gamma ++ D) C
  | .lolli A B => forall {V D : Linear.Context N G} {C : Linear.Formula N G},
      CutFree V A -> CutFree (B :: D) C -> CutFree (Gamma ++ (V ++ D)) C
  | .conj A B =>
      (forall {D : Linear.Context N G} {C : Linear.Formula N G},
        CutFree (A :: D) C -> CutFree (Gamma ++ D) C) /\
      (forall {D : Linear.Context N G} {C : Linear.Formula N G},
        CutFree (B :: D) C -> CutFree (Gamma ++ D) C)
  | .plus A B => forall {D : Linear.Context N G} {C : Linear.Formula N G},
      CutFree (A :: D) C -> CutFree (B :: D) C -> CutFree (Gamma ++ D) C
  | .zero => forall {D : Linear.Context N G} {C : Linear.Formula N G}, CutFree (Gamma ++ D) C
  | .bang _ => False
  | .all s A => forall {D : Linear.Context N G} {C : Linear.Formula N G} (term : Term G s),
      CutFree (Linear.instantiate s term A :: D) C -> CutFree (Gamma ++ D) C
  | .ex s A => forall {D : Linear.Context N G} {C : Linear.Formula N G},
      CutFree (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s A) :: Linear.weakenContext s D)
        (Linear.weakenFormula s C) -> CutFree (Gamma ++ D) C
  | .nabla s allowed A =>
      (forall {Xi : Linear.Context N (s :: G)} {D : Linear.Context N G} {C : Linear.Formula N G},
        CutFree (A :: Xi ++ Linear.weakenContext s D) (Linear.weakenFormula s C) ->
        CutFree (Gamma ++ (Xi.map (Linear.Formula.nabla s allowed) ++ D)) C) /\
      (forall {Xi : Linear.Context N (s :: G)} {D : Linear.Context N G} {B : Linear.Formula N (s :: G)},
        CutFree (A :: Xi ++ Linear.weakenContext s D) B ->
        CutFree (Gamma ++ (Xi.map (Linear.Formula.nabla s allowed) ++ D)) (.nabla s allowed B))

private def Principal {G : List Ty} (Gamma : Linear.Context N G) (A : Linear.Formula N G) : Prop :=
  forall {H : List Ty} (sigma : Substitution G H),
    PrincipalAt (substituteContext sigma Gamma) (Linear.substituteFormula sigma A)

private theorem atomPrincipal {G : List Ty} {Gamma : Linear.Context N G}
    {p : PredicateSymbol} {args : (i : Fin p.arity) -> Term G (p.domain i)} :
    Principal Gamma (.atom p args) := by
  intro H sigma
  trivial

private theorem topPrincipal {G : List Ty} (Gamma : Linear.Context N G) :
    Principal Gamma (Linear.Formula.top : Linear.Formula N G) := by
  intro H sigma
  trivial

private theorem oneRightPrincipal {G : List Ty} :
    Principal ([] : Linear.Context N G) (Linear.Formula.one : Linear.Formula N G) := by
  intro H sigma
  intro D C e
  exact e

private theorem zeroLeftPrincipal {G : List Ty} (Gamma : Linear.Context N G) :
    Principal (Linear.Formula.zero :: Gamma) (Linear.Formula.zero : Linear.Formula N G) := by
  intro H sigma
  intro D C
  exact .zeroL

private theorem cutsBelowSubstitution {G H : List Ty} (sigma : Substitution G H)
    {A : Linear.Formula N G} (smaller : CutsBelow N (Linear.formulaSize A)) :
    CutsBelow N (Linear.formulaSize (Linear.substituteFormula sigma A)) := by
  intro K D B C Gamma hsize producer consumer
  have hsize' : Linear.formulaSize B < Linear.formulaSize A := by
    simpa only [Linear.substituteFormulaSize] using hsize
  exact smaller hsize' producer consumer

private theorem allProducerPrincipal {G : List Ty} {Gamma : Linear.Context N G} {s : Ty}
    {A : Linear.Formula N (s :: G)}
    (producer : CutFree (Linear.weakenContext s Gamma) A)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.all s A))) :
    Principal Gamma (Linear.Formula.all s A) := by
  intro H sigma
  have bodyProducer := substituteDerivation producer (liftSubstitution s sigma)
  rw [substituteWeakeningContext] at bodyProducer
  have smaller' : CutsBelow N
      (Linear.formulaSize (Linear.substituteFormula sigma (Linear.Formula.all s A))) :=
    @cutsBelowSubstitution N G H sigma (Linear.Formula.all s A) smaller
  intro D C term consumer
  exact Lucifer.Nominal.Synchronized.allPrincipalReduction term bodyProducer consumer smaller'

private theorem exProducerPrincipal {G : List Ty} {Gamma : Linear.Context N G} {s : Ty}
    {A : Linear.Formula N (s :: G)} (term : Term G s)
    (producer : CutFree Gamma (Linear.instantiate s term A))
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.ex s A))) :
    Principal Gamma (Linear.Formula.ex s A) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow N
      (Linear.formulaSize (Linear.substituteFormula sigma (Linear.Formula.ex s A))) :=
    @cutsBelowSubstitution N G H sigma (Linear.Formula.ex s A) smaller
  intro D C consumer
  have producer'' : CutFree (substituteContext sigma Gamma)
      (Linear.instantiate s (substitute sigma term) (Linear.substituteFormula (liftSubstitution s sigma) A) ) := by
    simpa only [Linear.substituteInstantiate] using producer'
  exact Lucifer.Nominal.Synchronized.exPrincipalReduction (substitute sigma term) producer'' consumer smaller'

private theorem blockProducerPrincipal {G : List Ty} {Gamma : Linear.Context N G} {s : Ty}
    {allowed : List.Mem s N} {bodies : Linear.Context N (s :: G)} {A : Linear.Formula N (s :: G)}
    (producer : CutFree (bodies ++ Linear.weakenContext s Gamma) A)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.nabla s allowed A))) :
    Principal (bodies.map (Linear.Formula.nabla s allowed) ++ Gamma) (Linear.Formula.nabla s allowed A) := by
  intro H sigma
  let Ps := substituteContext (liftSubstitution s sigma) bodies
  let W := substituteContext sigma Gamma
  have body : CutFree (Ps ++ Linear.weakenContext s W) (Linear.substituteFormula (liftSubstitution s sigma) A) := by
    have h := substituteDerivation producer (liftSubstitution s sigma)
    rw [substituteContextAppend, substituteWeakeningContext] at h
    exact h
  have bound : Linear.formulaSize (Linear.substituteFormula (liftSubstitution s sigma) A) <
      Linear.formulaSize (Linear.Formula.nabla s allowed A) := by rw [Linear.substituteFormulaSize]; simp [Linear.formulaSize]
  have rearrange {Xi : Linear.Context N (s :: H)} {D : Linear.Context N H} {B : Linear.Formula N (s :: H)}
      (use : CutFree (Linear.substituteFormula (liftSubstitution s sigma) A :: Xi ++ Linear.weakenContext s D) B) :
      CutFree ((Ps ++ Xi) ++ Linear.weakenContext s (W ++ D)) B := by
    have reduced := smaller bound body use
    simp only [List.append_assoc, Linear.weakenContext] at reduced
    simp only [List.append_assoc, Linear.weakenContext, List.map_append]
    exact .exchange ((List.perm_append_comm_assoc _ _ _).append_left Ps) reduced
  have resultPerm (Xi : Linear.Context N (s :: H)) (D : Linear.Context N H) :
      ((Ps ++ Xi).map (Linear.Formula.nabla s allowed) ++ (W ++ D)).Perm
        (substituteContext sigma (bodies.map (Linear.Formula.nabla s allowed) ++ Gamma) ++
          (Xi.map (Linear.Formula.nabla s allowed) ++ D)) := by
    rw [substituteContextAppend, substituteNablaContext]
    simp only [List.map_append, List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _
  constructor
  . intro Xi D C use
    exact .exchange (resultPerm Xi D) (.blockL (rearrange use))
  . intro Xi D B use
    exact .exchange (resultPerm Xi D) (.blockR (rearrange use))

private theorem nablaProducerPrincipal {G : List Ty} {Gamma : Linear.Context N G} {s : Ty}
    {allowed : List.Mem s N} {A : Linear.Formula N (s :: G)}
    (producer : CutFree (Linear.weakenContext s Gamma) A)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.nabla s allowed A))) :
    Principal Gamma (Linear.Formula.nabla s allowed A) :=
  blockProducerPrincipal (bodies := []) producer smaller

private theorem genericProducerPrincipal {G : List Ty} {Gamma : Linear.Context N G} {s : Ty}
    {allowed : List.Mem s N} {F A : Linear.Formula N (s :: G)}
    (producer : CutFree (F :: Linear.weakenContext s Gamma) A)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.nabla s allowed A))) :
    Principal (Linear.Formula.nabla s allowed F :: Gamma) (Linear.Formula.nabla s allowed A) :=
  blockProducerPrincipal (bodies := [F]) producer smaller

private theorem tensorPrincipal {G : List Ty} {Gamma Delta : Linear.Context N G}
    {A B : Linear.Formula N G} (left : CutFree Gamma A) (right : CutFree Delta B)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.tensor A B))) :
    Principal (Gamma ++ Delta) (Linear.Formula.tensor A B) := by
  intro H sigma D C consumer
  have left' := substituteDerivation left sigma
  have right' := substituteDerivation right sigma
  have parentSize :
      Linear.formulaSize (Linear.Formula.tensor (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B)) =
        Linear.formulaSize (Linear.Formula.tensor A B) := by
    simpa [Linear.substituteFormula] using
      (Linear.substituteFormulaSize sigma (A := Linear.Formula.tensor A B))
  have smallerLeft :
      Linear.formulaSize (Linear.substituteFormula sigma A) <
        Linear.formulaSize (Linear.Formula.tensor (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B)) := by
    calc
      Linear.formulaSize (Linear.substituteFormula sigma A) = Linear.formulaSize A := Linear.substituteFormulaSize sigma
      _ < Linear.formulaSize (Linear.Formula.tensor A B) := Linear.tensorLeftSmaller A B
      _ = Linear.formulaSize (Linear.Formula.tensor (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B)) :=
        parentSize.symm
  have smallerRight :
      Linear.formulaSize (Linear.substituteFormula sigma B) <
        Linear.formulaSize (Linear.Formula.tensor (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B)) := by
    calc
      Linear.formulaSize (Linear.substituteFormula sigma B) = Linear.formulaSize B := Linear.substituteFormulaSize sigma
      _ < Linear.formulaSize (Linear.Formula.tensor A B) := Linear.tensorRightSmaller A B
      _ = Linear.formulaSize (Linear.Formula.tensor (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B)) :=
        parentSize.symm
  have smaller' : CutsBelow N
      (Linear.formulaSize (Linear.Formula.tensor (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B))) := by
    rw [parentSize]
    exact smaller
  have afterRight := smaller' smallerRight right'
    (.exchange (.swap _ _ _) consumer)
  have afterLeft := smaller' smallerLeft left' (.exchange List.perm_middle afterRight)
  simpa only [substituteContextAppend, List.append_assoc] using afterLeft


private theorem withPrincipal {G : List Ty} {Gamma : Linear.Context N G} {A B : Linear.Formula N G}
    (left : CutFree Gamma A) (right : CutFree Gamma B)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.conj A B))) :
    Principal Gamma (Linear.Formula.conj A B) := by
  intro H sigma
  have left' := substituteDerivation left sigma
  have right' := substituteDerivation right sigma
  have smaller' : CutsBelow N
      (Linear.formulaSize (Linear.substituteFormula sigma (Linear.Formula.conj A B))) :=
    @cutsBelowSubstitution N G H sigma (Linear.Formula.conj A B) smaller
  constructor
  . intro D C consumer
    exact smaller' (Linear.conjLeftSmaller (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B))
      left' consumer
  . intro D C consumer
    exact smaller' (Linear.conjRightSmaller (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B))
      right' consumer

private theorem plusLeftPrincipal {G : List Ty} {Gamma : Linear.Context N G} {A B : Linear.Formula N G}
    (producer : CutFree Gamma A)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.plus A B))) :
    Principal Gamma (Linear.Formula.plus A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow N
      (Linear.formulaSize (Linear.substituteFormula sigma (Linear.Formula.plus A B))) :=
    @cutsBelowSubstitution N G H sigma (Linear.Formula.plus A B) smaller
  intro D C left right
  exact smaller' (Linear.plusLeftSmaller (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B))
    producer' left

private theorem plusRightPrincipal {G : List Ty} {Gamma : Linear.Context N G} {A B : Linear.Formula N G}
    (producer : CutFree Gamma B)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.plus A B))) :
    Principal Gamma (Linear.Formula.plus A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow N
      (Linear.formulaSize (Linear.substituteFormula sigma (Linear.Formula.plus A B))) :=
    @cutsBelowSubstitution N G H sigma (Linear.Formula.plus A B) smaller
  intro D C left right
  exact smaller' (Linear.plusRightSmaller (Linear.substituteFormula sigma A) (Linear.substituteFormula sigma B))
    producer' right

private theorem lolliPrincipal {G : List Ty} {Gamma V D : Linear.Context N G}
    {A B C : Linear.Formula N G} (producer : CutFree (A :: Gamma) B)
    (argument : CutFree V A) (consumer : CutFree (B :: D) C)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.lolli A B))) :
    CutFree (Gamma ++ (V ++ D)) C := by
  have afterA := smaller (Linear.lolliLeftSmaller A B) argument producer
  have afterB := smaller (Linear.lolliRightSmaller A B) afterA consumer
  apply Derives.exchange (List.perm_append_comm_assoc V Gamma D)
  rw [<- List.append_assoc]
  exact afterB

private theorem onLeft {H : List Ty} {G W D : Linear.Context N H} {A X C : Linear.Formula N H}
    (p : (X :: W).Perm (A :: D))
    (red : PrincipalAt G A)
    (main : PrincipalAt G X -> Derives .free (G ++ W) C)
    (commute : forall {T : Linear.Context N H}, W.Perm (A :: T) ->
      Derives .free (X :: (G ++ T)) C) :
    Derives .free (G ++ D) C := by
  rcases Lucifer.Occurrence.cons p with head | tail
  . let .intro eq q := head
    subst A
    exact .exchange (q.append_left G) (main red)
  . let .intro T (.intro q r) := tail
    exact .exchange (List.perm_middle.symm.trans (r.append_left G)) (commute q)

private theorem under {H : List Ty} {G W D : Linear.Context N H} {A C : Linear.Formula N H}
    (L : Linear.Context N H)
    (ih : forall {T : Linear.Context N H}, (L ++ W).Perm (A :: T) ->
      Derives .free (G ++ T) C)
    (p : W.Perm (A :: D)) :
    Derives .free (L ++ (G ++ D)) C :=
  .exchange (List.perm_append_comm_assoc G L D)
    (ih ((p.append_left L).trans List.perm_middle))

/-- Weakening by the assumptions in a reusable context. -/
private theorem weakenReusable {H : List Ty} {G D : Linear.Context N H} {C : Linear.Formula N H}
    (reusable : Linear.Reusable G) (derivation : CutFree D C) : CutFree (G ++ D) C := by
  induction G with
  | nil => exact derivation
  | cons A G ih =>
    cases reusable A (List.Mem.head G) with
    | intro B eq =>
      cases eq
      exact .weaken (ih (fun X mem => reusable X (List.Mem.tail _ mem)))

/-- Contract two adjacent copies of a reusable context, preserving the linear tail. -/
private theorem contractReusable {H : List Ty} {G D : Linear.Context N H} {C : Linear.Formula N H}
    (reusable : Linear.Reusable G) (derivation : CutFree (G ++ (G ++ D)) C) :
    CutFree (G ++ D) C := by
  induction G generalizing D with
  | nil => exact derivation
  | cons A G ih =>
    cases reusable A (List.Mem.head G) with
    | intro B eq =>
      cases eq
      have contracted : CutFree (Linear.Formula.bang B :: (G ++ (G ++ D))) C :=
        .contract (.exchange (List.perm_middle.cons (Linear.Formula.bang B)) derivation)
      apply Derives.exchange List.perm_middle
      apply ih (fun X mem => reusable X (List.Mem.tail _ mem))
      rw [<- List.append_assoc]
      apply Derives.exchange List.perm_middle.symm
      rw [List.append_assoc]
      exact contracted

/-- Remove every occurrence of one promoted body from a context. -/
private noncomputable def strip {H : List Ty} (X : Linear.Formula N H) (W : Linear.Context N H) : Linear.Context N H := by
  classical
  exact W.filter (fun B => decide (Not (B = Linear.Formula.bang X)))

private theorem stripPerm {H : List Ty} (X : Linear.Formula N H) {W V : Linear.Context N H}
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

private theorem dropBang {H : List Ty} (X : Linear.Formula N H) (W : Linear.Context N H) :
    strip X (Linear.Formula.bang X :: W) = strip X W := by
  classical
  unfold strip
  exact List.filter_cons_of_neg (fun h => of_decide_eq_true h rfl)

private theorem keepHead {H : List Ty} {X B : Linear.Formula N H}
    (ne : Not (B = Linear.Formula.bang X)) (W : Linear.Context N H) :
    strip X (B :: W) = B :: strip X W := by
  classical
  unfold strip
  exact List.filter_cons_of_pos (decide_eq_true ne)

/-- Restore an assumption omitted by strip; an omitted bang can be recreated by weakening. -/
private theorem restoreHead {H : List Ty} {G W : Linear.Context N H} {X B C : Linear.Formula N H}
    (derivation : CutFree (G ++ strip X (B :: W)) C) :
    CutFree (B :: (G ++ strip X W)) C := by
  classical
  cases decEq B (Linear.Formula.bang X) with
  | isTrue eq =>
    subst B
    rw [dropBang] at derivation
    exact .weaken derivation
  | isFalse ne =>
    rw [keepHead ne] at derivation
    exact .exchange List.perm_middle derivation

private theorem restore {H : List Ty} {G W : Linear.Context N H} {X C : Linear.Formula N H}
    (derivation : CutFree (G ++ strip X W) C) : CutFree (G ++ W) C := by
  induction W generalizing G with
  | nil => exact derivation
  | cons B W ih =>
    exact .exchange List.perm_middle.symm (ih (G := B :: G) (restoreHead derivation))



-- The current signature admits a nullary function symbol of every sort.
-- Instantiating the new variable with it gives a left inverse on old formulas.
private theorem weakenInj {H : List Ty} (s : Ty) {A B : Linear.Formula N H}
    (eq : Linear.weakenFormula s A = Linear.weakenFormula s B) : A = B := by
  let symbol : FunctionSymbol := { arity := 0, domain := Fin.elim0, result := s }
  let t : Term H s := .apply symbol (fun i => nomatch i)
  have h := congrArg (Linear.substituteFormula (instantiateSubstitution s t)) eq
  simpa only [Linear.instantiateWeakenFormula] using h

private theorem stripWeaken {H : List Ty} (s : Ty) (X : Linear.Formula N H) (W : Linear.Context N H) :
    strip (Linear.weakenFormula s X) (Linear.weakenContext s W) = Linear.weakenContext s (strip X W) := by
  induction W with
  | nil => rfl
  | cons B W ih =>
    change strip _ (Linear.weakenFormula s B :: Linear.weakenContext s W) = _
    by_cases eq : B = Linear.Formula.bang X
    . subst B
      change strip _ (Linear.Formula.bang (Linear.weakenFormula s X) :: _) = _
      rw [dropBang, dropBang, ih]
    . have ne : Not (Linear.weakenFormula s B = Linear.Formula.bang (Linear.weakenFormula s X)) :=
        fun h => eq (weakenInj s (B := Linear.Formula.bang X) h)
      rw [keepHead ne, keepHead eq, ih]
      rfl

private theorem stripAppend {H : List Ty} (X : Linear.Formula N H) (L W : Linear.Context N H) :
    strip X (L ++ W) = strip X L ++ strip X W := by
  unfold strip
  exact List.filter_append ..

private theorem stripNabla {H : List Ty} (s : Ty) (allowed : List.Mem s N)
    (X : Linear.Formula N H) (bodies : Linear.Context N (s :: H)) :
    strip X (bodies.map (Linear.Formula.nabla s allowed)) = bodies.map (Linear.Formula.nabla s allowed) := by
  induction bodies with
  | nil => rfl
  | cons A bodies ih =>
    rw [List.map_cons, keepHead (by intro eq; cases eq), ih]

/-- Restore bound assumptions selected by bang multicut without restoring
    the surrounding assumptions that the multicut is meant to remove. -/
private theorem restorePrefix {H : List Ty} {X C : Linear.Formula N H} (L : Linear.Context N H)
    {G W : Linear.Context N H} (p : CutFree (G ++ (strip X L ++ W)) C) :
    CutFree (L ++ (G ++ W)) C := by
  classical
  induction L generalizing G with
  | nil => exact p
  | cons A L ih =>
    by_cases eq : A = Linear.Formula.bang X
    . subst A
      rw [dropBang] at p
      exact .weaken (ih p)
    . rw [keepHead eq] at p
      have moved : CutFree ((A :: G) ++ (strip X L ++ W)) C :=
        .exchange List.perm_middle p
      exact .exchange List.perm_middle (ih moved)

/-- Multiplicative rules receive one producer context per premise. -/
private theorem mergeBranches {H : List Ty} {G W V : Linear.Context N H} {C : Linear.Formula N H} (L : Linear.Context N H) (g : Linear.Reusable G)
    (d : CutFree (L ++ ((G ++ W) ++ (G ++ V))) C) :
    CutFree (G ++ (L ++ (W ++ V))) C := by
  rw [List.append_assoc G W] at d
  apply contractReusable g
  apply Derives.exchange ((List.perm_append_comm_assoc L G _).append_left G)
  apply Derives.exchange (List.perm_append_comm_assoc L G _)
  exact .exchange (((List.perm_append_comm_assoc W G V).append_left G).append_left L) d

private theorem substituteAll {H : List Ty} {G W : Linear.Context N H} {X C : Linear.Formula N H}
    (g : Linear.Reusable G) (d : CutFree G X) (smaller : CutsBelow N (Linear.formulaSize X + 1))
    (e : CutFree W C) : CutFree (G ++ strip X W) C := by
  classical
  induction e with
  | @id H B =>
    cases decEq B (Linear.Formula.bang X) with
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
  | @tensorR H V W A B _ _ ih1 ih2 =>
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [] g (.tensorR (Gamma := G ++ strip X V) (Delta := G ++ strip X W) ih1 ih2)
  | @tensorL H W A B C _ ih =>
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    have h := restoreHead ih
    have k := restoreHead (G := A :: G) (W := W) (X := X) (B := B) h
    exact .exchange List.perm_middle.symm (.tensorL (.exchange (.swap _ _ _) k))
  | lolliR _ ih =>
    specialize ih g d smaller
    exact .lolliR (restoreHead ih)
  | @lolliL H V W A B C _ _ ih1 ih2 =>
    change CutFree (G ++ strip X (Linear.Formula.lolli A B :: (V ++ W))) C
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    rw [keepHead (B := Linear.Formula.lolli A B) (by intro eq; cases eq)]
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [Linear.Formula.lolli A B] g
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
  | @derelict H W A C _ ih =>
    specialize ih g d smaller
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact contractReusable g (smaller (Nat.lt_succ_self _) d (restoreHead ih))
    | isFalse ne =>
      rw [keepHead (fun eq => ne (Linear.Formula.bang.inj eq))]
      exact .exchange List.perm_middle.symm (.derelict (restoreHead ih))
  | @weaken H W A C _ ih =>
    specialize ih g d smaller
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact ih
    | isFalse ne =>
      rw [keepHead (fun eq => ne (Linear.Formula.bang.inj eq))]
      exact .exchange List.perm_middle.symm (.weaken ih)
  | @contract H W A C _ ih =>
    specialize ih g d smaller
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang, dropBang] at ih
      rw [dropBang]
      exact ih
    | isFalse ne =>
      have keep : Not (Linear.Formula.bang A = Linear.Formula.bang X) := fun eq => ne (Linear.Formula.bang.inj eq)
      rw [keepHead keep, keepHead keep] at ih
      rw [keepHead keep]
      apply Derives.exchange List.perm_middle.symm
      apply Derives.contract
      exact .exchange (List.perm_middle.trans (List.perm_middle.cons _)) ih
  | @allL H W s F t C _ ih =>
    rw [keepHead (B := Linear.Formula.all s F) (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.allL (restoreHead (ih g d smaller)))
  | exR _ ih => exact .exR (ih g d smaller)
  | @allR H W s F _ ih =>
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := Linear.weakenFormula s X) (by rw [Linear.weakenFormula, Linear.substituteFormulaSize]; exact smaller)
    rw [stripWeaken] at h
    apply Derives.allR
    simp only [Linear.weakenContext, List.map_append]; exact h
  | @nablaR H W s allowed F _ ih =>
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := Linear.weakenFormula s X) (by rw [Linear.weakenFormula, Linear.substituteFormulaSize]; exact smaller)
    rw [stripWeaken] at h
    apply Derives.nablaR
    simp only [Linear.weakenContext, List.map_append]; exact h
  | @exL H W s F C _ ih =>
    rw [keepHead (B := Linear.Formula.ex s F) (by intro eq; cases eq)]
    apply Derives.exchange List.perm_middle.symm
    apply Derives.exL
    have h := restoreHead (ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := Linear.weakenFormula s X) (by rw [Linear.weakenFormula, Linear.substituteFormulaSize]; exact smaller))
    rw [stripWeaken] at h
    simp only [Linear.weakenContext, List.map_append]; exact h
  | @nablaL H W s allowed F C _ ih =>
    rw [keepHead (B := Linear.Formula.nabla s allowed F) (by intro eq; cases eq)]
    apply Derives.exchange List.perm_middle.symm
    apply Derives.nablaL
    have h := restoreHead (ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := Linear.weakenFormula s X) (by rw [Linear.weakenFormula, Linear.substituteFormulaSize]; exact smaller))
    rw [stripWeaken] at h
    simp only [Linear.weakenContext, List.map_append]; exact h
  | @generic H W s allowed F C _ ih =>
    rw [keepHead (B := Linear.Formula.nabla s allowed F) (by intro eq; cases eq)]
    apply Derives.exchange List.perm_middle.symm
    apply Derives.generic
    have h := restoreHead (ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := Linear.weakenFormula s X) (by rw [Linear.weakenFormula, Linear.substituteFormulaSize]; exact smaller))
    rw [stripWeaken] at h
    simp only [Linear.weakenContext, List.map_append]; exact h
  | @blockR H W s allowed bodies C _ ih =>
    rw [stripAppend, stripNabla]
    apply Derives.exchange (List.perm_append_comm_assoc _ _ _)
    apply Derives.blockR (Gamma := G ++ strip X W)
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := Linear.weakenFormula s X) (by rw [Linear.weakenFormula, Linear.substituteFormulaSize]; exact smaller)
    rw [stripAppend, stripWeaken] at h
    rw [show substituteContext (weakeningSubstitution s) G = Linear.weakenContext s G from rfl] at h
    have restored := restorePrefix bodies h
    simpa only [Linear.weakenContext, List.map_append] using restored
  | @blockL H W s allowed bodies C _ ih =>
    rw [stripAppend, stripNabla]
    apply Derives.exchange (List.perm_append_comm_assoc _ _ _)
    apply Derives.blockL (Gamma := G ++ strip X W)
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := Linear.weakenFormula s X) (by rw [Linear.weakenFormula, Linear.substituteFormulaSize]; exact smaller)
    rw [stripAppend, stripWeaken] at h
    rw [show substituteContext (weakeningSubstitution s) G = Linear.weakenContext s G from rfl] at h
    have restored := restorePrefix bodies h
    simpa only [Linear.weakenContext, List.map_append] using restored
  | cut h => cases h

end Lucifer.Nominal.Synchronized.Reduction

namespace Lucifer.Nominal.Synchronized.Reduction
open FirstOrder
variable {N : List Ty}

private theorem lolliProducerPrincipal {G : List Ty} {Gamma : Linear.Context N G}
    {A B : Linear.Formula N G} (producer : CutFree (A :: Gamma) B)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.lolli A B))) :
    Principal Gamma (Linear.Formula.lolli A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow N
      (Linear.formulaSize (Linear.substituteFormula sigma (Linear.Formula.lolli A B))) :=
    @cutsBelowSubstitution N G H sigma (Linear.Formula.lolli A B) smaller
  intro V D C argument consumer
  have producer'' : CutFree
      (Linear.substituteFormula sigma A :: substituteContext sigma Gamma)
      (Linear.substituteFormula sigma B) := by
    simpa [substituteContext] using producer'
  exact lolliPrincipal producer'' argument consumer smaller'

private theorem consumer {G : List Ty} {Gamma : Linear.Context N G} {A : Linear.Formula N G}
    (producer : CutFree Gamma A) (principal : Principal Gamma A) :
    Substitutes Gamma A := by
  intro H
  suffices h : forall {W : Linear.Context N H} {C : Linear.Formula N H} (e : CutFree W C)
      {sigma : Substitution G H} {D : Linear.Context N H},
      W.Perm (Linear.substituteFormula sigma A :: D) ->
      CutFree (substituteContext sigma Gamma ++ D) C from
    fun sigma {D C} e => h e List.Perm.rfl
  intro W C e
  induction e with
  | id =>
    intro sigma D p
    cases p.singleton_eq
    simpa using substituteDerivation producer sigma
  | exchange p _ ih =>
    intro sigma D occurrence
    exact ih (p.trans occurrence)
  | oneR =>
    intro sigma D occurrence
    cases occurrence.nil_eq
  | oneL e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e) (fun q => .oneL (ih (sigma := sigma) q))
  | tensorR e f ihE ihF =>
    intro sigma D occurrence
    rcases Lucifer.Occurrence.append occurrence with left | right
    . let .intro T (.intro q r) := left
      apply Derives.exchange (r.append_left (substituteContext sigma Gamma))
      rw [<- List.append_assoc]
      exact .tensorR (ihE (sigma := sigma) q) f
    . let .intro T (.intro q r) := right
      exact .exchange ((List.perm_append_comm_assoc _ _ _).trans
        (r.append_left (substituteContext sigma Gamma)))
        (.tensorR e (ihF (sigma := sigma) q))
  | @tensorL H W X Y C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e)
      (fun q => .tensorL (under [X, Y] (ih (sigma := sigma)) q))
  | @lolliR H W X Y _ ih =>
    intro sigma D occurrence
    exact .lolliR (under [X] (ih (sigma := sigma)) occurrence)
  | @lolliL H V W X Y C e f ihE ihF =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e f)
      (fun q => by
        rcases Lucifer.Occurrence.append q with left | right
        . let .intro U (.intro t r) := left
          apply Derives.exchange ((r.append_left (substituteContext sigma Gamma)).cons
            (Linear.Formula.lolli X Y))
          rw [<- List.append_assoc]
          exact .lolliL (ihE (sigma := sigma) t) f
        . let .intro U (.intro t r) := right
          apply Derives.exchange (((List.perm_append_comm_assoc _ _ _).trans
            (r.append_left (substituteContext sigma Gamma))).cons (Linear.Formula.lolli X Y))
          exact .lolliL e (under [Y] (ihF (sigma := sigma)) t))
  | withR e f ihE ihF =>
    intro sigma D occurrence
    exact .withR (ihE (sigma := sigma) occurrence) (ihF (sigma := sigma) occurrence)
  | @withL1 H W X Y C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.1 e)
      (fun q => .withL1 (under [X] (ih (sigma := sigma)) q))
  | @withL2 H W X Y C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.2 e)
      (fun q => .withL2 (under [Y] (ih (sigma := sigma)) q))
  | plusR1 e ih =>
    intro sigma D occurrence
    exact .plusR1 (ih (sigma := sigma) occurrence)
  | plusR2 e ih =>
    intro sigma D occurrence
    exact .plusR2 (ih (sigma := sigma) occurrence)
  | @plusL H W X Y C e f ihE ihF =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e f)
      (fun q => .plusL (under [X] (ihE (sigma := sigma)) q)
        (under [Y] (ihF (sigma := sigma)) q))
  | topR =>
    intro sigma D occurrence
    exact .topR
  | zeroL =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red) (fun _ => .zeroL)
  | @promote H W X reusable e ih =>
    intro sigma D occurrence
    have memD : List.Mem (Linear.substituteFormula sigma A)
        (Linear.substituteFormula sigma A :: D) := List.mem_cons_self ..
    have mem : List.Mem (Linear.substituteFormula sigma A) W :=
      occurrence.symm.mem_iff.mp memD
    have hbang := reusable _ mem
    cases hbang with
    | intro B eq =>
      have red := principal sigma
      rw [eq] at red
      change False at red
      exact False.elim red
  | @derelict H W X C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.elim)
      (fun q => .derelict (under [X] (ih (sigma := sigma)) q))
  | @weaken H W X C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.elim) (fun q => .weaken (ih (sigma := sigma) q))
  | @contract H W X C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.elim)
      (fun q => .contract (under [Linear.Formula.bang X, Linear.Formula.bang X]
        (ih (sigma := sigma)) q))
  | @allR H W s X e ih =>
    intro sigma D occurrence
    let sigma' := extendTargetSubstitution sigma s
    have q := occurrence.map (Linear.weakenFormula s)
    have q' : (W.map (Linear.weakenFormula s)).Perm
        (Linear.substituteFormula sigma' A :: Linear.weakenContext s D) := by
      have q0 : (W.map (Linear.weakenFormula s)).Perm
          (Linear.weakenFormula s (Linear.substituteFormula sigma A) :: Linear.weakenContext s D) := by
        simpa [Linear.weakenContext] using q
      have eqA : Linear.substituteFormula sigma' A = Linear.weakenFormula s (Linear.substituteFormula sigma A) := by
        rw [show sigma' = extendTargetSubstitution sigma s by rfl, substituteExtendTarget]
      rw [eqA]
      exact q0
    have result := ih (sigma := sigma') (D := Linear.weakenContext s D) q'
    rw [contextSubstituteExtendTarget] at result
    exact .allR (by simpa [Linear.weakenContext] using result)
  | @nablaR H W s allowed X e ih =>
    intro sigma D occurrence
    let sigma' := extendTargetSubstitution sigma s
    have q := occurrence.map (Linear.weakenFormula s)
    have q' : (W.map (Linear.weakenFormula s)).Perm
        (Linear.substituteFormula sigma' A :: Linear.weakenContext s D) := by
      have q0 : (W.map (Linear.weakenFormula s)).Perm
          (Linear.weakenFormula s (Linear.substituteFormula sigma A) :: Linear.weakenContext s D) := by
        simpa [Linear.weakenContext] using q
      have eqA : Linear.substituteFormula sigma' A = Linear.weakenFormula s (Linear.substituteFormula sigma A) := by
        rw [show sigma' = extendTargetSubstitution sigma s by rfl, substituteExtendTarget]
      rw [eqA]
      exact q0
    have result := ih (sigma := sigma') (D := Linear.weakenContext s D) q'
    rw [contextSubstituteExtendTarget] at result
    exact .nablaR (by simpa [Linear.weakenContext] using result)
  | @allL H W s X t C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red t e) (fun q => .allL (under [Linear.instantiate s t X]
        (ih (sigma := sigma)) q))
  | @exR H W s X t e ih =>
    intro sigma D occurrence
    exact .exR (ih (sigma := sigma) occurrence)
  | @exL H W s X C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e) (fun {T} q => by
        let sigma' := extendTargetSubstitution sigma s
        have q' := q.map (Linear.weakenFormula s)
        have q'' :
            (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s X) :: Linear.weakenContext s W).Perm
              (Linear.substituteFormula sigma' A ::
                (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s X) :: Linear.weakenContext s T)) := by
          have q0 := (q'.cons (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s X))).trans
            (.swap _ _ _)
          have eqA : Linear.substituteFormula sigma' A = Linear.weakenFormula s (Linear.substituteFormula sigma A) := by
            rw [show sigma' = extendTargetSubstitution sigma s by rfl, substituteExtendTarget]
          rw [eqA]
          exact q0
        have result := ih (sigma := sigma') q''
        rw [contextSubstituteExtendTarget] at result
        have moveFresh :
            (Linear.weakenContext s (substituteContext sigma Gamma) ++
              Linear.instantiate s (freshTerm s) (Linear.weakenFormula s X) :: Linear.weakenContext s T).Perm
            (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s X) ::
              Linear.weakenContext s (substituteContext sigma Gamma ++ T)) := by
          simp only [Linear.weakenContext, List.map_append]
          exact List.perm_middle
        exact .exL (.exchange moveFresh
          (by simpa [Linear.weakenContext, List.append_assoc] using result)))
  | @nablaL H W s allowed X C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.1 (Xi := []) e) (fun {T} q => by
        let sigma' := extendTargetSubstitution sigma s
        have q' := q.map (Linear.weakenFormula s)
        have q'' :
            (X :: Linear.weakenContext s W).Perm
              (Linear.substituteFormula sigma' A ::
                (X :: Linear.weakenContext s T)) := by
          have q0 := (q'.cons (X)).trans
            (.swap _ _ _)
          have eqA : Linear.substituteFormula sigma' A = Linear.weakenFormula s (Linear.substituteFormula sigma A) := by
            rw [show sigma' = extendTargetSubstitution sigma s by rfl, substituteExtendTarget]
          rw [eqA]
          exact q0
        have result := ih (sigma := sigma') q''
        rw [contextSubstituteExtendTarget] at result
        have moveFresh :
            (Linear.weakenContext s (substituteContext sigma Gamma) ++
              X :: Linear.weakenContext s T).Perm
            (X ::
              Linear.weakenContext s (substituteContext sigma Gamma ++ T)) := by
          simp only [Linear.weakenContext, List.map_append]
          exact List.perm_middle
        exact .nablaL (.exchange moveFresh
          (by simpa [Linear.weakenContext, List.append_assoc] using result)))
  | @generic H W s allowed X C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.2 (Xi := []) e) (fun {T} q => by
        let sigma' := extendTargetSubstitution sigma s
        have q' := q.map (Linear.weakenFormula s)
        have q'' :
            (X :: Linear.weakenContext s W).Perm
              (Linear.substituteFormula sigma' A ::
                (X :: Linear.weakenContext s T)) := by
          have q0 := (q'.cons (X)).trans
            (.swap _ _ _)
          have eqA : Linear.substituteFormula sigma' A = Linear.weakenFormula s (Linear.substituteFormula sigma A) := by
            rw [show sigma' = extendTargetSubstitution sigma s by rfl, substituteExtendTarget]
          rw [eqA]
          exact q0
        have result := ih (sigma := sigma') q''
        rw [contextSubstituteExtendTarget] at result
        have moveFresh :
            (Linear.weakenContext s (substituteContext sigma Gamma) ++
              X :: Linear.weakenContext s T).Perm
            (X ::
              Linear.weakenContext s (substituteContext sigma Gamma ++ T)) := by
          simp only [Linear.weakenContext, List.map_append]
          exact List.perm_middle
        exact .generic (.exchange moveFresh
          (by simpa [Linear.weakenContext, List.append_assoc] using result)))
  | @blockR H W s allowed bodies C e ih =>
    intro sigma D occurrence
    rcases Lucifer.Occurrence.append occurrence with main | side
    . let .intro T (.intro q r) := main
      have mem := q.mem_iff.mpr (List.mem_cons_self ..)
      let .intro X (.intro member eq) := List.mem_map.mp mem
      let .intro L (.intro R atBody) := List.append_of_mem member
      let Xi := L ++ R
      have bodyPerm : bodies.Perm (X :: Xi) := by
        rw [atBody]
        exact List.perm_middle
      have mapped := bodyPerm.map (Linear.Formula.nabla s allowed)
      rw [List.map_cons, eq] at mapped
      have rest := (mapped.symm.trans q).cons_inv
      have red := principal sigma
      rw [<- eq] at red
      have opened := Derives.exchange (bodyPerm.append_right (Linear.weakenContext s W)) e
      have result := red.2 (Xi := Xi) (D := W) opened
      exact .exchange (((rest.append_right W).trans r).append_left (substituteContext sigma Gamma)) result
    . let .intro T (.intro q r) := side
      let sigma' := extendTargetSubstitution sigma s
      have q' : (bodies ++ Linear.weakenContext s W).Perm
          (Linear.substituteFormula sigma' A :: (bodies ++ Linear.weakenContext s T)) := by
        rw [substituteExtendTarget]
        exact ((q.map (Linear.weakenFormula s)).append_left bodies).trans List.perm_middle
      have result := ih (sigma := sigma') q'
      rw [contextSubstituteExtendTarget] at result
      have moved := Derives.exchange (List.perm_append_comm_assoc _ _ _) result
      have rebuilt := Derives.blockR (allowed := allowed) (bodies := bodies)
        (Gamma := substituteContext sigma Gamma ++ T)
        (by simpa only [Linear.weakenContext, List.map_append] using moved)
      exact .exchange ((List.perm_append_comm_assoc _ _ _).trans
        (r.append_left (substituteContext sigma Gamma))) rebuilt
  | @blockL H W s allowed bodies C e ih =>
    intro sigma D occurrence
    rcases Lucifer.Occurrence.append occurrence with main | side
    . let .intro T (.intro q r) := main
      have mem := q.mem_iff.mpr (List.mem_cons_self ..)
      let .intro X (.intro member eq) := List.mem_map.mp mem
      let .intro L (.intro R atBody) := List.append_of_mem member
      let Xi := L ++ R
      have bodyPerm : bodies.Perm (X :: Xi) := by
        rw [atBody]
        exact List.perm_middle
      have mapped := bodyPerm.map (Linear.Formula.nabla s allowed)
      rw [List.map_cons, eq] at mapped
      have rest := (mapped.symm.trans q).cons_inv
      have red := principal sigma
      rw [<- eq] at red
      have opened := Derives.exchange (bodyPerm.append_right (Linear.weakenContext s W)) e
      have result := red.1 (Xi := Xi) (D := W) opened
      exact .exchange (((rest.append_right W).trans r).append_left (substituteContext sigma Gamma)) result
    . let .intro T (.intro q r) := side
      let sigma' := extendTargetSubstitution sigma s
      have q' : (bodies ++ Linear.weakenContext s W).Perm
          (Linear.substituteFormula sigma' A :: (bodies ++ Linear.weakenContext s T)) := by
        rw [substituteExtendTarget]
        exact ((q.map (Linear.weakenFormula s)).append_left bodies).trans List.perm_middle
      have result := ih (sigma := sigma') q'
      rw [contextSubstituteExtendTarget] at result
      have moved := Derives.exchange (List.perm_append_comm_assoc _ _ _) result
      have rebuilt := Derives.blockL (allowed := allowed) (bodies := bodies)
        (Gamma := substituteContext sigma Gamma ++ T)
        (by simpa only [Linear.weakenContext, List.map_append] using moved)
      exact .exchange ((List.perm_append_comm_assoc _ _ _).trans
        (r.append_left (substituteContext sigma Gamma))) rebuilt
  | cut hcut _ _ ihProducer ihConsumer => cases hcut

end Lucifer.Nominal.Synchronized.Reduction


namespace Lucifer.Nominal.Synchronized.Reduction
open FirstOrder
variable {N : List Ty}

/-- Commute left rules through the producer. A right introduction instead
    reduces against the consumer using cuts of strictly smaller formula size. -/
private theorem producer {H : List Ty} {G : Linear.Context N H} {X : Linear.Formula N H}
    (d : CutFree G X) : CutsBelow N (Linear.formulaSize X) -> Substitutes G X := by
  induction d with
  | id => exact fun _ => identitySubstitutes
  | exchange p _ ih =>
    intro small K sigma D C e
    exact .exchange ((p.map _).append_right D) (ih small sigma e)
  | oneR => exact fun _ => consumer .oneR oneRightPrincipal
  | oneL _ ih => intro h K sigma D C e; exact .oneL (ih h sigma e)
  | tensorR p q _ _ => exact fun h => consumer (.tensorR p q) (tensorPrincipal p q h)
  | tensorL _ ih => intro h K sigma D C e; exact .tensorL (ih h sigma e)
  | lolliR p _ => exact fun h => consumer (.lolliR p) (lolliProducerPrincipal p h)
  | lolliL p _ _ ih =>
    intro h K sigma D C e
    simp only [substituteContext, List.map_cons, List.map_append, List.cons_append,
      List.append_assoc, Linear.substituteFormula]
    exact .lolliL (substituteDerivation p sigma) (ih h sigma e)
  | withR p q _ _ => exact fun h => consumer (.withR p q) (withPrincipal p q h)
  | withL1 _ ih => intro h K sigma D C e; exact .withL1 (ih h sigma e)
  | withL2 _ ih => intro h K sigma D C e; exact .withL2 (ih h sigma e)
  | plusR1 p _ => exact fun h => consumer (.plusR1 p) (plusLeftPrincipal p h)
  | plusR2 p _ => exact fun h => consumer (.plusR2 p) (plusRightPrincipal p h)
  | plusL _ _ ih jh => intro h K sigma D C e; exact .plusL (ih h sigma e) (jh h sigma e)
  | topR => exact fun _ => consumer .topR (topPrincipal _)
  | zeroL => intro h K sigma D C e; exact .zeroL
  | @promote H G X g p _ =>
    intro small K sigma D C e
    have bound : CutsBelow N (Linear.formulaSize (Linear.substituteFormula sigma X) + 1) := by
      rw [Linear.substituteFormulaSize, Nat.add_comm]
      exact small
    have h := substituteAll (reusableSubstitute sigma g) (substituteDerivation p sigma) bound e
    change CutFree (_ ++ strip _ (Linear.Formula.bang (Linear.substituteFormula sigma X) :: D)) C at h
    rw [dropBang] at h
    exact restore h
  | derelict _ ih => intro h K sigma D C e; exact .derelict (ih h sigma e)
  | weaken _ ih => intro h K sigma D C e; exact .weaken (ih h sigma e)
  | contract _ ih => intro h K sigma D C e; exact .contract (ih h sigma e)
  | allR p _ => exact fun h => consumer (.allR p) (allProducerPrincipal p h)
  | exR p _ => exact fun h => consumer (.exR p) (exProducerPrincipal _ p h)
  | @allL H G s A t X _ ih =>
    intro h K sigma D C e
    apply Derives.allL (t := substitute sigma t)
    have k := ih h sigma e
    change CutFree (Linear.instantiate s (substitute sigma t)
      (Linear.substituteFormula (liftSubstitution s sigma) A) :: (substituteContext sigma G ++ D)) C
    change CutFree (Linear.substituteFormula sigma (Linear.instantiate s t A) ::
      (substituteContext sigma G ++ D)) C at k
    rw [Linear.substituteInstantiate] at k
    exact k
  | @exL H G s A X p ih =>
    intro h K sigma D C e
    apply Derives.exL
    have bound : CutsBelow N (Linear.formulaSize (Linear.weakenFormula s X)) := by
      rw [Linear.weakenFormula, Linear.substituteFormulaSize]
      exact h
    have e' := substituteDerivation e (weakeningSubstitution s)
    have k := ih bound (liftSubstitution s sigma) (D := Linear.weakenContext s D)
      (C := Linear.weakenFormula s C) (by rw [substituteWeakeningCommutes]; exact e')
    change CutFree (Linear.substituteFormula (liftSubstitution s sigma)
      (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s A)) ::
      (substituteContext (liftSubstitution s sigma) (Linear.weakenContext s G) ++ Linear.weakenContext s D))
      (Linear.weakenFormula s C) at k
    rw [Linear.substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext] at k
    change CutFree (Linear.instantiate s (freshTerm s)
      (Linear.weakenFormula s (Linear.substituteFormula (liftSubstitution s sigma) A)) ::
      Linear.weakenContext s (substituteContext sigma G ++ D)) (Linear.weakenFormula s C)
    simp only [Linear.weakenContext, List.map_append]
    exact k
  | @nablaL H G s allowed A X p ih =>
    intro h K sigma D C e
    apply Derives.nablaL (Gamma := substituteContext sigma G ++ D)
    have bound : CutsBelow N (Linear.formulaSize (Linear.weakenFormula s X)) := by
      rw [Linear.weakenFormula, Linear.substituteFormulaSize]
      exact h
    have e' := substituteDerivation e (weakeningSubstitution s)
    have k := ih bound (liftSubstitution s sigma) (D := Linear.weakenContext s D)
      (C := Linear.weakenFormula s C) (by rw [substituteWeakeningCommutes]; exact e')
    change CutFree (Linear.substituteFormula (liftSubstitution s sigma) A ::
      (substituteContext (liftSubstitution s sigma) (Linear.weakenContext s G) ++ Linear.weakenContext s D))
      (Linear.weakenFormula s C) at k
    rw [substituteWeakeningContext] at k
    simpa only [Linear.weakenContext, List.map_append] using k
  | nablaR p _ => exact fun h => consumer (.nablaR p) (nablaProducerPrincipal p h)
  | generic p _ => exact fun h => consumer (.generic p) (genericProducerPrincipal p h)
  | blockR p _ => exact fun h => consumer (.blockR p) (blockProducerPrincipal p h)
  | @blockL H G s allowed bodies X p ih =>
    intro h K sigma D C e
    have bound : CutsBelow N (Linear.formulaSize (Linear.weakenFormula s X)) := by
      rw [Linear.weakenFormula, Linear.substituteFormulaSize]
      exact h
    have e' := substituteDerivation e (weakeningSubstitution s)
    have k := ih bound (liftSubstitution s sigma) (D := Linear.weakenContext s D)
      (C := Linear.weakenFormula s C) (by rw [substituteWeakeningCommutes]; exact e')
    rw [substituteContextAppend, substituteWeakeningContext] at k
    have body : CutFree (substituteContext (liftSubstitution s sigma) bodies ++
        Linear.weakenContext s (substituteContext sigma G ++ D)) (Linear.weakenFormula s C) := by
      simpa only [Linear.weakenContext, List.map_append, List.append_assoc] using k
    have result := Derives.blockL (allowed := allowed) body
    simpa only [substituteContextAppend, substituteNablaContext, List.append_assoc] using result
  | cut eq => cases eq

private theorem cutsBelow (n : Nat) : CutsBelow N n := by
  induction n with
  | zero => intro H D B C G lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro H D B C G lt p e
    have bound : CutsBelow N (Linear.formulaSize B) := by
      intro K V A F W ltA
      exact ih (Nat.lt_of_lt_of_le ltA (Nat.le_of_lt_succ lt))
    have k := producer p bound (identitySubstitution H) (D := D) (C := C)
      (by rw [Linear.substituteFormulaIdentity]; exact e)
    have ctx : substituteContext (identitySubstitution H) G = G := by
      unfold substituteContext
      simp only [show Linear.substituteFormula (identitySubstitution H) = id from
        funext Linear.substituteFormulaIdentity, List.map_id]
    rw [ctx] at k
    exact k

end Lucifer.Nominal.Synchronized.Reduction

namespace Lucifer.Nominal.Synchronized
open FirstOrder
variable {N : List Ty}

/-- Replace one displayed linear assumption by its cut-free producer. -/
theorem cutAdmissible {H : List Ty} {G D : Linear.Context N H} {A C : Linear.Formula N H}
    (p : CutFree G A) (e : CutFree (A :: D) C) : CutFree (G ++ D) C :=
  Reduction.cutsBelow (Linear.formulaSize A + 1) (Nat.lt_succ_self _) p e

/-- Every derivable first-order sequent has a cut-free derivation. -/
theorem cutElimination {H : List Ty} {G : Linear.Context N H} {C : Linear.Formula N H}
    (d : Provable G C) : CutFree G C := by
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
  | cut _ _ _ ih1 ih2 => exact cutAdmissible ih1 ih2

end Lucifer.Nominal.Synchronized
