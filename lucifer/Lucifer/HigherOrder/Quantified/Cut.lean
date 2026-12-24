import Lucifer.HigherOrder.Quantified.Derivation
import Lucifer.Metatheory.Occurrence

/-! Context S propTy permutation helpers for higher-order quantified cut reductions. These operate
    on typed formula contexts without unfolding the formula syntax. -/
namespace Lucifer.HigherOrder.Quantified.Reduction

variable {S : Signature} {propTy : Ty S.arity}

open Lucifer.Occurrence

/-- A producer can be cut into any substitution instance of a consumer. -/
def Substitutes {G : List (Ty S.arity)} (Gamma : Context S propTy G) (A : Formula S propTy G) : Prop :=
  forall {H : List (Ty S.arity)} (sigma : Substitution S G H) {D : Context S propTy H} {C : Formula S propTy H},
    Derives .free (substituteFormula sigma A :: D) C ->
    Derives .free (substituteContext sigma Gamma ++ D) C

theorem identitySubstitutes {G : List (Ty S.arity)} {A : Formula S propTy G} : Substitutes [A] A := by
  intro H sigma D C e
  exact e

@[simp] theorem substituteContextAppend {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (Gamma Delta : Context S propTy G) :
    substituteContext sigma (Gamma ++ Delta) =
      substituteContext sigma Gamma ++ substituteContext sigma Delta := by
  simp [substituteContext]

def extendTargetSubstitution {G H : List (Ty S.arity)} (sigma : Substitution S G H) (s : Ty S.arity) :
    Substitution S G (s :: H) :=
  composeSubstitution sigma (weakeningSubstitution s)

@[simp] theorem substituteExtendTarget {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (s : Ty S.arity) (A : Formula S propTy G) :
    substituteFormula (extendTargetSubstitution sigma s) A =
      weakenFormula s (substituteFormula sigma A) := by
  unfold extendTargetSubstitution weakenFormula
  exact (substituteFormulaComposition sigma (weakeningSubstitution s) A).symm

@[simp] theorem contextSubstituteExtendTarget {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (s : Ty S.arity) (Gamma : Context S propTy G) :
    substituteContext (extendTargetSubstitution sigma s) Gamma =
      weakenContext s (substituteContext sigma Gamma) := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [substituteContext, List.map_cons]
    rw [substituteExtendTarget]
    exact congrArg (List.cons (weakenFormula s (substituteFormula sigma A))) ih

@[simp] theorem substituteContextComposition {G H K : List (Ty S.arity)}
    (sigma : Substitution S G H) (tau : Substitution S H K) (Gamma : Context S propTy G) :
    substituteContext tau (substituteContext sigma Gamma) =
      substituteContext (composeSubstitution sigma tau) Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    change substituteFormula tau (substituteFormula sigma A) ::
        substituteContext tau (substituteContext sigma Gamma) =
      substituteFormula (composeSubstitution sigma tau) A ::
        substituteContext (composeSubstitution sigma tau) Gamma
    rw [substituteFormulaComposition, ih]

theorem substitutesWeaken {G : List (Ty S.arity)} {Gamma : Context S propTy G} {A : Formula S propTy G}
    (substitutes : Substitutes Gamma A) (s : Ty S.arity) :
    Substitutes (weakenContext s Gamma) (weakenFormula s A) := by
  intro H tau D C consumer
  have consumer' : Derives .free
      (substituteFormula (composeSubstitution (weakeningSubstitution s) tau) A :: D) C := by
    simpa [weakenFormula, substituteFormulaComposition] using consumer
  have result := substitutes (composeSubstitution (weakeningSubstitution s) tau) consumer'
  rw [show substituteContext tau (weakenContext s Gamma) =
      substituteContext (composeSubstitution (weakeningSubstitution s) tau) Gamma by
        exact substituteContextComposition (weakeningSubstitution s) tau Gamma]
  exact result

theorem substitutesSubstitute {G H : List (Ty S.arity)} {Gamma : Context S propTy G} {A : Formula S propTy G}
    (substitutes : Substitutes Gamma A) (sigma : Substitution S G H) :
    Substitutes (substituteContext sigma Gamma) (substituteFormula sigma A) := by
  intro K tau D C consumer
  have consumer' : Derives .free
      (substituteFormula (composeSubstitution sigma tau) A :: D) C := by
    simpa [substituteFormulaComposition] using consumer
  have result := substitutes (composeSubstitution sigma tau) consumer'
  have hctx := substituteContextComposition sigma tau Gamma
  rw [hctx.symm] at result
  exact result

private def PrincipalAt {G : List (Ty S.arity)} (Gamma : Context S propTy G) : Formula S propTy G -> Prop
  | .atom _ | .top => True
  | .one => forall {D : Context S propTy G} {C : Formula S propTy G},
      CutFree D C -> CutFree (Gamma ++ D) C
  | .tensor A B => forall {D : Context S propTy G} {C : Formula S propTy G},
      CutFree (A :: B :: D) C -> CutFree (Gamma ++ D) C
  | .lolli A B => forall {V D : Context S propTy G} {C : Formula S propTy G},
      CutFree V A -> CutFree (B :: D) C -> CutFree (Gamma ++ (V ++ D)) C
  | .conj A B =>
      (forall {D : Context S propTy G} {C : Formula S propTy G},
        CutFree (A :: D) C -> CutFree (Gamma ++ D) C) /\
      (forall {D : Context S propTy G} {C : Formula S propTy G},
        CutFree (B :: D) C -> CutFree (Gamma ++ D) C)
  | .plus A B => forall {D : Context S propTy G} {C : Formula S propTy G},
      CutFree (A :: D) C -> CutFree (B :: D) C -> CutFree (Gamma ++ D) C
  | .zero => forall {D : Context S propTy G} {C : Formula S propTy G}, CutFree (Gamma ++ D) C
  | .bang _ => False
  | .all s A => forall {D : Context S propTy G} {C : Formula S propTy G} (term : Term S G s),
      CutFree (instantiate s term A :: D) C -> CutFree (Gamma ++ D) C
  | .ex s A => forall {D : Context S propTy G} {C : Formula S propTy G},
      CutFree (A :: weakenContext s D)
        (weakenFormula s C) -> CutFree (Gamma ++ D) C

private def Principal {G : List (Ty S.arity)} (Gamma : Context S propTy G) (A : Formula S propTy G) : Prop :=
  forall {H : List (Ty S.arity)} (sigma : Substitution S G H),
    PrincipalAt (substituteContext sigma Gamma) (substituteFormula sigma A)

private theorem atomPrincipal {G : List (Ty S.arity)} {Gamma : Context S propTy G}
    {a : Linear.Atom S propTy G} :
    Principal Gamma (.atom a) := by
  intro H sigma
  trivial

private theorem topPrincipal {G : List (Ty S.arity)} (Gamma : Context S propTy G) :
    Principal Gamma (Formula.top : Formula S propTy G) := by
  intro H sigma
  trivial

private theorem oneRightPrincipal {G : List (Ty S.arity)} :
    Principal ([] : Context S propTy G) (Formula.one : Formula S propTy G) := by
  intro H sigma
  intro D C e
  exact e

private theorem zeroLeftPrincipal {G : List (Ty S.arity)} (Gamma : Context S propTy G) :
    Principal (Formula.zero :: Gamma) (Formula.zero : Formula S propTy G) := by
  intro H sigma
  intro D C
  exact .zeroL

private theorem cutsBelowSubstitution {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    {A : Formula S propTy G} (smaller : CutsBelow (S := S) (p := propTy) (formulaSize A)) :
    CutsBelow (S := S) (p := propTy) (formulaSize (substituteFormula sigma A)) := by
  intro K D B C Gamma hsize producer consumer
  have hsize' : formulaSize B < formulaSize A := by
    simpa only [substituteFormulaSize] using hsize
  exact smaller hsize' producer consumer

private theorem allProducerPrincipal {G : List (Ty S.arity)} {Gamma : Context S propTy G} {s : Ty S.arity}
    {A : Formula S propTy (s :: G)}
    (producer : CutFree (weakenContext s Gamma) A)
    (smaller : CutsBelow (S := S) (p := propTy) (formulaSize (Formula.all s A))) :
    Principal Gamma (Formula.all s A) := by
  intro H sigma
  have bodyProducer := substituteDerivation producer (liftSubstitution s sigma)
  rw [substituteWeakeningContext] at bodyProducer
  have smaller' : CutsBelow (S := S) (p := propTy)
      (formulaSize (substituteFormula sigma (Formula.all s A))) :=
    @cutsBelowSubstitution S propTy G H sigma (Formula.all s A) smaller
  intro D C term consumer
  exact Lucifer.HigherOrder.Quantified.allPrincipalReduction term bodyProducer consumer smaller'

private theorem exProducerPrincipal {G : List (Ty S.arity)} {Gamma : Context S propTy G} {s : Ty S.arity}
    {A : Formula S propTy (s :: G)} (term : Term S G s)
    (producer : CutFree Gamma (instantiate s term A))
    (smaller : CutsBelow (S := S) (p := propTy) (formulaSize (Formula.ex s A))) :
    Principal Gamma (Formula.ex s A) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow (S := S) (p := propTy)
      (formulaSize (substituteFormula sigma (Formula.ex s A))) :=
    @cutsBelowSubstitution S propTy G H sigma (Formula.ex s A) smaller
  intro D C consumer
  have producer'' : CutFree (substituteContext sigma Gamma)
      (instantiate s (substitute sigma term) (substituteFormula (liftSubstitution s sigma) A) ) := by
    simpa only [substituteInstantiate] using producer'
  exact Lucifer.HigherOrder.Quantified.exPrincipalReduction (substitute sigma term) producer'' consumer smaller'

private theorem tensorPrincipal {G : List (Ty S.arity)} {Gamma Delta : Context S propTy G}
    {A B : Formula S propTy G} (left : CutFree Gamma A) (right : CutFree Delta B)
    (smaller : CutsBelow (S := S) (p := propTy) (formulaSize (Formula.tensor A B))) :
    Principal (Gamma ++ Delta) (Formula.tensor A B) := by
  intro H sigma D C consumer
  have left' := substituteDerivation left sigma
  have right' := substituteDerivation right sigma
  have parentSize :
      formulaSize (Formula.tensor (substituteFormula sigma A) (substituteFormula sigma B)) =
        formulaSize (Formula.tensor A B) := by
    simpa [substituteFormula] using
      (substituteFormulaSize sigma (A := Formula.tensor A B))
  have smallerLeft :
      formulaSize (substituteFormula sigma A) <
        formulaSize (Formula.tensor (substituteFormula sigma A) (substituteFormula sigma B)) := by
    calc
      formulaSize (substituteFormula sigma A) = formulaSize A := substituteFormulaSize sigma
      _ < formulaSize (Formula.tensor A B) := tensorLeftSmaller A B
      _ = formulaSize (Formula.tensor (substituteFormula sigma A) (substituteFormula sigma B)) :=
        parentSize.symm
  have smallerRight :
      formulaSize (substituteFormula sigma B) <
        formulaSize (Formula.tensor (substituteFormula sigma A) (substituteFormula sigma B)) := by
    calc
      formulaSize (substituteFormula sigma B) = formulaSize B := substituteFormulaSize sigma
      _ < formulaSize (Formula.tensor A B) := tensorRightSmaller A B
      _ = formulaSize (Formula.tensor (substituteFormula sigma A) (substituteFormula sigma B)) :=
        parentSize.symm
  have smaller' : CutsBelow (S := S) (p := propTy)
      (formulaSize (Formula.tensor (substituteFormula sigma A) (substituteFormula sigma B))) := by
    rw [parentSize]
    exact smaller
  have afterRight := smaller' smallerRight right'
    (.exchange (.swap _ _ _) consumer)
  have afterLeft := smaller' smallerLeft left' (.exchange List.perm_middle afterRight)
  simpa only [substituteContextAppend, List.append_assoc] using afterLeft


private theorem withPrincipal {G : List (Ty S.arity)} {Gamma : Context S propTy G} {A B : Formula S propTy G}
    (left : CutFree Gamma A) (right : CutFree Gamma B)
    (smaller : CutsBelow (S := S) (p := propTy) (formulaSize (Formula.conj A B))) :
    Principal Gamma (Formula.conj A B) := by
  intro H sigma
  have left' := substituteDerivation left sigma
  have right' := substituteDerivation right sigma
  have smaller' : CutsBelow (S := S) (p := propTy)
      (formulaSize (substituteFormula sigma (Formula.conj A B))) :=
    @cutsBelowSubstitution S propTy G H sigma (Formula.conj A B) smaller
  constructor
  . intro D C consumer
    exact smaller' (conjLeftSmaller (substituteFormula sigma A) (substituteFormula sigma B))
      left' consumer
  . intro D C consumer
    exact smaller' (conjRightSmaller (substituteFormula sigma A) (substituteFormula sigma B))
      right' consumer

private theorem plusLeftPrincipal {G : List (Ty S.arity)} {Gamma : Context S propTy G} {A B : Formula S propTy G}
    (producer : CutFree Gamma A)
    (smaller : CutsBelow (S := S) (p := propTy) (formulaSize (Formula.plus A B))) :
    Principal Gamma (Formula.plus A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow (S := S) (p := propTy)
      (formulaSize (substituteFormula sigma (Formula.plus A B))) :=
    @cutsBelowSubstitution S propTy G H sigma (Formula.plus A B) smaller
  intro D C left right
  exact smaller' (plusLeftSmaller (substituteFormula sigma A) (substituteFormula sigma B))
    producer' left

private theorem plusRightPrincipal {G : List (Ty S.arity)} {Gamma : Context S propTy G} {A B : Formula S propTy G}
    (producer : CutFree Gamma B)
    (smaller : CutsBelow (S := S) (p := propTy) (formulaSize (Formula.plus A B))) :
    Principal Gamma (Formula.plus A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow (S := S) (p := propTy)
      (formulaSize (substituteFormula sigma (Formula.plus A B))) :=
    @cutsBelowSubstitution S propTy G H sigma (Formula.plus A B) smaller
  intro D C left right
  exact smaller' (plusRightSmaller (substituteFormula sigma A) (substituteFormula sigma B))
    producer' right

private theorem lolliPrincipal {G : List (Ty S.arity)} {Gamma V D : Context S propTy G}
    {A B C : Formula S propTy G} (producer : CutFree (A :: Gamma) B)
    (argument : CutFree V A) (consumer : CutFree (B :: D) C)
    (smaller : CutsBelow (S := S) (p := propTy) (formulaSize (Formula.lolli A B))) :
    CutFree (Gamma ++ (V ++ D)) C := by
  have afterA := smaller (lolliLeftSmaller A B) argument producer
  have afterB := smaller (lolliRightSmaller A B) afterA consumer
  apply Derives.exchange (List.perm_append_comm_assoc V Gamma D)
  rw [<- List.append_assoc]
  exact afterB

private theorem onLeft {H : List (Ty S.arity)} {G W D : Context S propTy H} {A X C : Formula S propTy H}
    (p : (X :: W).Perm (A :: D))
    (red : PrincipalAt G A)
    (main : PrincipalAt G X -> Derives .free (G ++ W) C)
    (commute : forall {T : Context S propTy H}, W.Perm (A :: T) ->
      Derives .free (X :: (G ++ T)) C) :
    Derives .free (G ++ D) C := by
  rcases Lucifer.Occurrence.cons p with head | tail
  . let .intro eq q := head
    subst A
    exact .exchange (q.append_left G) (main red)
  . let .intro T (.intro q r) := tail
    exact .exchange (List.perm_middle.symm.trans (r.append_left G)) (commute q)

private theorem under {H : List (Ty S.arity)} {G W D : Context S propTy H} {A C : Formula S propTy H}
    (L : Context S propTy H)
    (ih : forall {T : Context S propTy H}, (L ++ W).Perm (A :: T) ->
      Derives .free (G ++ T) C)
    (p : W.Perm (A :: D)) :
    Derives .free (L ++ (G ++ D)) C :=
  .exchange (List.perm_append_comm_assoc G L D)
    (ih ((p.append_left L).trans List.perm_middle))

/-- Weakening by the assumptions in a reusable context. -/
private theorem weakenReusable {H : List (Ty S.arity)} {G D : Context S propTy H} {C : Formula S propTy H}
    (reusable : Reusable G) (derivation : CutFree D C) : CutFree (G ++ D) C := by
  induction G with
  | nil => exact derivation
  | cons A G ih =>
    cases reusable A (List.Mem.head G) with
    | intro B eq =>
      cases eq
      exact .weaken (ih (fun X mem => reusable X (List.Mem.tail _ mem)))

/-- Contract two adjacent copies of a reusable context, preserving the linear tail. -/
private theorem contractReusable {H : List (Ty S.arity)} {G D : Context S propTy H} {C : Formula S propTy H}
    (reusable : Reusable G) (derivation : CutFree (G ++ (G ++ D)) C) :
    CutFree (G ++ D) C := by
  induction G generalizing D with
  | nil => exact derivation
  | cons A G ih =>
    cases reusable A (List.Mem.head G) with
    | intro B eq =>
      cases eq
      have contracted : CutFree (Formula.bang B :: (G ++ (G ++ D))) C :=
        .contract (.exchange (List.perm_middle.cons (Formula.bang B)) derivation)
      apply Derives.exchange List.perm_middle
      apply ih (fun X mem => reusable X (List.Mem.tail _ mem))
      rw [<- List.append_assoc]
      apply Derives.exchange List.perm_middle.symm
      rw [List.append_assoc]
      exact contracted

/-- Remove every occurrence of one promoted body from a context. -/
private noncomputable def strip {H : List (Ty S.arity)} (X : Formula S propTy H) (W : Context S propTy H) : Context S propTy H := by
  classical
  exact W.filter (fun B => decide (Not (B = Formula.bang X)))

private theorem stripPerm {H : List (Ty S.arity)} (X : Formula S propTy H) {W V : Context S propTy H}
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

private theorem dropBang {H : List (Ty S.arity)} (X : Formula S propTy H) (W : Context S propTy H) :
    strip X (Formula.bang X :: W) = strip X W := by
  classical
  unfold strip
  exact List.filter_cons_of_neg (fun h => of_decide_eq_true h rfl)

private theorem keepHead {H : List (Ty S.arity)} {X B : Formula S propTy H}
    (ne : Not (B = Formula.bang X)) (W : Context S propTy H) :
    strip X (B :: W) = B :: strip X W := by
  classical
  unfold strip
  exact List.filter_cons_of_pos (decide_eq_true ne)

/-- Restore an assumption omitted by strip; an omitted bang can be recreated by weakening. -/
private theorem restoreHead {H : List (Ty S.arity)} {G W : Context S propTy H} {X B C : Formula S propTy H}
    (derivation : CutFree (G ++ strip X (B :: W)) C) :
    CutFree (B :: (G ++ strip X W)) C := by
  classical
  cases decEq B (Formula.bang X) with
  | isTrue eq =>
    subst B
    rw [dropBang] at derivation
    exact .weaken derivation
  | isFalse ne =>
    rw [keepHead ne] at derivation
    exact .exchange List.perm_middle derivation

private theorem restore {H : List (Ty S.arity)} {G W : Context S propTy H} {X C : Formula S propTy H}
    (derivation : CutFree (G ++ strip X W) C) : CutFree (G ++ W) C := by
  induction W generalizing G with
  | nil => exact derivation
  | cons B W ih =>
    exact .exchange List.perm_middle.symm (ih (G := B :: G) (restoreHead derivation))


/-- Restore extra omissions after extending the variable scope. No reflection
    of formula equality under weakening is required: any extra omitted
    assumption is an exponential, so structural weakening can restore it. -/
private theorem restoreStripWeaken {H : List (Ty S.arity)} (s : Ty S.arity)
    (X : Formula S propTy H) (W : Context S propTy H)
    {G : Context S propTy (s :: H)} {C : Formula S propTy (s :: H)}
    (d : CutFree (G ++ strip (weakenFormula s X) (weakenContext s W)) C) :
    CutFree (G ++ weakenContext s (strip X W)) C := by
  induction W generalizing G with
  | nil => exact d
  | cons B W ih =>
    by_cases eq : B = Formula.bang X
    . subst B
      change CutFree (G ++ strip (weakenFormula s X)
        (Formula.bang (weakenFormula s X) :: weakenContext s W)) C at d
      rw [dropBang] at d
      rw [dropBang]
      exact ih d
    . rw [keepHead eq]
      have h := restoreHead (W := weakenContext s W) (B := weakenFormula s B) d
      have k := ih (G := weakenFormula s B :: G) h
      exact .exchange List.perm_middle.symm k

/-- Multiplicative rules receive one producer context per premise. -/
private theorem mergeBranches {H : List (Ty S.arity)} {G W V : Context S propTy H} {C : Formula S propTy H} (L : Context S propTy H) (g : Reusable G)
    (d : CutFree (L ++ ((G ++ W) ++ (G ++ V))) C) :
    CutFree (G ++ (L ++ (W ++ V))) C := by
  rw [List.append_assoc G W] at d
  apply contractReusable g
  apply Derives.exchange ((List.perm_append_comm_assoc L G _).append_left G)
  apply Derives.exchange (List.perm_append_comm_assoc L G _)
  exact .exchange (((List.perm_append_comm_assoc W G V).append_left G).append_left L) d

private theorem substituteAll {H : List (Ty S.arity)} {G W : Context S propTy H} {X C : Formula S propTy H}
    (g : Reusable G) (d : CutFree G X) (smaller : CutsBelow (S := S) (p := propTy) (formulaSize X + 1))
    (e : CutFree W C) : CutFree (G ++ strip X W) C := by
  classical
  induction e with
  | @id H B =>
    cases decEq B (Formula.bang X) with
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
    change CutFree (G ++ strip X (Formula.lolli A B :: (V ++ W))) C
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    rw [keepHead (B := Formula.lolli A B) (by intro eq; cases eq)]
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [Formula.lolli A B] g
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
      rw [keepHead (fun eq => ne (Formula.bang.inj eq))]
      exact .exchange List.perm_middle.symm (.derelict (restoreHead ih))
  | @weaken H W A C _ ih =>
    specialize ih g d smaller
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact ih
    | isFalse ne =>
      rw [keepHead (fun eq => ne (Formula.bang.inj eq))]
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
      have keep : Not (Formula.bang A = Formula.bang X) := fun eq => ne (Formula.bang.inj eq)
      rw [keepHead keep, keepHead keep] at ih
      rw [keepHead keep]
      apply Derives.exchange List.perm_middle.symm
      apply Derives.contract
      exact .exchange (List.perm_middle.trans (List.perm_middle.cons _)) ih
  | @allL H W s F t C _ ih =>
    rw [keepHead (B := Formula.all s F) (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.allL (restoreHead (ih g d smaller)))
  | exR _ ih => exact .exR (ih g d smaller)
  | @allR H W s F _ ih =>
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := weakenFormula s X) (by rw [weakenFormula, substituteFormulaSize]; exact smaller)
    have h := restoreStripWeaken s X W h
    apply Derives.allR
    simp only [weakenContext, List.map_append]; exact h
  | @exL H W s F C _ ih =>
    rw [keepHead (B := Formula.ex s F) (by intro eq; cases eq)]
    apply Derives.exchange List.perm_middle.symm
    apply Derives.exL
    have h := restoreHead (ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := weakenFormula s X) (by rw [weakenFormula, substituteFormulaSize]; exact smaller))
    have h := restoreStripWeaken s X W (G := F :: weakenContext s G) h
    simp only [weakenContext, List.map_append]; exact h
  | cut h => cases h


private theorem lolliProducerPrincipal {G : List (Ty S.arity)} {Gamma : Context S propTy G}
    {A B : Formula S propTy G} (producer : CutFree (A :: Gamma) B)
    (smaller : CutsBelow (S := S) (p := propTy) (formulaSize (Formula.lolli A B))) :
    Principal Gamma (Formula.lolli A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow (S := S) (p := propTy)
      (formulaSize (substituteFormula sigma (Formula.lolli A B))) :=
    @cutsBelowSubstitution S propTy G H sigma (Formula.lolli A B) smaller
  intro V D C argument consumer
  have producer'' : CutFree
      (substituteFormula sigma A :: substituteContext sigma Gamma)
      (substituteFormula sigma B) := by
    simpa [substituteContext] using producer'
  exact lolliPrincipal producer'' argument consumer smaller'

private theorem consumer {G : List (Ty S.arity)} {Gamma : Context S propTy G} {A : Formula S propTy G}
    (producer : CutFree Gamma A) (principal : Principal Gamma A) :
    Substitutes Gamma A := by
  intro H
  suffices h : forall {W : Context S propTy H} {C : Formula S propTy H} (e : CutFree W C)
      {sigma : Substitution S G H} {D : Context S propTy H},
      W.Perm (substituteFormula sigma A :: D) ->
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
            (Formula.lolli X Y))
          rw [<- List.append_assoc]
          exact .lolliL (ihE (sigma := sigma) t) f
        . let .intro U (.intro t r) := right
          apply Derives.exchange (((List.perm_append_comm_assoc _ _ _).trans
            (r.append_left (substituteContext sigma Gamma))).cons (Formula.lolli X Y))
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
    have memD : List.Mem (substituteFormula sigma A)
        (substituteFormula sigma A :: D) := List.mem_cons_self ..
    have mem : List.Mem (substituteFormula sigma A) W :=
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
      (fun q => .contract (under [Formula.bang X, Formula.bang X]
        (ih (sigma := sigma)) q))
  | @allR H W s X e ih =>
    intro sigma D occurrence
    let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
    have q := occurrence.map (weakenFormula s)
    have q' : (W.map (weakenFormula s)).Perm
        (substituteFormula sigma' A :: weakenContext s D) := by
      have q0 : (W.map (weakenFormula s)).Perm
          (weakenFormula s (substituteFormula sigma A) :: weakenContext s D) := by
        simpa [weakenContext] using q
      have eqA : substituteFormula sigma' A = weakenFormula s (substituteFormula sigma A) := by
        rw [show (sigma' : Substitution S G (s :: H)) = (extendTargetSubstitution sigma s : Substitution S G (s :: H)) by rfl, substituteExtendTarget]
      rw [eqA]
      exact q0
    have result := ih (sigma := sigma') (D := weakenContext s D) q'
    rw [contextSubstituteExtendTarget] at result
    exact .allR (by simpa [weakenContext] using result)
  | @allL H W s X t C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red t e) (fun q => .allL (under [instantiate s t X]
        (ih (sigma := sigma)) q))
  | @exR H W s X t e ih =>
    intro sigma D occurrence
    exact .exR (ih (sigma := sigma) occurrence)
  | @exL H W s X C e ih =>
    intro sigma D occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e) (fun {T} q => by
        let sigma' : Substitution S G (s :: H) := extendTargetSubstitution sigma s
        have q' := q.map (weakenFormula s)
        have q'' :
            (X :: weakenContext s W).Perm
              (substituteFormula sigma' A ::
                (X :: weakenContext s T)) := by
          have q0 := (q'.cons (X)).trans
            (.swap _ _ _)
          have eqA : substituteFormula sigma' A = weakenFormula s (substituteFormula sigma A) := by
            rw [show (sigma' : Substitution S G (s :: H)) = (extendTargetSubstitution sigma s : Substitution S G (s :: H)) by rfl, substituteExtendTarget]
          rw [eqA]
          exact q0
        have result := ih (sigma := sigma') q''
        rw [contextSubstituteExtendTarget] at result
        have moveFresh :
            (weakenContext s (substituteContext sigma Gamma) ++
              X :: weakenContext s T).Perm
            (X ::
              weakenContext s (substituteContext sigma Gamma ++ T)) := by
          simp only [weakenContext, List.map_append]
          exact List.perm_middle
        exact .exL (.exchange moveFresh
          (by simpa [weakenContext, List.append_assoc] using result)))
  | cut hcut _ _ ihProducer ihConsumer => cases hcut


/-- Commute left rules through the producer. A right introduction instead
    reduces against the consumer using cuts of strictly smaller formula size. -/
private theorem producer {H : List (Ty S.arity)} {G : Context S propTy H} {X : Formula S propTy H}
    (d : CutFree G X) : CutsBelow (S := S) (p := propTy) (formulaSize X) -> Substitutes G X := by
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
      List.append_assoc, substituteFormula]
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
    have bound : CutsBelow (S := S) (p := propTy) (formulaSize (substituteFormula sigma X) + 1) := by
      rw [substituteFormulaSize, Nat.add_comm]
      exact small
    have h := substituteAll (reusableSubstitute sigma g) (substituteDerivation p sigma) bound e
    change CutFree (_ ++ strip _ (Formula.bang (substituteFormula sigma X) :: D)) C at h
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
    change CutFree (instantiate s (substitute sigma t)
      (substituteFormula (liftSubstitution s sigma) A) :: (substituteContext sigma G ++ D)) C
    change CutFree (substituteFormula sigma (instantiate s t A) ::
      (substituteContext sigma G ++ D)) C at k
    rw [substituteInstantiate] at k
    exact k
  | @exL H G s A X p ih =>
    intro h K sigma D C e
    apply Derives.exL
    have bound : CutsBelow (S := S) (p := propTy) (formulaSize (weakenFormula s X)) := by
      rw [weakenFormula, substituteFormulaSize]
      exact h
    have e' := substituteDerivation e (weakeningSubstitution s)
    have k := ih bound (liftSubstitution s sigma) (D := weakenContext s D)
      (C := weakenFormula s C) (by rw [substituteWeakeningCommutes]; exact e')
    change CutFree (substituteFormula (liftSubstitution s sigma)
      (A) ::
      (substituteContext (liftSubstitution s sigma) (weakenContext s G) ++ weakenContext s D))
      (weakenFormula s C) at k
    rw [substituteWeakeningContext] at k
    change CutFree (substituteFormula (liftSubstitution s sigma) A ::
      weakenContext s (substituteContext sigma G ++ D)) (weakenFormula s C)
    simp only [weakenContext, List.map_append]
    exact k
  | cut eq => cases eq

private theorem cutsBelow (n : Nat) : CutsBelow (S := S) (p := propTy) n := by
  induction n with
  | zero => intro H D B C G lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro H D B C G lt p e
    have bound : CutsBelow (S := S) (p := propTy) (formulaSize B) := by
      intro K V A F W ltA
      exact ih (Nat.lt_of_lt_of_le ltA (Nat.le_of_lt_succ lt))
    have k := producer p bound (identitySubstitution H) (D := D) (C := C)
      (by rw [substituteFormulaIdentity]; exact e)
    have ctx : substituteContext (identitySubstitution H) G = G := by
      unfold substituteContext
      simp only [show substituteFormula (identitySubstitution H) = id from
        funext substituteFormulaIdentity, List.map_id]
    rw [ctx] at k
    exact k

end Lucifer.HigherOrder.Quantified.Reduction

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {propTy : Ty S.arity}

/-- Replace one displayed linear assumption by its cut-free producer. -/
theorem cutAdmissible {H : List (Ty S.arity)} {G D : Context S propTy H} {A C : Formula S propTy H}
    (p : CutFree G A) (e : CutFree (A :: D) C) : CutFree (G ++ D) C :=
  Reduction.cutsBelow (formulaSize A + 1) (Nat.lt_succ_self _) p e

/-- Every derivable higher-order quantified sequent has a cut-free derivation. -/
theorem cutElimination {H : List (Ty S.arity)} {G : Context S propTy H} {C : Formula S propTy H}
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
  | cut _ _ _ ih1 ih2 => exact cutAdmissible ih1 ih2

end Lucifer.HigherOrder.Quantified
