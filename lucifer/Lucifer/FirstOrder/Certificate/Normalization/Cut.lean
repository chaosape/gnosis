import Lucifer.FirstOrder.Certificate.Normalization.Substitution
import Lucifer.FirstOrder.Certificate.Normalization.Occurrence

/-! Context permutation helpers for first-order cut reductions. These operate
    on typed formula contexts without unfolding the formula syntax. -/
namespace Lucifer.FirstOrder.Certificate.Normalization.Reduction

open Lucifer.FirstOrder.Certificate.Normalization.Occurrence

/-- A producer can be cut into any substitution instance of a consumer. -/
def Substitutes {G : List Ty} (Gamma : Context G) (A : Formula G) : Type :=
  forall {H : List Ty} (sigma : Substitution G H) {D : Context H} {C : Formula H},
    Proof .free (substituteFormula sigma A :: D) C ->
    Proof .free (substituteContext sigma Gamma ++ D) C

def identitySubstitutes {G : List Ty} {A : Formula G} : Substitutes [A] A := by
  intro H sigma D C e
  exact e

@[simp] theorem substituteContextAppend {G H : List Ty} (sigma : Substitution G H)
    (Gamma Delta : Context G) :
    substituteContext sigma (Gamma ++ Delta) =
      substituteContext sigma Gamma ++ substituteContext sigma Delta := by
  simp [substituteContext]

def extendTargetSubstitution {G H : List Ty} (sigma : Substitution G H) (s : Ty) :
    Substitution G (s :: H) :=
  composeSubstitution sigma (weakeningSubstitution s)

@[simp] theorem substituteExtendTarget {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (A : Formula G) :
    substituteFormula (extendTargetSubstitution sigma s) A =
      weakenFormula s (substituteFormula sigma A) := by
  unfold extendTargetSubstitution weakenFormula
  exact (substituteFormulaComposition sigma (weakeningSubstitution s) A).symm

@[simp] theorem contextSubstituteExtendTarget {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (Gamma : Context G) :
    substituteContext (extendTargetSubstitution sigma s) Gamma =
      weakenContext s (substituteContext sigma Gamma) := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [substituteContext, List.map_cons]
    rw [substituteExtendTarget]
    exact congrArg (List.cons (weakenFormula s (substituteFormula sigma A))) ih

@[simp] theorem substituteContextComposition {G H K : List Ty}
    (sigma : Substitution G H) (tau : Substitution H K) (Gamma : Context G) :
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

def substitutesWeaken {G : List Ty} {Gamma : Context G} {A : Formula G}
    (substitutes : Substitutes Gamma A) (s : Ty) :
    Substitutes (weakenContext s Gamma) (weakenFormula s A) := by
  intro H tau D C consumer
  have consumer' : Proof .free
      (substituteFormula (composeSubstitution (weakeningSubstitution s) tau) A :: D) C := by
    simpa [weakenFormula, substituteFormulaComposition] using consumer
  have result := substitutes (composeSubstitution (weakeningSubstitution s) tau) consumer'
  rw [show substituteContext tau (weakenContext s Gamma) =
      substituteContext (composeSubstitution (weakeningSubstitution s) tau) Gamma by
        exact substituteContextComposition (weakeningSubstitution s) tau Gamma]
  exact result

def substitutesSubstitute {G H : List Ty} {Gamma : Context G} {A : Formula G}
    (substitutes : Substitutes Gamma A) (sigma : Substitution G H) :
    Substitutes (substituteContext sigma Gamma) (substituteFormula sigma A) := by
  intro K tau D C consumer
  have consumer' : Proof .free
      (substituteFormula (composeSubstitution sigma tau) A :: D) C := by
    simpa [substituteFormulaComposition] using consumer
  have result := substitutes (composeSubstitution sigma tau) consumer'
  have hctx := substituteContextComposition sigma tau Gamma
  rw [hctx.symm] at result
  exact result

private def PrincipalAt {G : List Ty} (Gamma : Context G) : Formula G -> Type
  | .atom _ _ | .top => Unit
  | .one => forall {D : Context G} {C : Formula G},
      Free D C -> Free (Gamma ++ D) C
  | .tensor A B => forall {D : Context G} {C : Formula G},
      Free (A :: B :: D) C -> Free (Gamma ++ D) C
  | .lolli A B => forall {V D : Context G} {C : Formula G},
      Free V A -> Free (B :: D) C -> Free (Gamma ++ (V ++ D)) C
  | .conj A B =>
      Prod (forall {D : Context G} {C : Formula G},
        Free (A :: D) C -> Free (Gamma ++ D) C)
      (forall {D : Context G} {C : Formula G},
        Free (B :: D) C -> Free (Gamma ++ D) C)
  | .plus A B => forall {D : Context G} {C : Formula G},
      Free (A :: D) C -> Free (B :: D) C -> Free (Gamma ++ D) C
  | .zero => forall {D : Context G} {C : Formula G}, Free (Gamma ++ D) C
  | .bang _ => Empty
  | .all s A => forall {D : Context G} {C : Formula G} (term : Term G s),
      Free (instantiate s term A :: D) C -> Free (Gamma ++ D) C
  | .ex s A => forall {D : Context G} {C : Formula G},
      Free (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s D)
        (weakenFormula s C) -> Free (Gamma ++ D) C

private def Principal {G : List Ty} (Gamma : Context G) (A : Formula G) : Type :=
  forall {H : List Ty} (sigma : Substitution G H),
    PrincipalAt (substituteContext sigma Gamma) (substituteFormula sigma A)

private def atomPrincipal {G : List Ty} {Gamma : Context G}
    {p : PredicateSymbol} {args : (i : Fin p.arity) -> Term G (p.domain i)} :
    Principal Gamma (.atom p args) := by
  intro H sigma
  exact ()

private def topPrincipal {G : List Ty} (Gamma : Context G) :
    Principal Gamma (Formula.top : Formula G) := by
  intro H sigma
  exact ()

private def oneRightPrincipal {G : List Ty} :
    Principal ([] : Context G) (Formula.one : Formula G) := by
  intro H sigma
  intro D C e
  exact e

private def zeroLeftPrincipal {G : List Ty} (Gamma : Context G) :
    Principal (Formula.zero :: Gamma) (Formula.zero : Formula G) := by
  intro H sigma
  intro D C
  exact .zeroL

private def cutsBelowSubstitution {G H : List Ty} (sigma : Substitution G H)
    {A : Formula G} (smaller : CutsBelow (formulaSize A)) :
    CutsBelow (formulaSize (substituteFormula sigma A)) := by
  intro K D B C Gamma hsize producer consumer
  have hsize' : formulaSize B < formulaSize A := by
    simpa only [substituteFormulaSize] using hsize
  exact smaller hsize' producer consumer

private def allProducerPrincipal {G : List Ty} {Gamma : Context G} {s : Ty}
    {A : Formula (s :: G)}
    (producer : Free (weakenContext s Gamma) A)
    (smaller : CutsBelow (formulaSize (Formula.all s A))) :
    Principal Gamma (Formula.all s A) := by
  intro H sigma
  have bodyProducer := substituteDerivation producer (liftSubstitution s sigma)
  rw [substituteWeakeningContext] at bodyProducer
  have smaller' : CutsBelow
      (formulaSize (substituteFormula sigma (Formula.all s A))) :=
    @cutsBelowSubstitution G H sigma (Formula.all s A) smaller
  intro D C term consumer
  exact Lucifer.FirstOrder.Certificate.Normalization.allPrincipalReduction term bodyProducer consumer smaller'

private def exProducerPrincipal {G : List Ty} {Gamma : Context G} {s : Ty}
    {A : Formula (s :: G)} (term : Term G s)
    (producer : Free Gamma (instantiate s term A))
    (smaller : CutsBelow (formulaSize (Formula.ex s A))) :
    Principal Gamma (Formula.ex s A) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow
      (formulaSize (substituteFormula sigma (Formula.ex s A))) :=
    @cutsBelowSubstitution G H sigma (Formula.ex s A) smaller
  intro D C consumer
  have producer'' : Free (substituteContext sigma Gamma)
      (instantiate s (substitute sigma term) (substituteFormula (liftSubstitution s sigma) A) ) := by
    simpa only [substituteInstantiate] using producer'
  exact Lucifer.FirstOrder.Certificate.Normalization.exPrincipalReduction (substitute sigma term) producer'' consumer smaller'

private def tensorPrincipal {G : List Ty} {Gamma Delta : Context G}
    {A B : Formula G} (left : Free Gamma A) (right : Free Delta B)
    (smaller : CutsBelow (formulaSize (Formula.tensor A B))) :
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
  have smaller' : CutsBelow
      (formulaSize (Formula.tensor (substituteFormula sigma A) (substituteFormula sigma B))) := by
    rw [parentSize]
    exact smaller
  have afterRight := smaller' smallerRight right'
    (.exchange (.swap _ _ _) consumer)
  have afterLeft := smaller' smallerLeft left' (.exchange List.perm_middle afterRight)
  simpa only [substituteContextAppend, List.append_assoc] using afterLeft


private def withPrincipal {G : List Ty} {Gamma : Context G} {A B : Formula G}
    (left : Free Gamma A) (right : Free Gamma B)
    (smaller : CutsBelow (formulaSize (Formula.conj A B))) :
    Principal Gamma (Formula.conj A B) := by
  intro H sigma
  have left' := substituteDerivation left sigma
  have right' := substituteDerivation right sigma
  have smaller' : CutsBelow
      (formulaSize (substituteFormula sigma (Formula.conj A B))) :=
    @cutsBelowSubstitution G H sigma (Formula.conj A B) smaller
  constructor
  . intro D C consumer
    exact smaller' (conjLeftSmaller (substituteFormula sigma A) (substituteFormula sigma B))
      left' consumer
  . intro D C consumer
    exact smaller' (conjRightSmaller (substituteFormula sigma A) (substituteFormula sigma B))
      right' consumer

private def plusLeftPrincipal {G : List Ty} {Gamma : Context G} {A B : Formula G}
    (producer : Free Gamma A)
    (smaller : CutsBelow (formulaSize (Formula.plus A B))) :
    Principal Gamma (Formula.plus A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow
      (formulaSize (substituteFormula sigma (Formula.plus A B))) :=
    @cutsBelowSubstitution G H sigma (Formula.plus A B) smaller
  intro D C left right
  exact smaller' (plusLeftSmaller (substituteFormula sigma A) (substituteFormula sigma B))
    producer' left

private def plusRightPrincipal {G : List Ty} {Gamma : Context G} {A B : Formula G}
    (producer : Free Gamma B)
    (smaller : CutsBelow (formulaSize (Formula.plus A B))) :
    Principal Gamma (Formula.plus A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow
      (formulaSize (substituteFormula sigma (Formula.plus A B))) :=
    @cutsBelowSubstitution G H sigma (Formula.plus A B) smaller
  intro D C left right
  exact smaller' (plusRightSmaller (substituteFormula sigma A) (substituteFormula sigma B))
    producer' right

private def lolliPrincipal {G : List Ty} {Gamma V D : Context G}
    {A B C : Formula G} (producer : Free (A :: Gamma) B)
    (argument : Free V A) (consumer : Free (B :: D) C)
    (smaller : CutsBelow (formulaSize (Formula.lolli A B))) :
    Free (Gamma ++ (V ++ D)) C := by
  have afterA := smaller (lolliLeftSmaller A B) argument producer
  have afterB := smaller (lolliRightSmaller A B) afterA consumer
  apply Proof.exchange (List.perm_append_comm_assoc V Gamma D)
  rw [<- List.append_assoc]
  exact afterB

private def onLeft {H : List Ty} {G W D : Context H} {A X C : Formula H}
    (p : (X :: W).Perm (A :: D))
    (red : PrincipalAt G A)
    (main : PrincipalAt G X -> Proof .free (G ++ W) C)
    (commute : forall {T : Context H}, W.Perm (A :: T) ->
      Proof .free (X :: (G ++ T)) C) :
    Proof .free (G ++ D) C := by
  rcases Lucifer.FirstOrder.Certificate.Normalization.Occurrence.cons p with head | tail
  . let .intro eq q := head.down
    subst A
    exact .exchange (q.append_left G) (main red)
  . let .mk T (.intro q r) := tail
    exact .exchange (List.perm_middle.symm.trans (r.append_left G)) (commute q)

private def under {H : List Ty} {G W D : Context H} {A C : Formula H}
    (L : Context H)
    (ih : forall {T : Context H}, (L ++ W).Perm (A :: T) ->
      Proof .free (G ++ T) C)
    (p : W.Perm (A :: D)) :
    Proof .free (L ++ (G ++ D)) C :=
  .exchange (List.perm_append_comm_assoc G L D)
    (ih ((p.append_left L).trans List.perm_middle))

/-- Weakening by the assumptions in a reusable context. -/
private def weakenReusable {H : List Ty} {G D : Context H} {C : Formula H}
    (g : Reusable G) (d : Free D C) : Free (G ++ D) C := by
  cases G with
  | nil => exact d
  | cons B G =>
    cases B <;> try (solve | exfalso; let .intro A eq := g _ (.head _); cases eq)
    exact .weaken (weakenReusable (fun A h => g A (.tail _ h)) d)
termination_by structural G

private def contractReusable {H : List Ty} {G D : Context H} {C : Formula H}
    (g : Reusable G) (d : Free (G ++ (G ++ D)) C) : Free (G ++ D) C := by
  cases G with
  | nil => exact d
  | cons B G =>
    cases B <;> try (solve | exfalso; let .intro A eq := g _ (.head _); cases eq)
    rename_i A
    have e : Free (Formula.bang A :: (G ++ (G ++ D))) C :=
      .contract (.exchange (List.perm_middle.cons (Formula.bang A)) d)
    apply Proof.exchange List.perm_middle
    apply contractReusable (fun A h => g A (.tail _ h))
    rw [<- List.append_assoc]
    apply Proof.exchange List.perm_middle.symm
    rw [List.append_assoc]
    exact e
termination_by structural G

/-- Remove every occurrence of one promoted body from a context. -/
private def strip {H : List Ty} (X : Formula H) (W : Context H) : Context H := by
  exact W.filter (fun B => decide (Not (B = Formula.bang X)))

private theorem stripPerm {H : List Ty} (X : Formula H) {W V : Context H}
    (p : W.Perm V) : (strip X W).Perm (strip X V) := by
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

private theorem dropBang {H : List Ty} (X : Formula H) (W : Context H) :
    strip X (Formula.bang X :: W) = strip X W := by
  unfold strip
  exact List.filter_cons_of_neg (fun h => of_decide_eq_true h rfl)

private theorem keepHead {H : List Ty} {X B : Formula H}
    (ne : Not (B = Formula.bang X)) (W : Context H) :
    strip X (B :: W) = B :: strip X W := by
  unfold strip
  exact List.filter_cons_of_pos (decide_eq_true ne)

/-- Restore an assumption omitted by strip; an omitted bang can be recreated by weakening. -/
private def restoreHead {H : List Ty} {G W : Context H} {X B C : Formula H}
    (derivation : Free (G ++ strip X (B :: W)) C) :
    Free (B :: (G ++ strip X W)) C := by
  cases decEq B (Formula.bang X) with
  | isTrue eq =>
    subst B
    rw [dropBang] at derivation
    exact .weaken derivation
  | isFalse ne =>
    rw [keepHead ne] at derivation
    exact .exchange List.perm_middle derivation

private def restore {H : List Ty} {G W : Context H} {X C : Formula H}
    (derivation : Free (G ++ strip X W) C) : Free (G ++ W) C := by
  cases W with
  | nil => exact derivation
  | cons B W =>
    exact .exchange List.perm_middle.symm (restore (G := B :: G) (restoreHead derivation))
termination_by structural W



-- The current signature admits a nullary function symbol of every sort.
-- Instantiating the new variable with it gives a left inverse on old formulas.
private theorem weakenInj {H : List Ty} (s : Ty) {A B : Formula H}
    (eq : weakenFormula s A = weakenFormula s B) : A = B := by
  let symbol : FunctionSymbol := { arity := 0, domain := Fin.elim0, result := s }
  let t : Term H s := .apply symbol (fun i => nomatch i)
  have h := congrArg (substituteFormula (instantiateSubstitution s t)) eq
  simpa only [instantiateWeakenFormula] using h

private theorem stripWeaken {H : List Ty} (s : Ty) (X : Formula H) (W : Context H) :
    strip (weakenFormula s X) (weakenContext s W) = weakenContext s (strip X W) := by
  induction W with
  | nil => rfl
  | cons B W ih =>
    change strip _ (weakenFormula s B :: weakenContext s W) = _
    by_cases eq : B = Formula.bang X
    . subst B
      change strip _ (Formula.bang (weakenFormula s X) :: _) = _
      rw [dropBang, dropBang, ih]
    . have ne : Not (weakenFormula s B = Formula.bang (weakenFormula s X)) :=
        fun h => eq (weakenInj s (B := Formula.bang X) h)
      rw [keepHead ne, keepHead eq, ih]
      rfl

/-- Multiplicative rules receive one producer context per premise. -/
private def mergeBranches {H : List Ty} {G W V : Context H} {C : Formula H} (L : Context H) (g : Reusable G)
    (d : Free (L ++ ((G ++ W) ++ (G ++ V))) C) :
    Free (G ++ (L ++ (W ++ V))) C := by
  rw [List.append_assoc G W] at d
  apply contractReusable g
  apply Proof.exchange ((List.perm_append_comm_assoc L G _).append_left G)
  apply Proof.exchange (List.perm_append_comm_assoc L G _)
  exact .exchange (((List.perm_append_comm_assoc W G V).append_left G).append_left L) d

private def substituteAll {H : List Ty} {W : Context H} {C : Formula H}
    (e : Free W C) : forall (G : Context H) (X : Formula H),
    Reusable G -> Free G X -> CutsBelow (formulaSize X + 1) -> Free (G ++ strip X W) C :=
  match e with
  | @Proof.id _ H B => by
    intro G X g d smaller
    cases decEq B (Formula.bang X) with
    | isTrue eq =>
      subst B
      rw [dropBang, show strip X [] = [] from rfl, List.append_nil]
      exact .promote g d
    | isFalse ne =>
      rw [keepHead ne]
      exact weakenReusable g .id
  | .exchange perm p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    exact .exchange ((stripPerm X perm).append_left G) ih
  | .oneR => by
    intro G X g d smaller
    exact weakenReusable g .oneR
  | .oneL p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.oneL ih)
  | @Proof.tensorR _ H V W A B p q => by
    intro G X g d smaller
    let ih1 := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    let ih2 := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll q G X g d small
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [] g (.tensorR (Gamma := G ++ strip X V) (Delta := G ++ strip X W) ih1 ih2)
  | @Proof.tensorL _ H W A B C p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    have h := restoreHead ih
    have k := restoreHead (G := A :: G) (W := W) (X := X) (B := B) h
    exact .exchange List.perm_middle.symm (.tensorL (.exchange (.swap _ _ _) k))
  | .lolliR p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    exact .lolliR (restoreHead ih)
  | @Proof.lolliL _ H V W A B C p q => by
    intro G X g d smaller
    let ih1 := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    let ih2 := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll q G X g d small
    change Free (G ++ strip X (Formula.lolli A B :: (V ++ W))) C
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    rw [keepHead (B := Formula.lolli A B) (by intro eq; cases eq)]
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [Formula.lolli A B] g
      (.lolliL (Gamma := G ++ strip X V) (Delta := G ++ strip X W) ih1 (restoreHead ih2))
  | .withR p q => by
    intro G X g d smaller
    let ih1 := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    let ih2 := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll q G X g d small
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    exact .withR ih1 ih2
  | .withL1 p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.withL1 (restoreHead ih))
  | .withL2 p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.withL2 (restoreHead ih))
  | .plusR1 p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    exact .plusR1 ih
  | .plusR2 p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    exact .plusR2 ih
  | .plusL p q => by
    intro G X g d smaller
    let ih1 := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    let ih2 := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll q G X g d small
    specialize ih1 g d smaller
    specialize ih2 g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.plusL (restoreHead ih1) (restoreHead ih2))
  | .topR => by
    intro G X g d smaller
    exact .topR
  | .zeroL => by
    intro G X g d smaller
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm .zeroL
  | .promote w p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    apply Proof.promote _ ih
    intro F mem
    rcases List.mem_append.mp mem with l | r
    . exact g F l
    . exact w F (List.mem_filter.mp r).1
  | @Proof.derelict _ H W A C p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    clear p
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact contractReusable g (smaller (Nat.lt_succ_self _) d (restoreHead ih))
    | isFalse ne =>
      rw [keepHead (fun eq => ne (Formula.bang.inj eq))]
      exact .exchange List.perm_middle.symm (.derelict (restoreHead ih))
  | @Proof.weaken _ H W A C p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    clear p
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact ih
    | isFalse ne =>
      rw [keepHead (fun eq => ne (Formula.bang.inj eq))]
      exact .exchange List.perm_middle.symm (.weaken ih)
  | @Proof.contract _ H W A C p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    specialize ih g d smaller
    clear p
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
      apply Proof.exchange List.perm_middle.symm
      apply Proof.contract
      exact .exchange (List.perm_middle.trans (List.perm_middle.cons _)) ih
  | @Proof.allL _ H W s F t C p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    rw [keepHead (B := Formula.all s F) (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.allL (restoreHead (ih g d smaller)))
  | .exR p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    exact .exR (ih g d smaller)
  | @Proof.allR _ H W s F p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    have h := ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := weakenFormula s X) (by rw [weakenFormula, substituteFormulaSize]; exact smaller)
    rw [stripWeaken] at h
    apply Proof.allR
    simp only [weakenContext, List.map_append]; exact h
  | @Proof.exL _ H W s F C p => by
    intro G X g d smaller
    let ih := fun {G X} (g : Reusable G) (d : Free G X) (small : CutsBelow (formulaSize X + 1)) => substituteAll p G X g d small
    rw [keepHead (B := Formula.ex s F) (by intro eq; cases eq)]
    apply Proof.exchange List.perm_middle.symm
    apply Proof.exL
    have h := restoreHead (ih (reusableSubstitute (weakeningSubstitution s) g)
      (substituteDerivation d (weakeningSubstitution s))
      (X := weakenFormula s X) (by rw [weakenFormula, substituteFormulaSize]; exact smaller))
    rw [stripWeaken] at h
    simp only [weakenContext, List.map_append]; exact h
  | .cut h _ _ => by
    intro G X g d smaller
    cases h

termination_by structural e

end Lucifer.FirstOrder.Certificate.Normalization.Reduction

namespace Lucifer.FirstOrder.Certificate.Normalization.Reduction

private def lolliProducerPrincipal {G : List Ty} {Gamma : Context G}
    {A B : Formula G} (producer : Free (A :: Gamma) B)
    (smaller : CutsBelow (formulaSize (Formula.lolli A B))) :
    Principal Gamma (Formula.lolli A B) := by
  intro H sigma
  have producer' := substituteDerivation producer sigma
  have smaller' : CutsBelow
      (formulaSize (substituteFormula sigma (Formula.lolli A B))) :=
    @cutsBelowSubstitution G H sigma (Formula.lolli A B) smaller
  intro V D C argument consumer
  have producer'' : Free
      (substituteFormula sigma A :: substituteContext sigma Gamma)
      (substituteFormula sigma B) := by
    simpa [substituteContext] using producer'
  exact lolliPrincipal producer'' argument consumer smaller'

private def consumerAt {G : List Ty} {Gamma : Context G} {A : Formula G}
    (producer : Free Gamma A) (principal : Principal Gamma A)
    {H : List Ty} {W : Context H} {C : Formula H} (e : Free W C)
    : forall (sigma : Substitution G H) (D : Context H),
    W.Perm (substituteFormula sigma A :: D) -> Free (substituteContext sigma Gamma ++ D) C :=
  match e with
  | .id => by
    intro sigma D
    intro p
    cases p.singleton_eq
    simpa using substituteDerivation producer sigma
  | .exchange p e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact ih (p.trans occurrence)
  | .oneR => by
    intro sigma D
    intro occurrence
    cases occurrence.nil_eq
  | .oneL e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e) (fun q => .oneL (ih (sigma := sigma) q))
  | .tensorR e f => by
    intro sigma D
    let ihE := fun {sigma D} => consumerAt producer principal e sigma D
    let ihF := fun {sigma D} => consumerAt producer principal f sigma D
    intro occurrence
    rcases Lucifer.FirstOrder.Certificate.Normalization.Occurrence.append occurrence with left | right
    . let .mk T (.intro q r) := left
      apply Proof.exchange (r.append_left (substituteContext sigma Gamma))
      rw [<- List.append_assoc]
      exact .tensorR (ihE (sigma := sigma) q) f
    . let .mk T (.intro q r) := right
      exact .exchange ((List.perm_append_comm_assoc _ _ _).trans
        (r.append_left (substituteContext sigma Gamma)))
        (.tensorR e (ihF (sigma := sigma) q))
  | @Proof.tensorL _ H W X Y C e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e)
      (fun q => .tensorL (under [X, Y] (ih (sigma := sigma)) q))
  | @Proof.lolliR _ H W X Y e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact .lolliR (under [X] (ih (sigma := sigma)) occurrence)
  | @Proof.lolliL _ H V W X Y C e f => by
    intro sigma D
    let ihE := fun {sigma D} => consumerAt producer principal e sigma D
    let ihF := fun {sigma D} => consumerAt producer principal f sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e f)
      (fun q => by
        rcases Lucifer.FirstOrder.Certificate.Normalization.Occurrence.append q with left | right
        . let .mk U (.intro t r) := left
          apply Proof.exchange ((r.append_left (substituteContext sigma Gamma)).cons
            (Formula.lolli X Y))
          rw [<- List.append_assoc]
          exact .lolliL (ihE (sigma := sigma) t) f
        . let .mk U (.intro t r) := right
          apply Proof.exchange (((List.perm_append_comm_assoc _ _ _).trans
            (r.append_left (substituteContext sigma Gamma))).cons (Formula.lolli X Y))
          exact .lolliL e (under [Y] (ihF (sigma := sigma)) t))
  | .withR e f => by
    intro sigma D
    let ihE := fun {sigma D} => consumerAt producer principal e sigma D
    let ihF := fun {sigma D} => consumerAt producer principal f sigma D
    intro occurrence
    exact .withR (ihE (sigma := sigma) occurrence) (ihF (sigma := sigma) occurrence)
  | @Proof.withL1 _ H W X Y C e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.1 e)
      (fun q => .withL1 (under [X] (ih (sigma := sigma)) q))
  | @Proof.withL2 _ H W X Y C e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.2 e)
      (fun q => .withL2 (under [Y] (ih (sigma := sigma)) q))
  | .plusR1 e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact .plusR1 (ih (sigma := sigma) occurrence)
  | .plusR2 e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact .plusR2 (ih (sigma := sigma) occurrence)
  | @Proof.plusL _ H W X Y C e f => by
    intro sigma D
    let ihE := fun {sigma D} => consumerAt producer principal e sigma D
    let ihF := fun {sigma D} => consumerAt producer principal f sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e f)
      (fun q => .plusL (under [X] (ihE (sigma := sigma)) q)
        (under [Y] (ihF (sigma := sigma)) q))
  | .topR => by
    intro sigma D
    intro occurrence
    exact .topR
  | .zeroL => by
    intro sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red) (fun _ => .zeroL)
  | @Proof.promote _ H W X reusable e => by
    intro sigma D
    intro occurrence
    have memD : List.Mem (substituteFormula sigma A)
        (substituteFormula sigma A :: D) := List.mem_cons_self ..
    have mem : List.Mem (substituteFormula sigma A) W :=
      occurrence.symm.mem_iff.mp memD
    exfalso
    have hbang := reusable _ mem
    cases hbang with
    | intro B eq =>
      have red := principal sigma
      rw [eq] at red
      change Empty at red
      exact Empty.elim red
  | @Proof.derelict _ H W X C e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.elim)
      (fun q => .derelict (under [X] (ih (sigma := sigma)) q))
  | @Proof.weaken _ H W X C e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.elim) (fun q => .weaken (ih (sigma := sigma) q))
  | @Proof.contract _ H W X C e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red.elim)
      (fun q => .contract (under [Formula.bang X, Formula.bang X]
        (ih (sigma := sigma)) q))
  | @Proof.allR _ H W s X e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    let sigma' := extendTargetSubstitution sigma s
    have q := occurrence.map (weakenFormula s)
    have q' : (W.map (weakenFormula s)).Perm
        (substituteFormula sigma' A :: weakenContext s D) := by
      have q0 : (W.map (weakenFormula s)).Perm
          (weakenFormula s (substituteFormula sigma A) :: weakenContext s D) := by
        simpa [weakenContext] using q
      have eqA : substituteFormula sigma' A = weakenFormula s (substituteFormula sigma A) := by
        rw [show sigma' = extendTargetSubstitution sigma s by rfl, substituteExtendTarget]
      rw [eqA]
      exact q0
    have result := ih (sigma := sigma') (D := weakenContext s D) q'
    rw [contextSubstituteExtendTarget] at result
    exact .allR (by simpa [weakenContext] using result)
  | @Proof.allL _ H W s X t C e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red t e) (fun q => .allL (under [instantiate s t X]
        (ih (sigma := sigma)) q))
  | @Proof.exR _ H W s X t e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact .exR (ih (sigma := sigma) occurrence)
  | @Proof.exL _ H W s X C e => by
    intro sigma D
    let ih := fun {sigma D} => consumerAt producer principal e sigma D
    intro occurrence
    exact onLeft occurrence (principal sigma)
      (fun red => red e) (fun {T} q => by
        let sigma' := extendTargetSubstitution sigma s
        have q' := q.map (weakenFormula s)
        have q'' :
            (instantiate s (freshTerm s) (weakenFormula s X) :: weakenContext s W).Perm
              (substituteFormula sigma' A ::
                (instantiate s (freshTerm s) (weakenFormula s X) :: weakenContext s T)) := by
          have q0 := (q'.cons (instantiate s (freshTerm s) (weakenFormula s X))).trans
            (.swap _ _ _)
          have eqA : substituteFormula sigma' A = weakenFormula s (substituteFormula sigma A) := by
            rw [show sigma' = extendTargetSubstitution sigma s by rfl, substituteExtendTarget]
          rw [eqA]
          exact q0
        have result := ih (sigma := sigma') q''
        rw [contextSubstituteExtendTarget] at result
        have moveFresh :
            (weakenContext s (substituteContext sigma Gamma) ++
              instantiate s (freshTerm s) (weakenFormula s X) :: weakenContext s T).Perm
            (instantiate s (freshTerm s) (weakenFormula s X) ::
              weakenContext s (substituteContext sigma Gamma ++ T)) := by
          simp only [weakenContext, List.map_append]
          exact List.perm_middle
        exact .exL (.exchange moveFresh
          (by simpa [weakenContext, List.append_assoc] using result)))
  | .cut hcut _ _ => by
    intro sigma D
    cases hcut

termination_by structural e

private def consumer {G : List Ty} {Gamma : Context G} {A : Formula G}
    (producer : Free Gamma A) (principal : Principal Gamma A) : Substitutes Gamma A :=
  fun {_} sigma {_ _} e => consumerAt producer principal e sigma _ .rfl

end Lucifer.FirstOrder.Certificate.Normalization.Reduction


namespace Lucifer.FirstOrder.Certificate.Normalization.Reduction

/-- Commute left rules through the producer. A right introduction instead
    reduces against the consumer using cuts of strictly smaller formula size. -/
private def producer {H : List Ty} {G : Context H} {X : Formula H}
    (d : Free G X) : CutsBelow (formulaSize X) -> Substitutes G X :=
  match d with
  | .id => by
    exact fun _ => identitySubstitutes
  | .exchange perm p => by
    let ih := producer p
    intro small K sigma D C e
    exact .exchange ((perm.map _).append_right D) (ih small sigma e)
  | .oneR => by
    exact fun _ => consumer .oneR oneRightPrincipal
  | .oneL p => by
    let ih := producer p
    intro h K sigma D C e; exact .oneL (ih h sigma e)
  | .tensorR p q => by
    exact fun h => consumer (.tensorR p q) (tensorPrincipal p q h)
  | .tensorL p => by
    let ih := producer p
    intro h K sigma D C e; exact .tensorL (ih h sigma e)
  | .lolliR p => by
    exact fun h => consumer (.lolliR p) (lolliProducerPrincipal p h)
  | .lolliL p q => by
    let ih := producer q
    intro h K sigma D C e
    simp only [substituteContext, List.map_cons, List.map_append, List.cons_append,
      List.append_assoc, substituteFormula]
    exact .lolliL (substituteDerivation p sigma) (ih h sigma e)
  | .withR p q => by
    exact fun h => consumer (.withR p q) (withPrincipal p q h)
  | .withL1 p => by
    let ih := producer p
    intro h K sigma D C e; exact .withL1 (ih h sigma e)
  | .withL2 p => by
    let ih := producer p
    intro h K sigma D C e; exact .withL2 (ih h sigma e)
  | .plusR1 p => by
    exact fun h => consumer (.plusR1 p) (plusLeftPrincipal p h)
  | .plusR2 p => by
    exact fun h => consumer (.plusR2 p) (plusRightPrincipal p h)
  | .plusL p q => by
    let ih := producer p
    let jh := producer q
    intro h K sigma D C e; exact .plusL (ih h sigma e) (jh h sigma e)
  | .topR => by
    exact fun _ => consumer .topR (topPrincipal _)
  | .zeroL => by
    intro h K sigma D C e; exact .zeroL
  | @Proof.promote _ H G X g p => by
    intro small K sigma D C e
    have bound : CutsBelow (formulaSize (substituteFormula sigma X) + 1) := by
      rw [substituteFormulaSize, Nat.add_comm]
      exact small
    have h := substituteAll e _ _ (reusableSubstitute sigma g) (substituteDerivation p sigma) bound
    change Free (_ ++ strip _ (Formula.bang (substituteFormula sigma X) :: D)) C at h
    rw [dropBang] at h
    exact restore h
  | .derelict p => by
    let ih := producer p
    intro h K sigma D C e; exact .derelict (ih h sigma e)
  | .weaken p => by
    let ih := producer p
    intro h K sigma D C e; exact .weaken (ih h sigma e)
  | .contract p => by
    let ih := producer p
    intro h K sigma D C e; exact .contract (ih h sigma e)
  | .allR p => by
    exact fun h => consumer (.allR p) (allProducerPrincipal p h)
  | .exR p => by
    exact fun h => consumer (.exR p) (exProducerPrincipal _ p h)
  | @Proof.allL _ H G s A t X p => by
    let ih := producer p
    intro h K sigma D C e
    apply Proof.allL (t := substitute sigma t)
    have k := ih h sigma e
    change Free (instantiate s (substitute sigma t)
      (substituteFormula (liftSubstitution s sigma) A) :: (substituteContext sigma G ++ D)) C
    change Free (substituteFormula sigma (instantiate s t A) ::
      (substituteContext sigma G ++ D)) C at k
    rw [substituteInstantiate] at k
    exact k
  | @Proof.exL _ H G s A X p => by
    let ih := producer p
    intro h K sigma D C e
    apply Proof.exL
    have bound : CutsBelow (formulaSize (weakenFormula s X)) := by
      rw [weakenFormula, substituteFormulaSize]
      exact h
    have e' := substituteDerivation e (weakeningSubstitution s)
    have k := ih bound (liftSubstitution s sigma) (D := weakenContext s D)
      (C := weakenFormula s C) (by rw [substituteWeakeningCommutes]; exact e')
    change Free (substituteFormula (liftSubstitution s sigma)
      (instantiate s (freshTerm s) (weakenFormula s A)) ::
      (substituteContext (liftSubstitution s sigma) (weakenContext s G) ++ weakenContext s D))
      (weakenFormula s C) at k
    rw [substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext] at k
    change Free (instantiate s (freshTerm s)
      (weakenFormula s (substituteFormula (liftSubstitution s sigma) A)) ::
      weakenContext s (substituteContext sigma G ++ D)) (weakenFormula s C)
    simp only [weakenContext, List.map_append]
    exact k
  | .cut eq _ _ => by
    cases eq

termination_by structural d

private def cutsBelow (n : Nat) : CutsBelow n := by
  cases n with
  | zero => intro H D B C G lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n =>
    let ih : CutsBelow n := @cutsBelow n
    intro H D B C G lt p e
    have bound : CutsBelow (formulaSize B) := by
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

termination_by n
decreasing_by omega

end Lucifer.FirstOrder.Certificate.Normalization.Reduction

namespace Lucifer.FirstOrder.Certificate.Normalization

/-- Replace one displayed linear assumption by its cut-free producer. -/
def cutAdmissible {H : List Ty} {G D : Context H} {A C : Formula H}
    (p : Free G A) (e : Free (A :: D) C) : Free (G ++ D) C :=
  Reduction.cutsBelow (formulaSize A + 1) (Nat.lt_succ_self _) p e

/-- Every derivable first-order sequent has a cut-free derivation. -/
def cutElimination {H : List Ty} {G : Context H} {C : Formula H}
    (d : Full G C) : Free G C :=
  match d with
  | .id => .id
  | .exchange p q => .exchange p (cutElimination q)
  | .oneR => .oneR
  | .oneL q => .oneL (cutElimination q)
  | .tensorR p q => .tensorR (cutElimination p) (cutElimination q)
  | .tensorL q => .tensorL (cutElimination q)
  | .lolliR q => .lolliR (cutElimination q)
  | .lolliL p q => .lolliL (cutElimination p) (cutElimination q)
  | .withR p q => .withR (cutElimination p) (cutElimination q)
  | .withL1 q => .withL1 (cutElimination q)
  | .withL2 q => .withL2 (cutElimination q)
  | .plusR1 q => .plusR1 (cutElimination q)
  | .plusR2 q => .plusR2 (cutElimination q)
  | .plusL p q => .plusL (cutElimination p) (cutElimination q)
  | .topR => .topR
  | .zeroL => .zeroL
  | .promote g q => .promote g (cutElimination q)
  | .derelict q => .derelict (cutElimination q)
  | .weaken q => .weaken (cutElimination q)
  | .contract q => .contract (cutElimination q)
  | .allR q => .allR (cutElimination q)
  | .allL q => .allL (cutElimination q)
  | .exR q => .exR (cutElimination q)
  | .exL q => .exL (cutElimination q)
  | .cut _ p q => cutAdmissible (cutElimination p) (cutElimination q)

termination_by structural d

end Lucifer.FirstOrder.Certificate.Normalization
