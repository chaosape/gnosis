import Lucifer.HigherOrder.Nominal.Inductive.Mutual.CompletenessBoundary
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Single
import Lucifer.HigherOrder.Nominal.Scoped.BagModel

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual
open Equational
open Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

def token : Formula S N G :=
  .atom { name := 0, arity := 0, domain := Fin.elim0 } (fun i => nomatch i)

theorem consistency (hist : Scoped.History S N G) : Not (Provable (World.base hist) [] .zero) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  exact soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) Lucifer.Nominal.Bag.empty rfl

theorem noDiscard (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] .one) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) (Lucifer.Nominal.Bag.single 0)
  rw [interpContextSingleton (scopedBagModel S N) (token : Formula S N G) env] at valid
  have impossible := congrArg (fun b : Lucifer.Nominal.Bag => b.count 0) (valid rfl)
  contradiction

theorem noDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [token] (.tensor token token)) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) (Lucifer.Nominal.Bag.single 0)
  rw [interpContextSingleton (scopedBagModel S N) (token : Formula S N G) env] at valid
  let .intro x (.intro y (.intro join (.intro hx hy))) := valid rfl
  change x = Lucifer.Nominal.Bag.single 0 at hx
  change y = Lucifer.Nominal.Bag.single 0 at hy
  subst x
  subst y
  have impossible := congrArg (fun b : Lucifer.Nominal.Bag => b.count 0) join
  contradiction

/-- A = seed + B; B = A. These are object definitions, not semantic equations
    or assumptions of the sequent. -/
def seedCycle (a : Formula S N K) : Family S N [K,K] :=
  fun i => match i with
    | .here => .plus (.fixed a) (.recur (.there .here) (identitySubstitution K))
    | .there .here => .recur .here (identitySubstitution K)
    | .there (.there j) => nomatch j

def seedInvariant (a : Formula S N K) : Assignment S N [K,K] :=
  fun i => match i with | .here => a | .there .here => a | .there (.there j) => nomatch j

theorem seedSteps (a : Formula S N K) {J} (i : Slot [K,K] J) :
    CutFree (parameterWorld J) [((seedCycle a) i).fill (seedInvariant a)] (seedInvariant a i) := by
  cases i with
  | here => simpa only [seedCycle, seedInvariant, Body.fill, substituteFormulaIdentity] using
      (Derives.plusL .id .id : CutFree (parameterWorld K) [.plus a a] a)
  | there i => cases i with
    | here => simpa only [seedCycle, seedInvariant, Body.fill, substituteFormulaIdentity] using
        (Derives.id : CutFree (parameterWorld K) [a] a)
    | there j => nomatch j

theorem seedFirst (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a] (.mu (seedCycle a) .here args) := .muR (.plusR1 .id)

theorem seedSecond (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a] (.mu (seedCycle a) (.there .here) args) :=
  .muR (seedFirst a w args)

theorem seedEliminate (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (i : Slot [K,K] K) :
    CutFree w [.mu (seedCycle a) i args] (substituteFormula args a) := by
  have result := induction (seedCycle a) i w args (seedSteps a)
  cases i with
  | here => exact result
  | there i => cases i with
    | here => exact result
    | there j => nomatch j

/-- Cut elimination connects construction through one component to induction
    through that component, with repeated residual resources retained. -/
theorem seedUse (a b : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a, substituteFormula args b, substituteFormula args b]
      (.tensor (substituteFormula args a) (.tensor (substituteFormula args b) (substituteFormula args b))) := by
  apply cutElimination
  apply Derives.cut rfl ((seedSecond a w args).ofCutFree .full)
  exact .tensorR ((seedEliminate a w args (.there .here)).ofCutFree .full) (.tensorR .id .id)

/-- An unseeded mutual cycle has the zero invariant at every coordinate. -/
theorem emptyCycle (w : World S N G) (args : Substitution S K G) (i : Slot [K,K] K) :
    CutFree w [.mu (seedCycle (.zero : Formula S N K)) i args] .zero := seedEliminate .zero w args i

theorem noEmptyCycle (hist : Scoped.History S N G) (args : Substitution S K G) (i : Slot [K,K] K) :
    Not (Provable (World.base hist) [] (.mu (seedCycle (.zero : Formula S N K)) i args)) := by
  intro p
  exact consistency hist (.cut rfl p ((emptyCycle _ args i).ofCutFree .full))

/-- A = one + a ** B; B = a ** A. Unlike the seeded alias cycle, these
    components do not in general have the same resource interpretation. -/
def parity (a : Formula S N K) : Family S N [K,K] :=
  fun i => match i with
    | .here => .plus (.fixed .one) (.tensor (.fixed a) (.recur (.there .here) (identitySubstitution K)))
    | .there .here => .tensor (.fixed a) (.recur .here (identitySubstitution K))
    | .there (.there j) => nomatch j

def pairs (a : Formula S N G) : Nat -> Context S N G
  | 0 => []
  | n + 1 => a :: a :: pairs a n

theorem pairsLength (a : Formula S N G) (n : Nat) : (pairs a n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs, List.length_cons, ih, Nat.mul_succ, Nat.add_assoc]

theorem parityBuild (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (n : Nat) :
    CutFree w (pairs (substituteFormula args a) n) (.mu (parity a) .here args) /\
      CutFree w (substituteFormula args a :: pairs (substituteFormula args a) n) (.mu (parity a) (.there .here) args) := by
  induction n with
  | zero =>
    have even : CutFree w [] (.mu (parity a) .here args) := .muR (.plusR1 .oneR)
    exact .intro even (.muR (.tensorR .id even))
  | succ n ih =>
    have even : CutFree w (pairs (substituteFormula args a) (n+1)) (.mu (parity a) .here args) :=
      .muR (.plusR2 (.tensorR .id ih.right))
    exact .intro even (.muR (.tensorR .id even))

-- Generic elimination keeps the heterogeneous matcher constructive.
private def consFamily {A : Type} {P : List A} {a : A} {X : A -> Type}
    (head : X a) (tail : {b : A} -> Slot P b -> X b) : {b : A} -> Slot (a :: P) b -> X b :=
  fun i => match i with | .here => head | .there j => tail j

def heterogeneous (s : Ty S.arity) (test : Formula S N [s]) : Family S N [[],[s]] :=
  consFamily (.plus (.fixed .one) (.ex s (.recur (.there .here) (identitySubstitution [s]))))
    (consFamily (.tensor (.fixed test) (.recur .here (fun v => nomatch v))) (fun j => nomatch j))

theorem heterogeneousStep (s : Ty S.arity) (test : Formula S N [s]) (w : World S N G) (args : Substitution S [s] G) :
    CutFree w [substituteFormula args test] (.mu (heterogeneous s test) (.there .here) args) :=
  .muR (.tensorR .id (.muR (.plusR1 .oneR)))

/-- Invariants may themselves contain simultaneous definitions. -/
theorem nestedSeed {P K G} (b : Family S N P) (i : Slot P K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [.mu (seedCycle (definition b i)) (.there .here) args] (.mu b i args) :=
  seedEliminate (definition b i) w args (.there .here)

/-- A = B; B = one exposes why induction needs every component's step. -/
def reachUnit : Family S N [K,K] :=
  fun i => match i with
    | .here => .recur (.there .here) (identitySubstitution K)
    | .there .here => .fixed .one
    | .there (.there j) => nomatch j

def zeroInvariant {P : List (List (Ty S.arity))} : Assignment S N P := fun _ => .zero

theorem reachUnitBuild (w : World S N G) (args : Substitution S K G) :
    CutFree w [] (.mu reachUnit .here args) := .muR (.muR .oneR)

theorem reachUnitFirstStep : CutFree (parameterWorld K)
    [((reachUnit : Family S N [K,K]) .here).fill zeroInvariant] .zero := .id

theorem reachUnitMissingStep : Not (forall {J} (i : Slot [K,K] J), CutFree (parameterWorld J)
    [((reachUnit : Family S N [K,K]) i).fill zeroInvariant] (zeroInvariant i)) := by
  intro steps
  have bad : Provable (parameterWorld (S := S) (N := N) K) [.one] .zero := (steps (.there .here)).ofCutFree .full
  exact consistency (parameterHistory K) (.cut rfl .oneR bad)

theorem reachUnitNotZero (hist : Scoped.History S N G) (args : Substitution S K G) :
    Not (Provable (World.base hist) [.mu (reachUnit : Family S N [K,K]) .here args] .zero) := by
  intro bad
  exact consistency hist (.cut rfl ((reachUnitBuild _ args).ofCutFree .full) bad)

/-- Generic recursion uses the shared fresh world and a family-wide invariant. -/
def genericLoop (s : Ty S.arity) (allowed : List.Mem s N) : Family S N [K] :=
  Single.singleFamily (.nabla s allowed (.recur .here (Quantified.weakeningSubstitution s)))

theorem genericLoopEmpty (w : World S N G) (s : Ty S.arity) (allowed : List.Mem s N) (args : Substitution S K G) :
    CutFree w [.mu (genericLoop s allowed) .here args] .zero := by
  apply Derives.muL (I := zeroInvariant) _ (fun _ => .refl _) .id
  intro J i
  cases i with
  | here => exact .nablaL .zeroL
  | there j => nomatch j

/-- Existence does not require an inhabitance axiom for the quantified type. -/
def existentialLoop (s : Ty S.arity) : Family S N [K] :=
  Single.singleFamily (.ex s (.recur .here (Quantified.weakeningSubstitution s)))

theorem existentialLoopEmpty (w : World S N G) (s : Ty S.arity) (args : Substitution S K G) :
    CutFree w [.mu (existentialLoop s) .here args] .zero := by
  apply Derives.muL (I := zeroInvariant) _ (fun _ => .refl _) .id
  intro J i
  cases i with
  | here => exact .exL .zeroL
  | there j => nomatch j

end Lucifer.HigherOrder.Nominal.Inductive.Mutual
