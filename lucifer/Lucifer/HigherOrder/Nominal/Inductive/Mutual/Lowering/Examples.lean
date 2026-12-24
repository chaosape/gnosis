import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Substitution
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Boundary
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Rules
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.ParameterizedRules
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.ParameterizedSemantics
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Examples
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Examples

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
open Kernel.Predicate (Slot)
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

theorem seedAccepted (a : Kernel.Formula S N K) : checkFamily (Kernel.Predicate.Family.seedCycle a) = true := rfl

theorem seedLowered (a : Kernel.Formula S N K) :
    @Eq (Family S N [K,K]) (lowerFamily (Kernel.Predicate.Family.seedCycle a) (seedAccepted a)) (seedCycle (Single.embed a)) := by
  funext J i
  cases i with
  | here => rfl
  | there i => cases i with
    | here => rfl
    | there j => nomatch j

theorem seedCompiled (a : Kernel.Formula S N K) :
    compileFamily (Kernel.Predicate.Family.seedCycle a) = some (@seedCycle S N K (Single.embed a)) :=
  (compileFamilySome _ _).mpr (.intro (seedAccepted a) (seedLowered a))

theorem seedConstruct (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)]
      (.mu (lowerFamily (Kernel.Predicate.Family.seedCycle a) (seedAccepted a)) (.there .here) args) := by
  rw [seedLowered]
  exact seedSecond (Single.embed a) w args

theorem capturedLocalRejected : compileFamily (Kernel.Predicate.Family.nested : Kernel.Predicate.Family.System S N [K]) = none := rfl

/-- The selected component is supported, but the other component is not. -/
def unsupportedTail : Kernel.Predicate.Family.System S N [K,K] where
  body := fun i => match i with
    | .here => .hole (.there .here) (identitySubstitution K)
    | .there .here => .lolli (.lolli (.hole .here (identitySubstitution K)) (.fixed .zero)) (.fixed .zero)
    | .there (.there j) => nomatch j
  positive := by
    intro J i
    cases i with
    | here => rfl
    | there i => cases i with
      | here => rfl
      | there j => nomatch j

theorem unsupportedTailSelected : accepted ((unsupportedTail : Kernel.Predicate.Family.System S N [K,K]).body .here) = true := rfl

theorem unsupportedTailRejected : compileFamily (unsupportedTail : Kernel.Predicate.Family.System S N [K,K]) = none := rfl

/-- A parameterized list specification, with a caller-supplied element
    predicate and one recursive predicate. Equal arities do not alias slots. -/
def listSource : Parameterized.Source S N [K] [K] :=
  fun i => match i with
    | .here => .plus (.fixed .one) (.tensor (.hole .here (identitySubstitution K)) (.hole (.there .here) (identitySubstitution K)))
    | .there j => nomatch j

theorem listAccepted : Parameterized.check (listSource : Parameterized.Source S N [K] [K]) = true := rfl

def listFamily (a : Formula S N K) : Family S N [K] :=
  Parameterized.family listSource listAccepted (Single.singleAssignment a)

theorem listFill (a : Formula S N K) (inv : Assignment S N [K]) :
    (listFamily a .here).fill inv = .plus .one (.tensor a (inv .here)) := by
  rw [listFamily, Parameterized.fill]
  have head : Single.singleAssignment a .here = a := rfl
  simp only [listSource, Template.instantiate, Single.embed, Nested.Slots.join, head, substituteFormulaIdentity]

theorem listNil (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [] (.mu (listFamily a) .here args) := .muR (.plusR1 .oneR)

theorem listCons (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a, .mu (listFamily a) .here args] (.mu (listFamily a) .here args) := by
  apply Derives.muR
  rw [listFill]
  exact .plusR2 (.tensorR .id .id)

theorem listBuild (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (n : Nat) :
    CutFree w (Nested.chain (substituteFormula args a) n) (.mu (listFamily a) .here args) := by
  induction n with
  | zero => exact listNil a w args
  | succ n ih =>
    apply Derives.muR
    rw [listFill]
    exact .plusR2 (.tensorR .id ih)

/-- A compiler parameter may itself be a three-level dependent definition. -/
theorem nestedListBuild (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (n : Nat) :
    CutFree w (Nested.chain (substituteFormula args (Nested.solve (Nested.threeBlocks K) (Nested.triple a) (.there (.there .here)))) n)
      (.mu (listFamily (Nested.solve (Nested.threeBlocks K) (Nested.triple a) (.there (.there .here)))) .here args) :=
  listBuild _ w args n

/-- This family simply returns the supplied predicate. Solving the auxiliary
    parameter equation jointly would instead choose the least empty value. -/
def identitySource : Parameterized.Source S N [K] [K] :=
  fun i => match i with
    | .here => .hole .here (identitySubstitution K)
    | .there j => nomatch j

theorem identityAccepted : Parameterized.check (identitySource : Parameterized.Source S N [K] [K]) = true := rfl

def identityFamily (a : Formula S N K) : Family S N [K] :=
  Parameterized.family identitySource identityAccepted (Single.singleAssignment a)

theorem identityFill (a : Formula S N K) (inv : Assignment S N [K]) :
    (identityFamily a .here).fill inv = a := by
  rw [identityFamily, Parameterized.fill]
  have head : Single.singleAssignment a .here = a := rfl
  simp only [identitySource, Template.instantiate, Nested.Slots.join, head, substituteFormulaIdentity]

theorem identityBuild (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a] (.mu (identityFamily a) .here args) := by
  apply Derives.muR
  rw [identityFill]
  exact .id

theorem identityEliminate (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [.mu (identityFamily a) .here args] (substituteFormula args a) := by
  apply Derives.muL (I := Single.singleAssignment a) _ (fun _ => .refl _) .id
  intro J i
  cases i with
  | here =>
    rw [identityFill]
    exact .id
  | there j => nomatch j

theorem identityUnitBuild (w : World S N G) (args : Substitution S K G) :
    CutFree w [] (.mu (identityFamily (.one : Formula S N K)) .here args) := .muR .oneR

theorem identityNoDiscard (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [.mu (identityFamily token) .here (identitySubstitution G)] .one) := by
  intro bad
  have build := identityBuild (token : Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at build
  exact noDiscard hist (.cut rfl (build.ofCutFree .full) bad)

theorem identityNoDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [.mu (identityFamily token) .here (identitySubstitution G)]
      (.tensor (.mu (identityFamily token) .here (identitySubstitution G)) (.mu (identityFamily token) .here (identitySubstitution G)))) := by
  intro bad
  have build := identityBuild (token : Formula S N G) (World.base hist) (identitySubstitution G)
  have consume := identityEliminate (token : Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at build consume
  exact noDuplication hist (.cut rfl (build.ofCutFree .full)
    (.cut rfl bad (.tensorL (.tensorR (consume.ofCutFree .full) (consume.ofCutFree .full)))))

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
