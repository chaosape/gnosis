import Lucifer.Inductive.General.Completeness
import Lucifer.Inductive.General.Resource
import Lucifer.Inductive.General.Embedding
import Lucifer.Countermodels
import Lucifer.Metatheory.Distribution

namespace Lucifer.Inductive.General

/-- Recursion without a seed is empty, even when its folded formula is used
    through arbitrary linear contexts. -/
theorem pureRecursionEmpty : CutFree [.mu .recur] .zero := induction .recur .id

def seed (a : Formula) : Body := .plus (.fixed a) .recur

theorem seedFold (a : Formula) : CutFree [a] (.mu (seed a)) := .muR (.plusR1 .id)

theorem seedInduction (a : Formula) : CutFree [.mu (seed a)] a :=
  induction (seed a) (.plusL .id .id)

/-- A recursive resource list can be constructed with exactly its elements. -/
def listBody (a : Formula) : Body := .plus (.fixed .one) (.tensor (.fixed a) .recur)

theorem listNil (a : Formula) : CutFree [] (.mu (listBody a)) := .muR (.plusR1 .oneR)

theorem listCons (a : Formula) : CutFree [a, .mu (listBody a)] (.mu (listBody a)) :=
  .muR (.plusR2 (.tensorR .id .id))

theorem listBuild (a : Formula) (n : Nat) :
    CutFree (List.replicate n a) (.mu (listBody a)) := by
  induction n with
  | zero => exact listNil a
  | succ n ih => exact .muR (.plusR2 (.tensorR (G := [a]) .id ih))

/-- The invariant itself may contain fixed points and be larger than the body. -/
theorem nestedInvariant (a b : Formula) :
    CutFree [.mu (seed (.tensor (.mu (listBody a)) (.bang b)))]
      (.tensor (.mu (listBody a)) (.bang b)) := seedInduction _

/-- Recursive occurrences may occur beneath bang and implication codomains. -/
theorem bangRecursionEmpty : CutFree [.mu (.bang .recur)] .zero :=
  induction (.bang .recur) (.derelict .id)

theorem implicationUnfold (a : Formula) :
    CutFree [.mu (.lolli a .recur)] (.lolli a (.mu (.lolli a .recur))) := unfold _

/-- Cut elimination also covers cuts whose two premises both use induction. -/
theorem seedCompose (a : Formula) : CutFree [.mu (seed (.mu (seed a)))] a := by
  simpa only [List.append_nil] using cutAdmissible (d := [])
    (seedInduction (.mu (seed a))) (seedInduction a)

theorem bodyComparison (a b : Body)
    (step : forall i, CutFree [a.fill i] (b.fill i)) : CutFree [.mu a] (.mu b) := by
  apply induction a
  simpa only [List.append_nil] using cutAdmissible (d := []) (step (.mu b)) (fold b)

/-- All old invalid resource manipulations remain invalid despite arbitrary
    intermediate induction formulas and cuts. -/
theorem noDuplication (i : Nat) : Not (Provable [.atom i] (.tensor (.atom i) (.atom i))) :=
  fun d => Lucifer.noDuplicationModel i (Lucifer.soundness
    (conservativity (g := [.atom i]) (c := .tensor (.atom i) (.atom i)) d) Lucifer.tokens)

theorem noDiscard (i : Nat) : Not (Provable [.atom i] .one) :=
  fun d => Lucifer.noDiscardModel i (Lucifer.soundness
    (conservativity (g := [.atom i]) (c := .one) d) Lucifer.tokens)

theorem consistency (i : Nat) : Not (Provable [] (.atom i)) :=
  fun d => Nat.zero_ne_one (Lucifer.soundness
    (conservativity (g := []) (c := .atom i) d) Lucifer.tokens 0 rfl)

theorem zeroConsistency : Not (Provable [] .zero) :=
  fun d => (Lucifer.soundness
    (conservativity (g := []) (c := .zero) d) Lucifer.tokens 0 rfl)

theorem noBangFromWith (i : Nat) :
    Not (Provable [.conj .one (.atom i)] (.bang (.atom i))) := by
  intro d
  apply Lucifer.invalidBangFromWith i
  intro r
  exact (embedValid r [.conj .one (.atom i)] (.bang (.atom i))).mp (resourceSoundness d r)

theorem noDistribution : Not (Provable [.conj (.atom 0) (.plus (.atom 1) (.atom 2))]
    (.plus (.conj (.atom 0) (.atom 1)) (.conj (.atom 0) (.atom 2)))) :=
  fun d => Lucifer.Diamond.refutesDistribution (Lucifer.algebraSoundness
    (conservativity (g := [.conj (.atom 0) (.plus (.atom 1) (.atom 2))])
      (c := .plus (.conj (.atom 0) (.atom 1)) (.conj (.atom 0) (.atom 2))) d) Lucifer.Diamond.model)

/-- The least list of indivisible tokens is not disposable. -/
theorem noDiscardList : Not (Provable [.mu (listBody (.atom 0))] .one) := by
  intro d
  have p : Provable [.atom 0] (.mu (listBody (.atom 0))) := (listBuild (.atom 0) 1).toFull
  apply noDiscard 0
  simpa only [List.append_nil] using Derives.cut (D := []) rfl p d

end Lucifer.Inductive.General
