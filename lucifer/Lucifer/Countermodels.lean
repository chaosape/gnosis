import Lucifer.Metatheory.Soundness
import Lucifer.Semantics.Budget
import Lucifer.Semantics.Slots

namespace Lucifer
open Formula

/-- Count tokens under addition. Each atom requires exactly one token. -/
abbrev tokens : Model where
  Resource := Nat
  unit := 0
  mul := Nat.add
  leftId := Nat.zero_add
  comm := Nat.add_comm
  assoc := Nat.add_assoc
  val := fun _ r => r = 1

theorem noDuplicationModel (i : Nat) :
    Not (tokens.Valid [atom i] (atom i ** atom i)) := by
  intro h
  unfold Model.Valid at h
  rw [tokens.singleton] at h
  apply tokens.starCases (h 1 rfl)
  intro x y e hx hy
  change 1 = x + y at e
  change x = 1 at hx
  change y = 1 at hy
  rw [hx, hy] at e
  contradiction

theorem noDiscardModel (i : Nat) : Not (tokens.Valid [atom i] one) := by
  intro h
  unfold Model.Valid at h
  rw [tokens.singleton] at h
  exact Nat.one_ne_zero (h 1 rfl)

/-- These refutations apply even to derivations that use cut. -/
theorem noDuplication (i : Nat) : Not (Provable [atom i] (atom i ** atom i)) :=
  fun d => noDuplicationModel i (soundness d tokens)

theorem noDiscard (i : Nat) : Not (Provable [atom i] one) :=
  fun d => noDiscardModel i (soundness d tokens)

/-- Promotion without the reusable-context restriction would fail at one token. -/
theorem noPromotion (i : Nat) : Not (Provable [atom i] (!(atom i))) := by
  intro d
  have h := soundness d tokens
  unfold Model.Valid at h
  rw [tokens.singleton] at h
  exact Nat.one_ne_zero (And.left (h 1 rfl))

/-- The original atomic consistency result still holds with additives and cut. -/
theorem consistency (i : Nat) : Not (Provable [] (atom i)) := by
  intro d
  exact Nat.zero_ne_one (soundness d tokens 0 rfl)

/-- The empty context holds at the unit, whereas additive false holds nowhere. -/
theorem zeroConsistency : Not (Provable [] zero) := by
  intro d
  exact soundness d tokens 0 rfl

/-- In a total model, the resource satisfying A can always extend itself. -/
theorem totalClash (M : Model) (A : Formula) : M.Valid [A & (A -o zero)] zero := by
  unfold Model.Valid
  rw [M.singleton]
  intro r h
  exact And.right h r (And.left h)

/-- The same resource can satisfy both alternatives if self-composition fails. -/
theorem slotsCountermodel (i : Nat) :
    Not (Slots.model.Valid [atom i & (atom i -o zero)] zero) := by
  unfold PartialModel.Valid
  rw [Slots.model.singleton]
  intro h
  apply h (Slots.single i)
  exact And.intro rfl ((Slots.wandZero i _).mpr (Nat.beq_refl i))

/-- Total models alone cannot detect this failure of derivability. -/
theorem noSelfClash (i : Nat) :
    Not (Provable [atom i & (atom i -o zero)] zero) :=
  fun d => slotsCountermodel i (partialSoundness d Slots.model)

/-- One disposable token witnesses the failure of any conclusion it cannot pay for. -/
private theorem budgetRefutation {i : Nat} {C : Formula}
    (fails : Not ((Budget.model i).interp C ((1, 0) : Budget.Stock))) :
    Not (Valid [one & atom i] C) := by
  intro valid
  have h := valid (Budget.model i)
  unfold ResourceModel.Valid at h
  rw [ResourceModel.singleton] at h
  exact fails (h _ (Budget.affordable i))

theorem invalidBangFromWith (i : Nat) : Not (Valid [one & atom i] (!(atom i))) :=
  budgetRefutation (Budget.notReusable i)

theorem invalidDuplicationFromWith (i : Nat) :
    Not (Valid [one & atom i] (atom i ** atom i)) :=
  budgetRefutation (Budget.tooFew i)

theorem noDuplicationFromWith (i : Nat) :
    Not (Provable [one & atom i] (atom i ** atom i)) :=
  fun d => invalidDuplicationFromWith i (resourceSoundness d)

end Lucifer
