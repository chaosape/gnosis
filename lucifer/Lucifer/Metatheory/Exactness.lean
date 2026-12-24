import Lucifer.Countermodels
import Lucifer.Metatheory.Cut

/-! A limit of the exact predicate semantics for the exponential. -/
namespace Lucifer
open Formula

/-- Only the exact subclass is quantified over here. The corresponding
    statement for resource validity fails by invalidBangFromWith. -/
theorem bangFromWithValid (M : PartialModel) (A : Formula) : M.Valid [one & A] (!A) := by
  unfold PartialModel.Valid
  rw [M.singleton]
  exact fun _ h => h

/-- A cut-free proof with this shape must start by choosing a projection,
    up to exchanges of the singleton context. Promotion is unavailable. -/
private theorem projectBeforePromotion {A B C} (d : CutFree [A & B] (!C)) :
    CutFree [A] (!C) \/ CutFree [B] (!C) := by
  generalize h : [A & B] = G at d
  generalize k : bang C = F at d
  induction d with
  | exchange p _ ih =>
    rw [<- h] at p
    exact ih p.eq_singleton.symm k
  | withL1 e _ =>
    cases h
    cases k
    exact .inl e
  | withL2 e _ =>
    cases h
    cases k
    exact .inr e
  | promote g _ _ =>
    subst_vars
    let .intro X eq := g (.head _)
    cases eq
  | cut bad => cases bad
  | _ => cases k <;> cases h

/-- Neither projection supplies a proof of !p in the token model. -/
theorem noBangFromWith (i : Nat) : Not (Provable [one & atom i] (!(atom i))) := by
  intro d
  rcases projectBeforePromotion (cutElimination d) with left | right
  . have h := soundness left tokens
    unfold Model.Valid at h
    rw [tokens.singleton] at h
    exact Nat.zero_ne_one (And.right (h 0 rfl))
  . have h := soundness right tokens
    unfold Model.Valid at h
    rw [tokens.singleton] at h
    exact Nat.one_ne_zero (And.left (h 1 rfl))

end Lucifer
