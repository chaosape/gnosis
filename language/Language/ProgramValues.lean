import Language.ProgramEval

/-! Faithfulness of the values, names and scoped environments shared by
SL expression evaluation, assignment and the interpreter. -/
namespace Gnosis.Language.ProgramLogic
open Gnosis.Libraries.Object
open ApiCode

private theorem draw_injective {a b : DrawResult}
    (h : drawResult a = drawResult b) : a = b := by
  cases a <;> cases b <;> simp [drawResult] at h <;> first | rfl | exact congrArg _ (int32_injective h)

theorem value_injective {a b : Value} (h : valueCode a = valueCode b) : a = b := by
  cases a <;> cases b <;> simp [valueCode, taggedCode, ProgramMachine.tagEq] at h
  . rfl
  . rename_i a b
    cases a <;> cases b <;> simp_all
  . exact congrArg _ (int32_injective h)
  . exact congrArg _ (int64_injective h)
  . exact congrArg _ (UInt32.toNat_inj.mp (natCode_injective h))
  . exact congrArg _ (ptr_injective h)
  . exact congrArg _ (draw_injective h)
  . exact congrArg _ (list_injective byte_injective h)

theorem name_injective {a b : String} (h : stringCode a = stringCode b) : a = b := by
  have same := list_injective natCode_injective h
  apply String.toList_inj.mp
  suffices forall xs ys : List Char, xs.map Char.toNat = ys.map Char.toNat -> xs = ys from
    this _ _ same
  intro xs
  induction xs with
  | nil => intro ys eq; cases ys <;> simp_all
  | cons x xs ih =>
    intro ys eq
    cases ys with
    | nil => cases eq
    | cons y ys =>
      have parts := List.cons.inj eq
      rw [Char.toNat_inj.mp parts.1, ih _ parts.2]

theorem env_injective {a b : EvalEnv} (h : envCode a.locals = envCode b.locals) : a = b := by
  cases a
  cases b
  congr 1
  suffices forall xs ys, envCode xs = envCode ys -> xs = ys from this _ _ h
  intro xs
  induction xs with
  | nil => intro ys eq; cases ys <;> simp_all [envCode]
  | cons x xs ih =>
    intro ys eq
    cases ys with
    | nil => cases eq
    | cons y ys =>
      simp only [envCode, Data.fork.injEq] at eq
      have fst : x = y := Prod.ext (name_injective eq.1.1) (value_injective eq.1.2)
      rw [fst, ih _ eq.2]

end Gnosis.Language.ProgramLogic
