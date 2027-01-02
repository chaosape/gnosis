import Verifier.CliFault
import Verifier.OptionEntry

/-! The offending word can occur more than once. Track its position
through each consumed flag, cluster member and option value. -/
namespace Gnosis.Verifier.Cli.OptionCode

variable {opts : Options} {xs : List Arg} {ss : List Symbol} {off : Nat}

inductive StopsAt (opts : Options) : List Arg -> List Symbol -> Nat -> Int32 -> Prop where
  | load {x xs off i} : StopsAt opts (x :: xs) (classify opts x) off i ->
      StopsAt opts (x :: xs) [] off i
  | bad {x xs more sym off} : policy sym.1 (look more xs) = .reject ->
      StopsAt opts (x :: xs) (sym :: more) off (Int32.ofNat (off+1))
  | flag {x xs k off i} : StopsAt opts xs [] (off+1) i ->
      StopsAt opts (x :: xs) [(.flag,k)] off i
  | cluster {x xs k y ys off i} : StopsAt opts (x :: xs) (y :: ys) off i ->
      StopsAt opts (x :: xs) ((.flag,k) :: y :: ys) off i
  | value {x v xs k off i} : StopsAt opts xs [] (off+2) i ->
      StopsAt opts (x :: v :: xs) [(.value,k)] off i

theorem StopsAt.unique {i j : Int32} (a : StopsAt opts xs ss off i)
    (b : StopsAt opts xs ss off j) : i = j := by
  induction a with
  | load _ ih => cases b with | load t => exact ih t
  | bad reject =>
    cases b with
    | bad => rfl
    | flag => cases h : look [] _ <;> rw [h] at reject <;> contradiction
    | cluster | value => contradiction
  | flag _ ih =>
    cases b with
    | bad h => cases e : look [] _ <;> rw [e] at h <;> contradiction
    | flag t => exact ih t
  | cluster _ ih =>
    cases b with
    | bad => contradiction
    | cluster t => exact ih t
  | value _ ih =>
    cases b with
    | bad => contradiction
    | value t => exact ih t

theorem Key.unique (l : Layout opts) {item : Symbol} {i j : Int64}
    (a : Key opts item i) (b : Key opts item j) : i = j := by
  generalize eq : item = other at b
  cases a <;> cases b <;> try rfl
  all_goals simp only [symbol,Prod.mk.injEq] at eq
  all_goals try (have fail := eq.1; split at fail <;> contradiction)
  rename_i d hd e he
  by_cases same : d = e
  . rw [same]
  exact False.elim ((l.diff hd he same).1 eq.2)

end Gnosis.Verifier.Cli.OptionCode
