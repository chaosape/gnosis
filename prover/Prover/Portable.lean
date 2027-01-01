import Prover.Reasoning
import Logic.Reasoning.Higher.Format

/-! Export an already replayed R derivation to the standalone checker.
The tree is unchanged. It needs no external lemmas or references. -/
namespace Gnosis.Prover.Reasoning
open Logic.Reasoning.Higher.Wire

def portable (raw : Raw) : List Nat :=
  emit (.pair (.num 0) (.pair (.num 0) raw)) []

theorem Replayed.portable {rules : Context} {goal : Form} {raw : Raw}
    (ok : Replayed rules goal raw) :
    checkTokens (emit (claim rules goal).encode []) (Reasoning.portable raw) = true := by
  have expected : (decode (emit (claim rules goal).encode []) >>= getClaim) =
      some (claim rules goal) := by
    rw [decode_iff.mpr rfl]
    exact get_claim (claim rules goal)
  unfold checkTokens Reasoning.portable
  rw [expected, decode_iff.mpr rfl]
  exact ok

end Gnosis.Prover.Reasoning
