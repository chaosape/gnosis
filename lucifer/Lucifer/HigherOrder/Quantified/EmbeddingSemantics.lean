import Lucifer.HigherOrder.Quantified.Transport
import Lucifer.HigherOrder.Quantified.Semantics

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}

theorem interpEmbed (M : ResourceInterpretation S p) (A : Linear.Formula S p G)
    (env : Environment M.terms G) : interp M (embed A) env = (M.interp A env).val := by
  induction A with
  | atom | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [embed, interp, ih, jh]; rfl
  | bang A ih => simp only [embed, interp, ih]; rfl

end Lucifer.HigherOrder.Quantified
