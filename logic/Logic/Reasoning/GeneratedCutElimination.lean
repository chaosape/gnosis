import Logic.Reasoning.GeneratedDerivation
import Logic.Reasoning.CutElimination

/-! Structural cut results for R extended by generated data induction. The
induction rule is analytic in its case premises: proof substitution acts on
each displayed case and does not change the motive or add a cut. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

namespace GeneratedDerives

variable {description : DataDescription S signature} {V : List S}

/-- Every full generated derivation has a free generated derivation. Each
ordinary composition is discharged in the base calculus; generated
induction cases are rewritten recursively. -/
theorem eliminateCuts {H : List (Form signature V)}
    {formula : Form signature V}
    (proof : GeneratedDerives description .full H formula) :
    GeneratedDerives description .free H formula := by
  induction proof with
  | core ordinary => exact .core (Derives.eliminateCuts ordinary)
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor) target

/-- Embed a free generated derivation in full mode without changing a rule. -/
theorem embedFree {H : List (Form signature V)}
    {formula : Form signature V}
    (proof : GeneratedDerives description .free H formula) :
    GeneratedDerives description .full H formula := by
  induction proof with
  | core ordinary => exact .core (Derives.embedFree ordinary)
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor) target

end GeneratedDerives

end Logic.Reasoning
