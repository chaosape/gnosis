import Logic.Reasoning.Specification.Propositional.ProofCheck.Family

/-! Internal R formulas for the T04 local checker.

`Valid` is the checked verdict for a tree. `HeightAt` is the checked height
equation. `AtMost` compares unary labels by the existing checked addition
operation, and `Bound` existentially selects a valid tree with a height no
larger than the stated bound. These are formulas of R, not Lean predicates.
-/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

def labelAddCall {V : List SortCode} (left right : Term signature V .label) :
    Term signature V .label :=
  Term.apply (signature := signature) (Fn.op .labelAdd) (at2 left right)

def valid {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula)
    (proof : Expr V .proof) : Form signature V :=
  .conj (.eq (proofCheckCall proof) verdictTrue)
    (.conj (.eq (proofModeCall proof) mode)
      (.conj (.eq (proofContextCall proof) context)
         (.eq (proofFormulaCall proof) formula)))

def heightAt {V : List SortCode} (proof : Expr V .proof)
    (height : Expr V .label) : Form signature V :=
  .eq (proofHeightCall proof) height

private def atMostBody {V : List SortCode}
    (small large : Expr V .label) : Form signature (.label :: V) :=
  let slack : Expr (.label :: V) .label := .var (.head (V := V) .label)
  .eq (Term.rename (Ren.weaken .label) large)
    (labelAddCall (Term.rename (Ren.weaken .label) small) slack)

def atMost {V : List SortCode} (small large : Expr V .label) :
    Form signature V :=
  .ex .label (atMostBody small large)

private def boundBody {V : List SortCode} (mode : Expr V .mode)
    (bound : Expr V .label) (context : Expr V .context)
    (formula : Expr V .formula) : Form signature (.proof :: V) :=
  let tree : Expr (.proof :: V) .proof := .var (.head (V := V) .proof)
  let mode' := Term.rename (Ren.weaken .proof) mode
  let bound' := Term.rename (Ren.weaken .proof) bound
  let context' := Term.rename (Ren.weaken .proof) context
  let formula' := Term.rename (Ren.weaken .proof) formula
  .conj (valid mode' context' formula' tree)
    (atMost (proofHeightCall tree) bound')

/-- Some valid proof tree for `(mode, context |- formula)` has height at most
`bound`. -/
def bound {V : List SortCode} (mode : Expr V .mode)
    (bound : Expr V .label) (context : Expr V .context)
    (formula : Expr V .formula) : Form signature V :=
  .ex .proof (boundBody mode bound context formula)

/-- A bound for an extended displayed left context `G ++ D`. -/
def withinR {V : List SortCode} (mode : Expr V .mode)
    (bound : Expr V .label) (left right : Expr V .context)
    (formula : Expr V .formula) : Form signature V :=
  ProofCheck.bound mode bound (contextAppendCall left right) formula

end Logic.Reasoning.Specification.Propositional.ProofCheck
