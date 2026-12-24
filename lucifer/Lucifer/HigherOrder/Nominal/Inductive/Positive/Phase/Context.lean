import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Interpretation
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Operations

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K : List (Ty S.arity)}

def context : Context S N K -> Predicate S N K
  | [] => unit
  | a :: g => tensor (interpretFormula a) (context g)

theorem contextClosed (g : Context S N K) : Closed (context g) := by
  cases g <;> exact closeClosed _

theorem contextNatural (g : Context S N K) : Natural (context g) := by
  cases g <;> exact closeNatural _

theorem contextSingleton (a : Formula S N K) :
    @Eq (Predicate S N K) (context [a]) (interpretFormula a) := by
  simp only [context]
  rw [tensorComm (formulaCandidate a).natural unitCandidate.natural,
    tensorUnit (formulaCandidate a).closed (formulaCandidate a).natural]

theorem contextAppend (g d : Context S N K) :
    @Eq (Predicate S N K) (context (g ++ d)) (tensor (context g) (context d)) := by
  induction g with
  | nil => exact (tensorUnit (contextClosed d) (contextNatural d)).symm
  | cons a g ih =>
    simp only [List.cons_append, context, ih,
      tensorAssoc (formulaCandidate a).natural (contextNatural g) (contextNatural d)]

theorem contextPerm {g d : Context S N K} (p : g.Perm d) :
    @Eq (Predicate S N K) (context g) (context d) := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [context, ih]
  | swap a b g =>
    simp only [context]
    rw [<- tensorAssoc (formulaCandidate b).natural (formulaCandidate a).natural (contextNatural g),
      tensorComm (formulaCandidate b).natural (formulaCandidate a).natural,
      tensorAssoc (formulaCandidate a).natural (formulaCandidate b).natural (contextNatural g)]
  | trans _ _ ih jh => exact ih.trans jh

theorem contextMember {G} (g : Context S N K) (w : World S N G) (args : Substitution S K G) :
    context g w args (substituteContext args g) := by
  induction g with
  | nil => exact enter emptyNatural w args [] rfl
  | cons a g ih =>
    exact @tensorIntro S N K G (interpretFormula a) (context g) (formulaCandidate a).natural
      (contextNatural g) w args [substituteFormula args a] _ ((formulaCandidate a).identity w args) ih

theorem contextSubstitution {H} (g : Context S N K) (sigma : Substitution S K H) :
    @Eq (Predicate S N H) (context (substituteContext sigma g)) (reindex sigma (context g)) := by
  induction g with
  | nil => exact (unitReindex sigma).symm
  | cons a g ih =>
    change @Eq (Predicate S N H)
      (tensor (interpretFormula (substituteFormula sigma a)) (context (substituteContext sigma g)))
      (reindex sigma (tensor (interpretFormula a) (context g)))
    rw [interpretFormulaSubstitution, ih, tensorReindex]

theorem contextReusable {g : Context S N K} (h : Reusable g) : Included (context g) (bang (context g)) := by
  induction g with
  | nil => exact bangUnit
  | cons a g ih =>
    let .intro b hb := h a (.head _)
    subst a
    intro G w args d hd
    exact @bangMul S N K (bang (interpretFormula b)) (context g) (closeNatural _) (contextNatural g) G w args d
      (tensorMono (bangDig (formulaCandidate b).natural) (ih h.tail) w args d hd)

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
