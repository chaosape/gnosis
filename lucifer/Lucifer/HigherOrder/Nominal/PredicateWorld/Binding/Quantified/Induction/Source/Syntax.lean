import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Naturality
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Strict
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Single

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Inductive.Kernel.Predicate (Slot Template Definition)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}
variable {G H K : List (Ty S.arity)}

/-- Expand closed kernel formulas through the checked legacy embeddings. -/
def closed (a : Inductive.Kernel.Formula S N G) : Formula S N P G :=
  Family.Deep.embed (Inductive.Positive.Strict.embed (Inductive.Mutual.Single.embed a))

/-- Closed source formulas cannot acquire a free predicate through replacement. -/
theorem closedReplace {Q} (a : Inductive.Kernel.Formula S N G) (r : Replacement S N P Q G) :
    (closed a).replace r = closed a := Family.Deep.embedReplace _ r

mutual
  /-- Total elaboration of every existing source tree. Local definitions are
      discovered recursively, with their free predicate slots retained. -/
  def template {G} (a : Template S N P G) : Formula S N P G :=
    match a with
    | .hole i args => .pred i args
    | .fixed a => closed a
    | .tensor a b => .tensor (template a) (template b)
    | .lolli a b => .lolli (template a) (template b)
    | .conj a b => .conj (template a) (template b)
    | .plus a b => .plus (template a) (template b)
    | .bang a => .bang (template a)
    | .all s a => .all s (template a)
    | .ex s a => .ex s (template a)
    | .nabla s allowed a => .nabla s allowed (template a)
    | .mu b args => leastAt ((definition b).substitute (formalArguments _ G)) args
  /-- The local recursive predicate is slot zero; captured source predicates
      are shifted once. A nested source template cannot capture this local
      slot accidentally. -/
  def definition {K G} (b : Definition S N P K G) : Formula S N (K :: P) G :=
    match b with
    | .recur args => .pred .here args
    | .fixed a => (template a).rename (fun i => .there i)
    | .tensor a b => .tensor (definition a) (definition b)
    | .lolli a b => .lolli ((template a).rename (fun i => .there i)) (definition b)
    | .conj a b => .conj (definition a) (definition b)
    | .plus a b => .plus (definition a) (definition b)
    | .bang a => .bang (definition a)
    | .all s a => .all s (definition a)
    | .ex s a => .ex s (definition a)
    | .nabla s allowed a => .nabla s allowed (definition a)
end

/-- A local definition's formal arguments precede the unused term captures. -/
def operator (b : Definition S N P K K) : Operator S N P G K :=
  (definition b).substitute (formalArguments K G)

theorem operatorSubstitute (b : Definition S N P K K) (sigma : Substitution S G H) :
    (operator b).substitute (underArguments K sigma) = operator b := by
  rw [operator, Formula.substituteComposition]
  apply congrArg (fun s : Substitution S K (K ++ H) => (definition b).substitute s)
  funext s v
  exact underFormal sigma v

theorem closedSubstitute (a : Inductive.Kernel.Formula S N G) (sigma : Substitution S G H) :
    closed (P := P) (Inductive.Kernel.substituteFormula sigma a) = (closed a).substitute sigma := by
  rw [closed, Inductive.Mutual.Single.embedSubstitution, Inductive.Positive.Strict.embedSubstitution,
    Family.Deep.embedSubstitution]
  rfl

theorem templateSubstitute {G H} (a : Template S N P G) (sigma : Substitution S G H) :
    template (a.substitute sigma) = (template a).substitute sigma := by
  match a with
  | .hole i args => rfl
  | .fixed a => exact closedSubstitute a sigma
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Template.substitute, template, Formula.substitute, templateSubstitute a, templateSubstitute b]
  | .bang a | .all s a | .ex s a | .nabla s allowed a =>
    simp only [Template.substitute, template, Formula.substitute, templateSubstitute a]
  | .mu b args =>
    change leastAt (operator b) (Lucifer.HigherOrder.Quantified.composeSubstitution args sigma) = (leastAt (operator b) args).substitute sigma
    rw [leastAtSubstitute, operatorSubstitute]
termination_by structural a

theorem definitionSubstitute {K G H} (b : Definition S N P K G) (sigma : Substitution S G H) :
    definition (b.substitute sigma) = (definition b).substitute sigma := by
  match b with
  | .recur args => rfl
  | .fixed a =>
    simp only [Definition.substitute, definition, templateSubstitute, Formula.renameSubstitute]
  | .tensor a b | .conj a b | .plus a b =>
    simp only [Definition.substitute, definition, Formula.substitute, definitionSubstitute a, definitionSubstitute b]
  | .lolli a b =>
    simp only [Definition.substitute, definition, Formula.substitute, templateSubstitute, Formula.renameSubstitute, definitionSubstitute b]
  | .bang a | .all s a | .ex s a | .nabla s allowed a =>
    simp only [Definition.substitute, definition, Formula.substitute, definitionSubstitute a]
termination_by structural b

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
