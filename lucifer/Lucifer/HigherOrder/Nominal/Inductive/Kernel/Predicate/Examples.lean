import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Abstraction
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceBinding
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Sequent
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.SemanticVariance
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Examples

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

def singleAssignment (a : Formula S N K) : Assignment S N [K] :=
  fun i => match i with | .here => a | .there j => nomatch j

def parameter : Template S N [K] K := .hole .here (identitySubstitution K)

def listTemplate : Template S N [K] K :=
  .mu (.plus (.fixed (.fixed .one)) (.tensor (.fixed parameter) (.recur (identitySubstitution K))))
    (identitySubstitution K)

def negativeTemplate : Template S N [K] K := .lolli parameter (.fixed .zero)

def mixedTemplate : Template S N [K] K := .lolli parameter parameter

theorem parameterInstance (a : Formula S N K) : parameter.instantiate (singleAssignment a) = a :=
  substituteFormulaIdentity a

theorem listInstance (a : Formula S N K) : listTemplate.instantiate (singleAssignment a) = definition (listBody a) := by
  simp only [listTemplate, Template.instantiate, Definition.instantiate, parameterInstance, listBody, definition]

theorem listCovariant : (listTemplate : Template S N [K] K).checkVariance (fun _ => true) true = true := rfl

theorem negativeContravariant : (negativeTemplate : Template S N [K] K).checkVariance (fun _ => false) true = true := rfl

theorem negativeNotCovariant : (negativeTemplate : Template S N [K] K).checkVariance (fun _ => true) true = false := rfl

theorem mixedNotCovariant : (mixedTemplate : Template S N [K] K).checkVariance (fun _ => true) true = false := rfl

theorem mixedNotContravariant : (mixedTemplate : Template S N [K] K).checkVariance (fun _ => false) true = false := rfl

theorem listParameterMap (a b : Formula S N K) (h : CutFree (parameterWorld K) [a] b) :
    CutFree (parameterWorld K) [definition (listBody a)] (definition (listBody b)) := by
  have related : UniformLe (singleAssignment a) (singleAssignment b) := by
    intro J i
    cases i with
    | here => exact h
    | there j => nomatch j
  have mapped := Template.positiveMap listTemplate listCovariant related (parameterWorld K)
  simpa only [listInstance] using mapped

/-- This law crosses the definition binder, not only its call arguments. -/
theorem listReplacement (a : Template S N [K] K) :
    listTemplate.bind (fun i => match i with | .here => a | .there j => nomatch j) =
      .mu (.plus (.fixed (.fixed .one)) (.tensor (.fixed a) (.recur (identitySubstitution K))))
        (identitySubstitution K) := by
  simp only [listTemplate, Template.bind, Definition.bind, parameter, Template.substituteIdentity]

theorem allParameterInstance (s : Ty S.arity) (a : Formula S N [s]) :
    (Template.all s (parameter : Template S N [[s]] [s])).instantiate (singleAssignment a) = .all s a := by
  rw [Template.instantiate, parameterInstance]

theorem exParameterInstance (s : Ty S.arity) (a : Formula S N [s]) :
    (Template.ex s (parameter : Template S N [[s]] [s])).instantiate (singleAssignment a) = .ex s a := by
  rw [Template.instantiate, parameterInstance]

theorem nablaParameterInstance (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N [s]) :
    (Template.nabla s allowed (parameter : Template S N [[s]] [s])).instantiate (singleAssignment a) = .nabla s allowed a := by
  rw [Template.instantiate, parameterInstance]

/-- A single implication cannot replace an antecedent in the forward direction.
    Otherwise zero -o zero would imply one -o zero and hence prove zero. -/
theorem noCovariantAntecedent :
    Not (Provable (S := S) (N := N) (World.base .empty) [.lolli .zero .zero] (.lolli .one .zero)) := by
  intro h
  have contradiction : Provable (S := S) (N := N) (World.base .empty) [] .zero :=
    .cut rfl (.cut rfl (.lolliR .id) h) (.lolliL .oneR .id)
  exact consistency .empty contradiction

theorem notEveryTemplateMonotone : Not (forall (a : Template S N [[]] [])
    (rho eta : Assignment S N [[]]), UniformLe rho eta ->
    CutFree (World.base .empty) [a.instantiate rho] (a.instantiate eta)) := by
  intro all
  have le : UniformLe (singleAssignment (Formula.zero : Formula S N [])) (singleAssignment .one) := by
    intro J i
    cases i with
    | here => exact .zeroL
    | there j => nomatch j
  have impossible := all negativeTemplate _ _ le
  exact noCovariantAntecedent (impossible.ofCutFree .full)

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
