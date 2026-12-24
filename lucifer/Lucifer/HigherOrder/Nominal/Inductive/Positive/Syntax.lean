import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
open Scoped (liftIdentity liftComposition substitutionInstantiateComposition substituteTermIdentity substituteComposition)

/- A call selects one member of a finite, typed recursive family. Every
    component has its own formal argument context. Recursive patterns are
    polarity-indexed, permitting non-strict positive recursion. Nested families are closed
    with respect to the surrounding family's recursive slots. -/
mutual
  inductive Formula (S : Signature) (N : List (Ty S.arity)) : List (Ty S.arity) -> Type where
    | atom {context} (p : Scoped.PredicateSymbol S)
        (arguments : (i : Fin p.arity) -> Term S context (p.domain i)) : Formula S N context
    | equal {context s} (t u : Term S context s) : Formula S N context
    | fresh {context t} (s : (Ty S.arity)) (allowed : List.Mem s N)
        (name : Term S context s) (value : Term S context t) : Formula S N context
    | tensor {context} (a b : Formula S N context) : Formula S N context
    | lolli {context} (a b : Formula S N context) : Formula S N context
    | conj {context} (a b : Formula S N context) : Formula S N context
    | plus {context} (a b : Formula S N context) : Formula S N context
    | one {context} : Formula S N context
    | top {context} : Formula S N context
    | zero {context} : Formula S N context
    | bang {context} (a : Formula S N context) : Formula S N context
    | all {context} (sort : (Ty S.arity)) (body : Formula S N (sort :: context)) : Formula S N context
    | ex {context} (sort : (Ty S.arity)) (body : Formula S N (sort :: context)) : Formula S N context

    | nabla {context} (sort : (Ty S.arity)) (allowed : List.Mem sort N)
        (body : Formula S N (sort :: context)) : Formula S N context
    | mu {P K context} (bodies : {J : List (Ty S.arity)} -> Slot P J -> Pattern S N P true J)
        (slot : Slot P K) (arguments : Substitution S K context) : Formula S N context
  inductive Pattern (S : Signature) (N : List (Ty S.arity)) : List (List (Ty S.arity)) -> Bool -> List (Ty S.arity) -> Type where
    | recur {P K G} (slot : Slot P K) (arguments : Substitution S K G) : Pattern S N P true G
    | fixed {P G polarity} (a : Formula S N G) : Pattern S N P polarity G
    | tensor {P G polarity} (a b : Pattern S N P polarity G) : Pattern S N P polarity G
    | lolli {P G polarity} (domain : Pattern S N P (!polarity) G) (codomain : Pattern S N P polarity G) : Pattern S N P polarity G
    | conj {P G polarity} (a b : Pattern S N P polarity G) : Pattern S N P polarity G
    | plus {P G polarity} (a b : Pattern S N P polarity G) : Pattern S N P polarity G
    | bang {P G polarity} (a : Pattern S N P polarity G) : Pattern S N P polarity G
    | all {P G polarity} (s : Ty S.arity) (a : Pattern S N P polarity (s :: G)) : Pattern S N P polarity G
    | ex {P G polarity} (s : Ty S.arity) (a : Pattern S N P polarity (s :: G)) : Pattern S N P polarity G
    | nabla {P G polarity} (s : Ty S.arity) (allowed : List.Mem s N) (a : Pattern S N P polarity (s :: G)) : Pattern S N P polarity G
end


/-- Positive recursive bodies; negative patterns can occur only under an
    odd number of implication domains. A recursive leaf is always positive. -/
abbrev Body (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) :=
  Pattern S N P true G

abbrev Family (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Body S N P K

abbrev Assignment (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Formula S N K

variable {S : Signature} {N K G H J : List (Ty S.arity)}

def substituteFormula {source target : List (Ty S.arity)} (sigma : Substitution S source target) :
    Formula S N source -> Formula S N target
  | .atom p args => .atom p (fun i => substitute sigma (args i))
  | .equal t u => .equal (substitute sigma t) (substitute sigma u)
  | .fresh s allowed n t => .fresh s allowed (substitute sigma n) (substitute sigma t)
  | .tensor a b => .tensor (substituteFormula sigma a) (substituteFormula sigma b)
  | .lolli a b => .lolli (substituteFormula sigma a) (substituteFormula sigma b)
  | .conj a b => .conj (substituteFormula sigma a) (substituteFormula sigma b)
  | .plus a b => .plus (substituteFormula sigma a) (substituteFormula sigma b)
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .bang a => .bang (substituteFormula sigma a)
  | .all s body => .all s (substituteFormula (liftSubstitution s sigma) body)
  | .ex s body => .ex s (substituteFormula (liftSubstitution s sigma) body)
  | .nabla s allowed body => .nabla s allowed (substituteFormula (liftSubstitution s sigma) body)
  | .mu b i args => .mu b i (composeSubstitution args sigma)

theorem argsIdentity (args : Substitution S K G) :
    @Eq (Substitution S K G) (composeSubstitution args (identitySubstitution G)) args := by
  funext s v
  exact substIdentity (args v)

theorem argsComposition (args : Substitution S K G) (sigma : Substitution S G H) (tau : Substitution S H J) :
    @Eq (Substitution S K J) (composeSubstitution (composeSubstitution args sigma) tau)
      (composeSubstitution args (composeSubstitution sigma tau)) := by
  funext s v
  exact substComposition (args v) sigma tau

theorem substituteFormulaIdentity {G : List (Ty S.arity)} (f : Formula S N G) : substituteFormula (identitySubstitution G) f = f := by
  match f with
  | .atom p args =>
    simp only [substituteFormula]
    congr 1
    funext i
    exact substituteTermIdentity (args i)
  | .equal t u | .fresh _ _ t u => simp only [substituteFormula, substituteTermIdentity]
  | .one | .top | .zero => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substituteFormula, substituteFormulaIdentity a, substituteFormulaIdentity b]
  | .bang a => simp only [substituteFormula, substituteFormulaIdentity a]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substituteFormula, liftIdentity, substituteFormulaIdentity a]
  | .mu b i args => simp only [substituteFormula, argsIdentity]
termination_by structural f

theorem substituteFormulaComposition {G H J : List (Ty S.arity)} (sigma : Substitution S G H) (tau : Substitution S H J)
    (f : Formula S N G) : substituteFormula tau (substituteFormula sigma f) =
      substituteFormula (composeSubstitution sigma tau) f := by
  match f with
  | .atom p args =>
    simp only [substituteFormula]
    congr 1
    funext i
    exact substituteComposition sigma tau (args i)
  | .equal t u | .fresh _ _ t u => simp only [substituteFormula, substituteComposition]
  | .one | .top | .zero => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substituteFormula, substituteFormulaComposition sigma tau a, substituteFormulaComposition sigma tau b]
  | .bang a => simp only [substituteFormula, substituteFormulaComposition sigma tau a]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substituteFormula, substituteFormulaComposition (liftSubstitution s sigma) (liftSubstitution s tau) a,
      liftComposition]
  | .mu b i args => simp only [substituteFormula, argsComposition]
termination_by structural f

def instantiate {context : List (Ty S.arity)} (sort : (Ty S.arity)) (term : Term S context sort)
    (body : Formula S N (sort :: context)) : Formula S N context :=
  substituteFormula (instantiateSubstitution sort term) body

theorem substituteInstantiate {source target : List (Ty S.arity)} (sigma : Substitution S source target)
    (sort : (Ty S.arity)) (term : Term S source sort) (body : Formula S N (sort :: source)) :
    substituteFormula sigma (instantiate sort term body) =
      instantiate sort (substitute sigma term)
        (substituteFormula (liftSubstitution sort sigma) body) := by
  unfold instantiate
  calc
    substituteFormula sigma (substituteFormula (instantiateSubstitution sort term) body) =
        substituteFormula (composeSubstitution (instantiateSubstitution sort term) sigma) body :=
      substituteFormulaComposition _ _ body
    _ = substituteFormula
        (composeSubstitution (liftSubstitution sort sigma)
          (instantiateSubstitution sort (substitute sigma term))) body := by
      rw [substitutionInstantiateComposition]
    _ = substituteFormula (instantiateSubstitution sort (substitute sigma term))
        (substituteFormula (liftSubstitution sort sigma) body) :=
      (substituteFormulaComposition _ _ body).symm

abbrev Context (S : Signature) (N : List (Ty S.arity)) (G : List (Ty S.arity)) := List (Formula S N G)
abbrev FormulaContext := Context

def weakenFormula {context : List (Ty S.arity)} (sort : (Ty S.arity)) (A : Formula S N context) :
    Formula S N (sort :: context) :=
  substituteFormula (weakeningSubstitution sort) A

def weakenContext {context : List (Ty S.arity)} (sort : (Ty S.arity)) (Gamma : Context S N context) :
    Context S N (sort :: context) := Gamma.map (weakenFormula sort)

theorem instantiateWeakenFormula {context : List (Ty S.arity)} (sort : (Ty S.arity))
    (term : Term S context sort) (body : Formula S N context) :
    substituteFormula (instantiateSubstitution sort term) (weakenFormula sort body) = body := by
  unfold weakenFormula
  rw [substituteFormulaComposition]
  have hcomp : (composeSubstitution (weakeningSubstitution sort)
      (instantiateSubstitution sort term) : Substitution S context context) =
      (identitySubstitution context : Substitution S context context) := rfl
  rw [hcomp, substituteFormulaIdentity]

def Reusable {G} (Gamma : Context S N G) : Prop :=
  forall A, List.Mem A Gamma -> Exists fun B => A = Formula.bang B


end Lucifer.HigherOrder.Nominal.Inductive.Positive
