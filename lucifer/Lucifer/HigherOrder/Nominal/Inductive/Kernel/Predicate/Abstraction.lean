import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Binding

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

/-- Predicate weakening shifts slots, independently of ordinary term binders. -/
def weakening : Replacement S N P (K :: P) := fun i => .hole (.there i) (identitySubstitution _)

def Template.weaken {G} (a : Template S N P G) : Template S N (K :: P) G := a.bind weakening

def extend (a : Template S N Q K) (theta : Replacement S N P Q) : Replacement S N (K :: P) Q :=
  fun i => match i with | .here => a | .there j => theta j

def opening (a : Template S N P K) : Replacement S N (K :: P) P := extend a identity

def lift (theta : Replacement S N P Q) : Replacement S N (K :: P) (K :: Q) :=
  extend (.hole .here (identitySubstitution K)) (fun i => (theta i).weaken)

def extendAssignment (a : Formula S N K) (rho : Assignment S N P) : Assignment S N (K :: P) :=
  fun i => match i with | .here => a | .there j => rho j

theorem Template.openWeaken {G} (a : Template S N P G) (b : Template S N P K) :
    (a.weaken).bind (opening b) = a := by
  rw [weaken, bindComposition]
  have eq : @Eq (Replacement S N P P) (fun i => (weakening i).bind (opening b)) identity := by
    funext J i
    rfl
  rw [eq]
  exact a.bindIdentity

theorem Template.liftOpening {G} (a : Template S N (K :: P) G) (b : Template S N P K)
    (theta : Replacement S N P Q) :
    (a.bind (lift theta)).bind (opening (b.bind theta)) = (a.bind (opening b)).bind theta := by
  rw [bindComposition, bindComposition]
  have eq : @Eq (Replacement S N (K :: P) Q)
      (fun i => (lift theta i).bind (opening (b.bind theta))) (fun i => (opening b i).bind theta) := by
    funext J i
    cases i with
    | here => simp only [lift, extend, bind, opening, substituteIdentity]
    | there i =>
      change ((theta i).weaken).bind (opening (b.bind theta)) = ((Template.hole i (identitySubstitution J)).bind theta)
      rw [openWeaken, bind, substituteIdentity]
  rw [eq]

theorem Template.instantiateOpening {G} (a : Template S N (K :: P) G) (b : Template S N P K)
    (rho : Assignment S N P) :
    (a.bind (opening b)).instantiate rho = a.instantiate (extendAssignment (b.instantiate rho) rho) := by
  rw [instantiateBind]
  congr 1
  funext J i
  cases i with
  | here => rfl
  | there i => exact substituteFormulaIdentity (rho i)

theorem Definition.instantiateOpening {J G} (a : Definition S N (K :: P) J G) (b : Template S N P K)
    (rho : Assignment S N P) :
    (a.bind (opening b)).instantiate rho = a.instantiate (extendAssignment (b.instantiate rho) rho) := by
  rw [instantiateBind]
  congr 1
  funext L i
  cases i with
  | here => rfl
  | there i => exact substituteFormulaIdentity (rho i)

theorem Template.weakenBind {G} (a : Template S N P G) (theta : Replacement S N P Q) :
    (a.weaken (K := K)).bind (lift theta) = (a.bind theta).weaken := by
  rw [weaken, bindComposition, weaken, bindComposition]
  congr 1
  funext J i
  simp only [weakening, bind, lift, extend, substituteIdentity, weaken]

theorem liftIdentity : @Eq (Replacement S N (K :: P) (K :: P)) (lift identity) identity := by
  funext J i
  cases i with
  | here => rfl
  | there i => simp only [lift, extend, identity, Template.weaken, Template.bind, Template.substituteIdentity, weakening]

theorem liftComposition {R} (theta : Replacement S N P Q) (eta : Replacement S N Q R) :
    @Eq (Replacement S N (K :: P) (K :: R)) (fun i => (lift theta i).bind (lift eta))
      (lift (fun i => (theta i).bind eta)) := by
  funext J i
  cases i with
  | here => simp only [lift, extend, Template.bind, Template.substituteIdentity]
  | there i => exact Template.weakenBind (theta i) eta

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
