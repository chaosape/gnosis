import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedBody

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

/-- The head is declared after the tail. It may capture every outer predicate
    and every earlier local declaration, as well as its own recursive slot. -/
inductive Chain (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) : List (List (Ty S.arity)) -> Type where
  | nil : Chain S N P []
  | cons {Q K} (tail : Chain S N P Q) (body : Kernel.Predicate.Definition S N (P ++ Q) K K)
      (checked : NestedRoot.acceptedBody body = true) : Chain S N P (K :: Q)

def cons {A : Type} {K : A} {Q : List A} {X : A -> Sort _} (head : X K)
    (tail : {J : A} -> Slot Q J -> X J) : {J : A} -> Slot (K :: Q) J -> X J :=
  fun i => match i with | .here => head | .there j => tail j

abbrev Renaming (P Q : List (List (Ty S.arity))) := {K : List (Ty S.arity)} -> Slot P K -> Slot Q K

def reindex {G} (f : Renaming (S := S) P Q) (b : Body S N P G) : Body S N Q G :=
  b.bind (fun i => .recur (f i) (identitySubstitution _))

def tailInjection {K} : Renaming (S := S) (P ++ Q) (P ++ (K :: Q)) :=
  Slots.join (fun i => Slots.left (K :: Q) i) (fun j => Slots.right P (.there j))

def headInjection {K} : Renaming (S := S) ((P ++ Q) ++ [K]) (P ++ (K :: Q)) :=
  Slots.join tailInjection (cons (Q := []) (X := fun J => Slot (P ++ (K :: Q)) J) (Slots.right P .here) (fun j => nomatch j))

def bodies : {Q : List (List (Ty S.arity))} -> Chain S N P Q -> {K : List (Ty S.arity)} -> Slot Q K -> Body S N (P ++ Q) K
  | _, .nil => fun j => nomatch j
  | _, .cons tail b h => cons (reindex headInjection (NestedRoot.lowerBody b h))
      (fun j => reindex tailInjection (bodies tail j))

def joint (c : Chain S N P Q) : Family S N (P ++ Q) :=
  Slots.join (fun i => .recur (Slots.left Q i) (identitySubstitution _)) (bodies c)

/-- Sequential source meaning as actual formulas, at supplied outer formulas.
    Each local least fixed point uses the already interpreted earlier locals. -/
def formulas : {Q : List (List (Ty S.arity))} -> Chain S N P Q -> Assignment S N P -> Assignment S N Q
  | _, .nil, _ => fun j => nomatch j
  | _, .cons tail b _, rho => cons (Template.instantiate (Slots.join rho (formulas tail rho)) (.mu b (identitySubstitution _)))
      (formulas tail rho)

theorem reindexFill {G} (f : Renaming (S := S) P Q) (b : Body S N P G) (rho : Assignment S N Q) :
    (reindex f b).fill rho = b.fill (fun i => rho (f i)) := by
  rw [reindex, Body.fillBind]
  congr 1
  funext K i
  exact substituteFormulaIdentity (rho (f i))

theorem tailAssignment {K} (rho : Assignment S N P) (eta : Assignment S N (K :: Q)) :
    @Eq (Assignment S N (P ++ Q)) (fun i => Slots.join rho eta (tailInjection i))
      (Slots.join rho (fun j => eta (.there j))) := by
  funext J i
  apply Slots.cases (X := fun i => Slots.join rho eta (tailInjection i) = Slots.join rho (fun j => eta (.there j)) i) _ _ i
  . intro L j
    simp only [tailInjection, Slots.joinLeft]
  . intro L j
    simp only [tailInjection, Slots.joinRight]

theorem headAssignment {K} (rho : Assignment S N P) (eta : Assignment S N (K :: Q)) :
    @Eq (Assignment S N ((P ++ Q) ++ [K])) (fun i => Slots.join rho eta (headInjection i))
      (Slots.join (Slots.join rho (fun j => eta (.there j))) (Single.singleAssignment (eta .here))) := by
  funext J i
  apply Slots.cases (X := fun i => Slots.join rho eta (headInjection i) =
    Slots.join (Slots.join rho (fun j => eta (.there j))) (Single.singleAssignment (eta .here)) i) _ _ i
  . intro L j
    simp only [headInjection, Slots.joinLeft]
    exact congrFun (congrFun (tailAssignment rho eta) L) j
  . intro L j
    cases j with
    | here => simp only [headInjection, Slots.joinRight, cons]; rfl
    | there j => nomatch j

theorem headFill {K} (tail : Chain S N P Q) (b : Kernel.Predicate.Definition S N (P ++ Q) K K)
    (h : NestedRoot.acceptedBody b = true) (rho : Assignment S N P) (eta : Assignment S N (K :: Q)) :
    (bodies (.cons tail b h) .here).fill (Slots.join rho eta) =
      (Template.instantiateBody (Slots.join rho (fun j => eta (.there j))) b).fill (Single.singleAssignment (eta .here)) := by
  change (reindex headInjection (NestedRoot.lowerBody b h)).fill _ = _
  rw [reindexFill, headAssignment, NestedRoot.lowerBodyFill]

theorem tailFill {K J} (tail : Chain S N P Q) (b : Kernel.Predicate.Definition S N (P ++ Q) K K)
    (h : NestedRoot.acceptedBody b = true) (rho : Assignment S N P) (eta : Assignment S N (K :: Q)) (j : Slot Q J) :
    (bodies (.cons tail b h) (.there j)).fill (Slots.join rho eta) =
      (bodies tail j).fill (Slots.join rho (fun j => eta (.there j))) := by
  change (reindex tailInjection (bodies tail j)).fill _ = _
  rw [reindexFill, tailAssignment]

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
