import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Body

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested
open Kernel.Predicate (Slot)

/- Typed injections and elimination for concatenated predicate signatures.
    Duplicate arities remain distinct slots. -/
namespace Slots
variable {A : Type} {P Q : List A} {K : A}

def left (Q : List A) : {P : List A} -> {K : A} -> Slot P K -> Slot (P ++ Q) K
  | _, _, .here => .here
  | _, _, .there i => .there (left Q i)

def right (P : List A) (i : Slot Q K) : Slot (P ++ Q) K :=
  match P with
  | [] => i
  | _ :: P => .there (right P i)

def join {X : A -> Sort _} : {P : List A} ->
    ({K : A} -> Slot P K -> X K) ->
    ({K : A} -> Slot Q K -> X K) -> {K : A} -> Slot (P ++ Q) K -> X K
  | [], _, q, _, i => q i
  | _ :: _, p, _, _, .here => p .here
  | _ :: _, p, q, _, .there j => join (fun k => p (.there k)) q j

theorem joinLeft {X : A -> Sort _} (p : {K : A} -> Slot P K -> X K)
    (q : {K : A} -> Slot Q K -> X K) (i : Slot P K) :
    join p q (left Q i) = p i := by
  induction i with
  | here => rfl
  | there i ih => exact ih (fun k => p (.there k))

theorem joinRight {X : A -> Sort _} (p : {K : A} -> Slot P K -> X K)
    (q : {K : A} -> Slot Q K -> X K) (i : Slot Q K) :
    join p q (right P i) = q i := by
  induction P with
  | nil => rfl
  | cons _ P ih => exact ih (fun k => p (.there k))

theorem joinEta {X : A -> Sort _} (r : {K : A} -> Slot (P ++ Q) K -> X K) :
    @Eq ({K : A} -> Slot (P ++ Q) K -> X K)
      (join (fun i => r (left Q i)) (fun j => r (right P j))) r := by
  induction P with
  | nil => rfl
  | cons _ P ih =>
    funext K i
    cases i with
    | here => rfl
    | there j => exact congrFun (congrFun (ih (fun k => r (.there k))) K) j

theorem joinMap {X Y : A -> Sort _} (f : {K : A} -> X K -> Y K)
    (p : {K : A} -> Slot P K -> X K) (q : {K : A} -> Slot Q K -> X K) :
    @Eq ({K : A} -> Slot (P ++ Q) K -> Y K)
      (fun i => f (join p q i)) (join (fun i => f (p i)) (fun j => f (q j))) := by
  induction P with
  | nil => rfl
  | cons _ P ih =>
    funext K i
    cases i with
    | here => rfl
    | there j => exact congrFun (congrFun (ih (fun k => p (.there k))) K) j

/-- Dependent case analysis covers every coordinate, not just a selected goal. -/
theorem cases {X : {K : A} -> Slot (P ++ Q) K -> Prop}
    (p : forall {K} (i : Slot P K), X (left Q i))
    (q : forall {K} (j : Slot Q K), X (right P j)) :
    forall {K} (k : Slot (P ++ Q) K), X k := by
  induction P with
  | nil => exact q
  | cons _ P ih =>
    intro K k
    cases k with
    | here => exact p .here
    | there j => exact ih (X := fun k => X (.there k)) (fun i => p (.there i)) (fun k => q k) j

end Slots
end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested
