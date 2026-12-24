import Lucifer.Inductive.General.Syntax
import Lucifer.Derivation

namespace Lucifer.Inductive.General
open Lucifer.Inductive.General.Formula


/-- The sequent G |- A. Both calculi share all rules except for the cut premise
    requiring full mode. A principal left occurrence is displayed at the head. -/
inductive Derives (m : Mode) : Context -> Formula -> Prop where
  | id {A} : Derives m [A] A
  | exchange {G D C} : G.Perm D -> Derives m G C -> Derives m D C
  | oneR : Derives m [] one
  | oneL {G C} : Derives m G C -> Derives m (one :: G) C
  | tensorR {G D A B} :
      Derives m G A -> Derives m D B -> Derives m (G ++ D) (tensor A B)
  | tensorL {G A B C} :
      Derives m (A :: B :: G) C -> Derives m ((tensor A B) :: G) C
  | lolliR {G A B} :
      Derives m (A :: G) B -> Derives m G (lolli A B)
  | lolliL {G D A B C} :
      Derives m G A -> Derives m (B :: D) C -> Derives m ((lolli A B) :: (G ++ D)) C
  -- The alternatives of withR and plusL share the same linear context.
  | withR {G A B} :
      Derives m G A -> Derives m G B -> Derives m G (conj A B)
  | withL1 {G A B C} : Derives m (A :: G) C -> Derives m ((conj A B) :: G) C
  | withL2 {G A B C} : Derives m (B :: G) C -> Derives m ((conj A B) :: G) C
  | plusR1 {G A B} : Derives m G A -> Derives m G (plus A B)
  | plusR2 {G A B} : Derives m G B -> Derives m G (plus A B)
  | plusL {G A B C} :
      Derives m (A :: G) C -> Derives m (B :: G) C -> Derives m ((plus A B) :: G) C
  | topR {G} : Derives m G top
  | zeroL {G C} : Derives m (zero :: G) C
  | promote {G A} : Reusable G -> Derives m G A -> Derives m G (bang A)
  | derelict {G A C} : Derives m (A :: G) C -> Derives m ((bang A) :: G) C
  | weaken {G A C} : Derives m G C -> Derives m ((bang A) :: G) C
  | contract {G A C} : Derives m ((bang A) :: (bang A) :: G) C -> Derives m ((bang A) :: G) C
  -- The invariant is any formula, with no bound on its size or fixed points.
  | muR {G b} : Derives m G (b.fill (mu b)) -> Derives m G (mu b)
  | muL {G b I C} : Derives m [b.fill I] I ->
      Derives m (I :: G) C -> Derives m (mu b :: G) C
  | cut {G D A C} : m = .full ->
      Derives m G A -> Derives m (A :: D) C -> Derives m (G ++ D) C

abbrev Provable := Derives .full
abbrev CutFree := Derives .free

end Lucifer.Inductive.General
