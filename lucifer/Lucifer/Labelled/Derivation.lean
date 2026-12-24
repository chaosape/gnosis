import Lucifer.Labelled.Syntax
import Lucifer.Derivation

namespace Lucifer.Labelled
open Lucifer.Labelled.Formula

/-- The sequent G |- A. Both calculi share all rules except for the cut premise
    requiring full mode. A principal left occurrence is displayed at the head. -/
inductive Derives {Atom : Type} (m : Mode) : Context Atom -> Formula Atom -> Prop where
  | id {A} : Derives m [A] A
  | exchange {G D C} : G.Perm D -> Derives m G C -> Derives m D C
  | oneR : Derives m [] one
  | oneL {G C} : Derives m G C -> Derives m (one :: G) C
  | tensorR {G D A B} :
      Derives m G A -> Derives m D B -> Derives m (G ++ D) (A ** B)
  | tensorL {G A B C} :
      Derives m (A :: B :: G) C -> Derives m ((A ** B) :: G) C
  | lolliR {G A B} :
      Derives m (A :: G) B -> Derives m G (A -o B)
  | lolliL {G D A B C} :
      Derives m G A -> Derives m (B :: D) C -> Derives m ((A -o B) :: (G ++ D)) C
  -- The alternatives of withR and plusL share the same linear context.
  | withR {G A B} :
      Derives m G A -> Derives m G B -> Derives m G (A & B)
  | withL1 {G A B C} : Derives m (A :: G) C -> Derives m ((A & B) :: G) C
  | withL2 {G A B C} : Derives m (B :: G) C -> Derives m ((A & B) :: G) C
  | plusR1 {G A B} : Derives m G A -> Derives m G (A + B)
  | plusR2 {G A B} : Derives m G B -> Derives m G (A + B)
  | plusL {G A B C} :
      Derives m (A :: G) C -> Derives m (B :: G) C -> Derives m ((A + B) :: G) C
  | topR {G} : Derives m G top
  | zeroL {G C} : Derives m (zero :: G) C
  | promote {G A} : Reusable G -> Derives m G A -> Derives m G (!A)
  | derelict {G A C} : Derives m (A :: G) C -> Derives m ((!A) :: G) C
  | weaken {G A C} : Derives m G C -> Derives m ((!A) :: G) C
  | contract {G A C} : Derives m ((!A) :: (!A) :: G) C -> Derives m ((!A) :: G) C
  | cut {G D A C} : m = .full ->
      Derives m G A -> Derives m (A :: D) C -> Derives m (G ++ D) C

abbrev Provable {Atom} := Derives (Atom := Atom) .full
abbrev CutFree {Atom} := Derives (Atom := Atom) .free

end Lucifer.Labelled
