import Lucifer.Derivation

namespace Lucifer.Certificate.Normalization
open Formula

/-- Executable proof evidence with the same indices and rules as Derives.
    Side conditions remain proofs in Prop; branching structure lives in Type. -/
inductive Proof (m : Mode) : Context -> Formula -> Type where
  | id {A} : Proof m [A] A
  | exchange {G D C} : G.Perm D -> Proof m G C -> Proof m D C
  | oneR : Proof m [] one
  | oneL {G C} : Proof m G C -> Proof m (one :: G) C
  | tensorR {G D A B} :
      Proof m G A -> Proof m D B -> Proof m (G ++ D) (A ** B)
  | tensorL {G A B C} :
      Proof m (A :: B :: G) C -> Proof m ((A ** B) :: G) C
  | lolliR {G A B} :
      Proof m (A :: G) B -> Proof m G (A -o B)
  | lolliL {G D A B C} :
      Proof m G A -> Proof m (B :: D) C -> Proof m ((A -o B) :: (G ++ D)) C
  -- The alternatives of withR and plusL share the same linear context.
  | withR {G A B} :
      Proof m G A -> Proof m G B -> Proof m G (A & B)
  | withL1 {G A B C} : Proof m (A :: G) C -> Proof m ((A & B) :: G) C
  | withL2 {G A B C} : Proof m (B :: G) C -> Proof m ((A & B) :: G) C
  | plusR1 {G A B} : Proof m G A -> Proof m G (A + B)
  | plusR2 {G A B} : Proof m G B -> Proof m G (A + B)
  | plusL {G A B C} :
      Proof m (A :: G) C -> Proof m (B :: G) C -> Proof m ((A + B) :: G) C
  | topR {G} : Proof m G top
  | zeroL {G C} : Proof m (zero :: G) C
  | promote {G A} : Reusable G -> Proof m G A -> Proof m G (!A)
  | derelict {G A C} : Proof m (A :: G) C -> Proof m ((!A) :: G) C
  | weaken {G A C} : Proof m G C -> Proof m ((!A) :: G) C
  | contract {G A C} : Proof m ((!A) :: (!A) :: G) C -> Proof m ((!A) :: G) C
  | cut {G D A C} : m = .full ->
      Proof m G A -> Proof m (A :: D) C -> Proof m (G ++ D) C

abbrev Full := Proof .full
abbrev Free := Proof .free

/-- Erasing executable evidence yields the independently defined object judgment. -/
theorem Proof.derivation {m G A} (p : Proof m G A) : Lucifer.Derives m G A := by
  induction p with
  | id => exact .id
  | exchange p _ ih => exact .exchange p ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => exact .tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => exact .lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote h _ ih => exact .promote h ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | cut h _ _ ih jh => exact .cut h ih jh

end Lucifer.Certificate.Normalization
