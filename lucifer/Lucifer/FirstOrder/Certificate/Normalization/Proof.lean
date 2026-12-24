import Lucifer.FirstOrder.Derivation

namespace Lucifer.FirstOrder.Certificate.Normalization

/-- Executable evidence mirrors the object rules, including variable scopes. -/
inductive Proof (m : Mode) : {G : List Ty} -> Context G -> Formula G -> Type where
  | id {G : List Ty} {A : Formula G} : Proof m [A] A
  | exchange {G : List Ty} {Gamma Delta : Context G} {C : Formula G} :
      Gamma.Perm Delta -> Proof m Gamma C -> Proof m Delta C
  | oneR {G : List Ty} : Proof m (G := G) ([] : Context G) Formula.one
  | oneL {G : List Ty} {Gamma : Context G} {C : Formula G} :
      Proof m Gamma C -> Proof m (Formula.one :: Gamma) C
  | tensorR {G : List Ty} {Gamma Delta : Context G} {A B : Formula G} :
      Proof m Gamma A -> Proof m Delta B -> Proof m (Gamma ++ Delta) (Formula.tensor A B)
  | tensorL {G : List Ty} {Gamma : Context G} {A B C : Formula G} :
      Proof m (A :: B :: Gamma) C -> Proof m (Formula.tensor A B :: Gamma) C
  | lolliR {G : List Ty} {Gamma : Context G} {A B : Formula G} :
      Proof m (A :: Gamma) B -> Proof m Gamma (Formula.lolli A B)
  | lolliL {G : List Ty} {Gamma Delta : Context G} {A B C : Formula G} :
      Proof m Gamma A -> Proof m (B :: Delta) C ->
      Proof m (Formula.lolli A B :: Gamma ++ Delta) C
  | withR {G : List Ty} {Gamma : Context G} {A B : Formula G} :
      Proof m Gamma A -> Proof m Gamma B -> Proof m Gamma (Formula.conj A B)
  | withL1 {G : List Ty} {Gamma : Context G} {A B C : Formula G} :
      Proof m (A :: Gamma) C -> Proof m (Formula.conj A B :: Gamma) C
  | withL2 {G : List Ty} {Gamma : Context G} {A B C : Formula G} :
      Proof m (B :: Gamma) C -> Proof m (Formula.conj A B :: Gamma) C
  | plusR1 {G : List Ty} {Gamma : Context G} {A B : Formula G} :
      Proof m Gamma A -> Proof m Gamma (Formula.plus A B)
  | plusR2 {G : List Ty} {Gamma : Context G} {A B : Formula G} :
      Proof m Gamma B -> Proof m Gamma (Formula.plus A B)
  | plusL {G : List Ty} {Gamma : Context G} {A B C : Formula G} :
      Proof m (A :: Gamma) C -> Proof m (B :: Gamma) C ->
      Proof m (Formula.plus A B :: Gamma) C
  | topR {G : List Ty} {Gamma : Context G} : Proof m Gamma Formula.top
  | zeroL {G : List Ty} {Gamma : Context G} {C : Formula G} :
      Proof m (Formula.zero :: Gamma) C
  | promote {G : List Ty} {Gamma : Context G} {A : Formula G} :
      Reusable Gamma -> Proof m Gamma A -> Proof m Gamma (Formula.bang A)
  | derelict {G : List Ty} {Gamma : Context G} {A C : Formula G} :
      Proof m (A :: Gamma) C -> Proof m (Formula.bang A :: Gamma) C
  | weaken {G : List Ty} {Gamma : Context G} {A C : Formula G} :
      Proof m Gamma C -> Proof m (Formula.bang A :: Gamma) C
  | contract {G : List Ty} {Gamma : Context G} {A C : Formula G} :
      Proof m (Formula.bang A :: Formula.bang A :: Gamma) C ->
      Proof m (Formula.bang A :: Gamma) C
  | allR {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)} :
      Proof m (weakenContext s Gamma) A -> Proof m Gamma (Formula.all s A)
  | allL {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)}
      {t : Term G s} {C : Formula G} :
      Proof m (instantiate s t A :: Gamma) C -> Proof m (Formula.all s A :: Gamma) C
  | exR {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)} {t : Term G s} :
      Proof m Gamma (instantiate s t A) -> Proof m Gamma (Formula.ex s A)
  | exL {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)} {C : Formula G} :
      Proof m (instantiate s (freshTerm s) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C) -> Proof m (Formula.ex s A :: Gamma) C
  | cut {G : List Ty} {Gamma Delta : Context G} {A C : Formula G} :
      m = .full -> Proof m Gamma A -> Proof m (A :: Delta) C -> Proof m (Gamma ++ Delta) C

abbrev Full {G : List Ty} := Proof .full (G := G)
abbrev Free {G : List Ty} := Proof .free (G := G)

/-- Erasing executable evidence yields the independently defined object judgment. -/
theorem Proof.derivation {m H} {G : Context H} {A : Formula H} (p : Proof m G A) : FirstOrder.Derives m G A := by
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
  | allR _ ih => exact .allR ih
  | allL _ ih => exact .allL ih
  | exR _ ih => exact .exR ih
  | exL _ ih => exact .exL ih
  | cut h _ _ ih jh => exact .cut h ih jh

end Lucifer.FirstOrder.Certificate.Normalization
