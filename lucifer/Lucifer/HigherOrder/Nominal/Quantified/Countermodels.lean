import Lucifer.HigherOrder.Nominal.Quantified.Soundness
import Lucifer.HigherOrder.Nominal.NameModel
import Lucifer.Countermodels

namespace Lucifer.HigherOrder.Nominal.Quantified
open Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}

def tokenInterpretation (S : Signature) (p : Ty S.arity) : ResourceInterpretation S p where
  terms := nameTerms S 0
  resources := Lucifer.tokens.toPartial.asResource
  observe := fun _ => Lucifer.tokens.toPartial.asResource.asAlgebra.val 0

def tokenEnvironment (G : List (Ty S.arity)) : Environment (nameTerms S 0) G :=
  nameEnvironment S 0 G

theorem tokenAtom (t : Term S G p) (env : Environment (nameTerms S 0) G) (r : Nat) :
    interp (tokenInterpretation S p) (Lucifer.HigherOrder.Quantified.atom t) env r <-> r = 1 := Iff.rfl

theorem tokenNoDiscard (A : Lucifer.HigherOrder.Quantified.Formula S p G) (env : Environment (nameTerms S 0) G)
    (hA : forall (r : Nat), interp (tokenInterpretation S p) A env r <-> r = 1) :
    Not (Valid [A] .one) := by
  intro valid
  have input := (hA 1).mpr rfl
  have output := valid (tokenInterpretation S p) env (1 : Nat)
  rw [interpContextSingleton (tokenInterpretation S p) A env] at output
  exact Nat.one_ne_zero (output input)

theorem tokenNoDuplication (A : Lucifer.HigherOrder.Quantified.Formula S p G) (env : Environment (nameTerms S 0) G)
    (hA : forall (r : Nat), interp (tokenInterpretation S p) A env r <-> r = 1) :
    Not (Valid [A] (.tensor A A)) := by
  intro valid
  have output := valid (tokenInterpretation S p) env (1 : Nat)
  rw [interpContextSingleton (tokenInterpretation S p) A env] at output
  let .intro x (.intro y (.intro total (.intro hx hy))) := output ((hA 1).mpr rfl)
  have hx := (hA x).mp hx
  have hy := (hA y).mp hy
  change (1 : Nat) = Nat.add x y at total
  rw [hx, hy] at total
  contradiction

theorem noDiscard (t : Term S G p) : Not (Lucifer.HigherOrder.Quantified.Provable [Lucifer.HigherOrder.Quantified.atom t] .one) :=
  fun d => tokenNoDiscard (Lucifer.HigherOrder.Quantified.atom t) (tokenEnvironment G) (tokenAtom t _) (resourceSoundness d)

theorem noDuplication (t : Term S G p) : Not (Lucifer.HigherOrder.Quantified.Provable [Lucifer.HigherOrder.Quantified.atom t] (.tensor (Lucifer.HigherOrder.Quantified.atom t) (Lucifer.HigherOrder.Quantified.atom t))) :=
  fun d => tokenNoDuplication (Lucifer.HigherOrder.Quantified.atom t) (tokenEnvironment G) (tokenAtom t _) (resourceSoundness d)

theorem noPromotion (t : Term S G p) : Not (Lucifer.HigherOrder.Quantified.Provable [Lucifer.HigherOrder.Quantified.atom t] (.bang (Lucifer.HigherOrder.Quantified.atom t))) := by
  intro d
  have h := resourceSoundness d (tokenInterpretation S p) (tokenEnvironment G) (1 : Nat)
  rw [interpContextSingleton (tokenInterpretation S p) (Lucifer.HigherOrder.Quantified.atom t) (tokenEnvironment G)] at h
  exact Nat.one_ne_zero ((tokenInterpretation S p).resources.bangPersistent _ |>.drop (h rfl))

theorem consistency (t : Term S G p) : Not (Lucifer.HigherOrder.Quantified.Provable [] (Lucifer.HigherOrder.Quantified.atom t)) := by
  intro d
  exact Nat.zero_ne_one (resourceSoundness d (tokenInterpretation S p) (tokenEnvironment G) (0 : Nat) rfl)

theorem zeroConsistency : Not (Lucifer.HigherOrder.Quantified.Provable (S := S) (p := p) (G := G) [] .zero) := by
  intro d
  exact resourceSoundness d (tokenInterpretation S p) (tokenEnvironment G) (0 : Nat) rfl

/-- Quantifying ordinary term variables does not make an atomic resource reusable. -/
theorem tokenUniversal (r : Nat) :
    interp (tokenInterpretation S p) (.all p (Lucifer.HigherOrder.Quantified.atom (.var .here))) (tokenEnvironment G) r <-> r = 1 := by
  constructor
  . intro h
    exact h (nameValue (S := S) 0 p)
  . intro h v
    exact h

theorem tokenExistential (r : Nat) :
    interp (tokenInterpretation S p) (.ex p (Lucifer.HigherOrder.Quantified.atom (.var .here))) (tokenEnvironment G) r <-> r = 1 := by
  constructor
  . intro h
    let .intro v hv := h
    exact hv
  . intro h
    exact .intro (nameValue (S := S) 0 p) h

theorem universalNoDuplication :
    Not (Lucifer.HigherOrder.Quantified.Provable (S := S) (p := p) (G := G) [.all p (Lucifer.HigherOrder.Quantified.atom (.var .here))]
      (.tensor (.all p (Lucifer.HigherOrder.Quantified.atom (.var .here))) (.all p (Lucifer.HigherOrder.Quantified.atom (.var .here))))) :=
  fun d => tokenNoDuplication _ (tokenEnvironment G) tokenUniversal (resourceSoundness d)

theorem existentialNoDiscard :
    Not (Lucifer.HigherOrder.Quantified.Provable (S := S) (p := p) (G := G) [.ex p (Lucifer.HigherOrder.Quantified.atom (.var .here))] .one) :=
  fun d => tokenNoDiscard _ (tokenEnvironment G) tokenExistential (resourceSoundness d)

end Lucifer.HigherOrder.Nominal.Quantified
