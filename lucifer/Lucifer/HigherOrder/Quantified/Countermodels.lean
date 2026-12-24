import Lucifer.HigherOrder.Quantified.Soundness
import Lucifer.Countermodels

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}

/-- Every signature has a concrete full function-space model. This model
    inhabits types semantically; it adds no constants to the term language. -/
def unitTypes (S : Signature) : TypeModel S.arity where
  base := fun _ => Unit
  constructor := fun _ _ => Unit

def unitValue {S : Signature} : (A : Ty S.arity) -> (unitTypes S).interp A
  | .param i => nomatch i
  | .base _ => ()
  | .con _ _ => ()
  | .arrow _ B => fun _ => unitValue B

def unitTerms (S : Signature) : Model S where
  types := unitTypes S
  constant := fun c inst => unitValue (TypeExpr.subst inst (S.constantType c))

def tokenInterpretation (S : Signature) (p : Ty S.arity) : ResourceInterpretation S p where
  terms := unitTerms S
  resources := Lucifer.tokens.toPartial.asResource
  observe := fun _ => Lucifer.tokens.toPartial.asResource.asAlgebra.val 0

def tokenEnvironment (G : List (Ty S.arity)) : Environment (unitTerms S) G :=
  fun {A} _ => unitValue A

theorem tokenAtom (t : Term S G p) (env : Environment (unitTerms S) G) (r : Nat) :
    interp (tokenInterpretation S p) (atom t) env r <-> r = 1 := Iff.rfl

theorem tokenNoDiscard (A : Formula S p G) (env : Environment (unitTerms S) G)
    (hA : forall (r : Nat), interp (tokenInterpretation S p) A env r <-> r = 1) :
    Not (Valid [A] .one) := by
  intro valid
  have input := (hA 1).mpr rfl
  have output := valid (tokenInterpretation S p) env (1 : Nat)
  rw [interpContextSingleton (tokenInterpretation S p) A env] at output
  exact Nat.one_ne_zero (output input)

theorem tokenNoDuplication (A : Formula S p G) (env : Environment (unitTerms S) G)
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

theorem noDiscard (t : Term S G p) : Not (Provable [atom t] .one) :=
  fun d => tokenNoDiscard (atom t) (tokenEnvironment G) (tokenAtom t _) (resourceSoundness d)

theorem noDuplication (t : Term S G p) : Not (Provable [atom t] (.tensor (atom t) (atom t))) :=
  fun d => tokenNoDuplication (atom t) (tokenEnvironment G) (tokenAtom t _) (resourceSoundness d)

theorem noPromotion (t : Term S G p) : Not (Provable [atom t] (.bang (atom t))) := by
  intro d
  have h := resourceSoundness d (tokenInterpretation S p) (tokenEnvironment G) (1 : Nat)
  rw [interpContextSingleton (tokenInterpretation S p) (atom t) (tokenEnvironment G)] at h
  exact Nat.one_ne_zero ((tokenInterpretation S p).resources.bangPersistent _ |>.drop (h rfl))

theorem consistency (t : Term S G p) : Not (Provable [] (atom t)) := by
  intro d
  exact Nat.zero_ne_one (resourceSoundness d (tokenInterpretation S p) (tokenEnvironment G) (0 : Nat) rfl)

theorem zeroConsistency : Not (Provable (S := S) (p := p) (G := G) [] .zero) := by
  intro d
  exact resourceSoundness d (tokenInterpretation S p) (tokenEnvironment G) (0 : Nat) rfl

/-- Quantifying ordinary term variables does not make an atomic resource reusable. -/
theorem tokenUniversal (r : Nat) :
    interp (tokenInterpretation S p) (.all p (atom (.var .here))) (tokenEnvironment G) r <-> r = 1 := by
  constructor
  . intro h
    exact h (unitValue p)
  . intro h v
    exact h

theorem tokenExistential (r : Nat) :
    interp (tokenInterpretation S p) (.ex p (atom (.var .here))) (tokenEnvironment G) r <-> r = 1 := by
  constructor
  . intro h
    let .intro v hv := h
    exact hv
  . intro h
    exact .intro (unitValue p) h

theorem universalNoDuplication :
    Not (Provable (S := S) (p := p) (G := G) [.all p (atom (.var .here))]
      (.tensor (.all p (atom (.var .here))) (.all p (atom (.var .here))))) :=
  fun d => tokenNoDuplication _ (tokenEnvironment G) tokenUniversal (resourceSoundness d)

theorem existentialNoDiscard :
    Not (Provable (S := S) (p := p) (G := G) [.ex p (atom (.var .here))] .one) :=
  fun d => tokenNoDiscard _ (tokenEnvironment G) tokenExistential (resourceSoundness d)

end Lucifer.HigherOrder.Quantified
