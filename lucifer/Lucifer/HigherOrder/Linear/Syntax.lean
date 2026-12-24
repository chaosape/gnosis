import Lucifer.HigherOrder.Conversion
import Lucifer.Labelled.Transport

namespace Lucifer.HigherOrder.Linear

/-- Atomic terms are identified by the explicit beta/eta conversion rules.
    This quotient is syntax, not semantic equality or a proof-search oracle. -/
def termSetoid (S : Signature) (G : List (Ty S.arity)) (p : Ty S.arity) : Setoid (Term S G p) where
  r := Convert
  iseqv := {refl := Convert.refl, symm := Convert.symm, trans := Convert.trans}

abbrev Atom (S : Signature) (p : Ty S.arity) (G : List (Ty S.arity)) := Quotient (termSetoid S G p)
abbrev Formula (S : Signature) (p : Ty S.arity) (G : List (Ty S.arity)) := Labelled.Formula (Atom S p G)
abbrev Context (S : Signature) (p : Ty S.arity) (G : List (Ty S.arity)) := List (Formula S p G)
abbrev Derives {S p G} := Labelled.Derives (Atom := Atom S p G)

def atom {S G p} (t : Term S G p) : Formula S p G := .atom (Quotient.mk _ t)

theorem atom_eq_iff {S G p} (t u : Term S G p) : atom t = atom u <-> Convert t u := by
  constructor
  . intro h
    exact Quotient.exact (Labelled.Formula.atom.inj h)
  . intro h
    exact congrArg Labelled.Formula.atom (Quotient.sound h)

def substituteAtom {S G D p} (sigma : Substitution S G D) : Atom S p G -> Atom S p D :=
  Quotient.lift (fun t => Quotient.mk _ (subst sigma t))
    (fun _ _ h => Quotient.sound (h.substitution sigma))

def substituteFormula {S G D p} (sigma : Substitution S G D) : Formula S p G -> Formula S p D :=
  Labelled.Formula.subst (fun a => .atom (substituteAtom sigma a))

def substituteContext {S G D p} (sigma : Substitution S G D) (V : Context S p G) : Context S p D :=
  V.map (substituteFormula sigma)

theorem substituteAtomIdentity {S G p} (a : Atom S p G) : substituteAtom Term.var a = a := by
  induction a using Quotient.inductionOn with
  | _ t =>
    change Quotient.mk _ (subst Term.var t) = Quotient.mk _ t
    rw [substIdentity]

theorem substituteAtomComposition {S G D E p} (sigma : Substitution S G D) (tau : Substitution S D E)
    (a : Atom S p G) : substituteAtom tau (substituteAtom sigma a) =
      substituteAtom (fun v => subst tau (sigma v)) a := by
  induction a using Quotient.inductionOn with
  | _ t =>
    change Quotient.mk _ (subst tau (subst sigma t)) = Quotient.mk _ (subst (fun v => subst tau (sigma v)) t)
    rw [substComposition]

theorem substituteFormulaIdentity {S G p} (A : Formula S p G) : substituteFormula Term.var A = A := by
  unfold substituteFormula
  have same : (fun a : Atom S p G => Labelled.Formula.atom (substituteAtom Term.var a)) =
      Labelled.Formula.atom := funext (fun a => congrArg Labelled.Formula.atom (substituteAtomIdentity a))
  rw [same, Labelled.Formula.substIdentity]

theorem substituteFormulaComposition {S G D E p} (sigma : Substitution S G D) (tau : Substitution S D E)
    (A : Formula S p G) : substituteFormula tau (substituteFormula sigma A) =
      substituteFormula (fun v => subst tau (sigma v)) A := by
  unfold substituteFormula
  rw [Labelled.Formula.substComposition]
  congr 1
  funext a
  exact congrArg Labelled.Formula.atom (substituteAtomComposition sigma tau a)

theorem substituteDerivation {S G D p m} {V : Context S p G} {A}
    (proof : Derives m V A) (sigma : Substitution S G D) :
    Derives m (substituteContext sigma V) (substituteFormula sigma A) :=
  proof.subst (fun a => .atom (substituteAtom sigma a))

/-- Congruent substitutions act identically on every resource formula. -/
theorem substituteFormulaCongruence {S G D p} (A : Formula S p G) (sigma tau : Substitution S G D)
    (h : forall {B} (v : Var G B), Convert (sigma v) (tau v)) :
    substituteFormula sigma A = substituteFormula tau A := by
  unfold substituteFormula
  congr 1
  funext a
  induction a using Quotient.inductionOn with
  | _ t => exact congrArg Labelled.Formula.atom (Quotient.sound (substCongruence t sigma tau h))

end Lucifer.HigherOrder.Linear
