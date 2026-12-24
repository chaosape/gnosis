import Lucifer.HigherOrder.Linear.Syntax

namespace Lucifer.HigherOrder.Quantified

/-- Quantification over simple types, including arrows. Atoms are lambda terms
    modulo explicit beta/eta conversion. Quantifiers can occur under every connective. -/
inductive Formula (S : Signature) (p : Ty S.arity) : List (Ty S.arity) -> Type where
  | atom {G} : Linear.Atom S p G -> Formula S p G
  | one {G} : Formula S p G
  | tensor {G} : Formula S p G -> Formula S p G -> Formula S p G
  | lolli {G} : Formula S p G -> Formula S p G -> Formula S p G
  | conj {G} : Formula S p G -> Formula S p G -> Formula S p G
  | plus {G} : Formula S p G -> Formula S p G -> Formula S p G
  | top {G} : Formula S p G
  | zero {G} : Formula S p G
  | bang {G} : Formula S p G -> Formula S p G
  | all {G} (s : Ty S.arity) : Formula S p (s :: G) -> Formula S p G
  | ex {G} (s : Ty S.arity) : Formula S p (s :: G) -> Formula S p G

variable {S : Signature} {p : Ty S.arity} {G H K : List (Ty S.arity)}

abbrev Context (S : Signature) (p : Ty S.arity) (G : List (Ty S.arity)) := List (Formula S p G)

def atom (t : Term S G p) : Formula S p G := .atom (Quotient.mk _ t)

theorem atom_eq_iff (t u : Term S G p) : atom t = atom u <-> Convert t u := by
  constructor
  . intro h
    exact Quotient.exact (Formula.atom.inj h)
  . intro h
    exact congrArg Formula.atom (Quotient.sound h)

def formulaSize : {G : List (Ty S.arity)} -> Formula S p G -> Nat
  | _, .atom _ | _, .one | _, .top | _, .zero => 1
  | _, .tensor A B | _, .lolli A B | _, .conj A B | _, .plus A B =>
      1 + formulaSize A + formulaSize B
  | _, .bang A | _, .all _ A | _, .ex _ A => 1 + formulaSize A

/-- Only exponential assumptions admit structural weakening and contraction. -/
def Reusable (Gamma : Context S p G) : Prop :=
  forall A, List.Mem A Gamma -> Exists fun B => A = Formula.bang B

end Lucifer.HigherOrder.Quantified
