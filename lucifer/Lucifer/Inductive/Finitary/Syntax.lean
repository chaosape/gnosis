import Lucifer.FirstOrder.Term
import Lucifer.Syntax

namespace Lucifer.Finitary

open FirstOrder (Ty)

/-- An atom in an invariant is either constant in the list parameter or
    denotes ListOf P at that parameter. Ordinary free variables have scope G. -/
inductive Entry (G : List Ty) (s : Ty) where
  | fixed (A : FirstOrder.Formula G)
  | listOf (P : FirstOrder.Formula (s :: G))

abbrev Signature (G : List Ty) (s : Ty) := List (Entry G s)

-- Unused indices have the fixed interpretation one.
def entry {G s} (S : Signature G s) (i : Nat) : Entry G s := S[i]?.getD (.fixed .one)

def replace (f : Nat -> Formula) : Formula -> Formula
  | .atom i => f i
  | .one => .one
  | .zero => .zero
  | .top => .top
  | .bang A => .bang (replace f A)
  | .tensor A B => .tensor (replace f A) (replace f B)
  | .lolli A B => .lolli (replace f A) (replace f B)
  | .conj A B => .conj (replace f A) (replace f B)
  | .plus A B => .plus (replace f A) (replace f B)

def interpretFO {G : List Ty} (f : Nat -> FirstOrder.Formula G) : Formula -> FirstOrder.Formula G
  | .atom i => f i
  | .one => .one
  | .zero => .zero
  | .top => .top
  | .bang A => .bang (interpretFO f A)
  | .tensor A B => .tensor (interpretFO f A) (interpretFO f B)
  | .lolli A B => .lolli (interpretFO f A) (interpretFO f B)
  | .conj A B => .conj (interpretFO f A) (interpretFO f B)
  | .plus A B => .plus (interpretFO f A) (interpretFO f B)

def nilAtom {G s} (S : Signature G s) (i : Nat) : FirstOrder.Formula G :=
  match entry S i with
  | .fixed A => A
  | .listOf _ => .one

def headAtom {G s} (S : Signature G s) (i : Nat) : FirstOrder.Formula (s :: G) :=
  match entry S i with
  | .fixed A => FirstOrder.weakenFormula s A
  | .listOf P => P

-- Even and odd indices give disjoint namespaces inside the cons branch.
def tail (i : Nat) : Formula := .atom (2*i)
def head (i : Nat) : Formula := .atom (2*i+1)

def consAtom {G s} (S : Signature G s) (i : Nat) : Formula :=
  match entry S i with
  | .fixed _ => tail i
  | .listOf _ => .tensor (head i) (tail i)

end Lucifer.Finitary
