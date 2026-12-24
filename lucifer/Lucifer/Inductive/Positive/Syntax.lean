import Lucifer.Inductive.Finitary.Syntax

namespace Lucifer.Positive
open FirstOrder (Ty)

/-- Ordinary fields carry typed data. Each recursive field has the type
    currently being declared. Observations are first-order formulas on the
    ordinary fields and the surrounding variables. -/
structure Constructor where
  fields : List Ty
  children : Nat
  observations : Nat

/-- A recursive occurrence names both a strict child and a declared predicate.
    Both indices are checked when the declaration is formed. -/
inductive Body (c : Constructor) (predicates : Nat) where
  | observe (i : Fin c.observations)
  | recur (child : Fin c.children) (which : Fin predicates)
  | one | zero | top
  | tensor (a b : Body c predicates)
  | withBoth (a b : Body c predicates)
  | choice (a b : Body c predicates)

structure Declaration (G : List Ty) where
  constructors : List Constructor
  baseConstructor : Exists fun k : Fin constructors.length => constructors[k].children = 0
  predicates : Nat
  observe (k : Fin constructors.length) (i : Fin constructors[k].observations) :
    FirstOrder.Formula (constructors[k].fields ++ G)
  clause (k : Fin constructors.length) (p : Fin predicates) : Body constructors[k] predicates

/-- Group zero names observations. Each child gets a distinct later group. -/
def branchAtom (c : Constructor) (group : Fin (c.children + 1)) (i : Nat) : Formula :=
  .atom ((c.children + 1) * i + group.val)

def Body.formula {c n} : Body c n -> Formula
  | .observe i => branchAtom c 0 i
  | .recur j p => branchAtom c j.succ p
  | .one => .one
  | .zero => .zero
  | .top => .top
  | .tensor a b => .tensor a.formula b.formula
  | .withBoth a b => .conj a.formula b.formula
  | .choice a b => .plus a.formula b.formula

def observation {G} (d : Declaration G) (k : Fin d.constructors.length) (i : Nat) :
    FirstOrder.Formula (d.constructors[k].fields ++ G) :=
  if h : i < d.constructors[k].observations then d.observe k (.mk i h) else .one

def unfoldAtom {G} (d : Declaration G) (k : Fin d.constructors.length) (i : Nat) : Formula :=
  if h : i < d.predicates then (d.clause k (.mk i h)).formula else .one

def branchPremises (c : Constructor) (slot : Fin (c.children + 1) -> Formula) : Context :=
  (List.finRange (c.children + 1)).map (fun j => Finitary.replace (branchAtom c j) (slot j))

def premises (c : Constructor) (F I : Formula) : Context :=
  (List.finRange (c.children + 1)).map (fun j =>
    Finitary.replace (branchAtom c j) (if j.val = 0 then F else I))

end Lucifer.Positive
