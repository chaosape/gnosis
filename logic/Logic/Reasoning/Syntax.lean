import Init

/-! Sorted symbols and variables for the intuitionistic reasoning logic R.

The reasoning logic has its own syntax and does not import the specification
logic. A signature keeps symbol identity separate from the argument and result
sorts. A variable scope lists the newest declaration first. -/

namespace Logic.Reasoning

/-- A many-sorted signature. Symbol identities are explicit and injective,
so two symbols of the same sort have different identities. -/
structure Signature (S : Type) where
  Function : Type
  Relation : Type
  functionId : Function -> Nat
  relationId : Relation -> Nat
  functionArguments : Function -> List S
  functionResult : Function -> S
  relationArguments : Relation -> List S
  functionId_injective :
    forall {f g : Function}, functionId f = functionId g -> f = g
  relationId_injective :
    forall {p q : Relation}, relationId p = relationId q -> p = q

/-- A variable in an ordered scope. The head is the newest declaration.
The tail constructor embeds a variable while moving under a newer one. -/
inductive Var {S : Type} : List S -> S -> Type where
  | head {V : List S} (s : S) : Var (s :: V) s
  | tail (t : S) {V : List S} {s : S} : Var V s -> Var (t :: V) s

namespace Var

variable {S : Type}

/-- The identity variable map for one scope. -/
def identity {V : List S} {s : S} (x : Var V s) : Var V s := x

/-- Embed a variable under a newer declaration of sort `extra`. -/
def weaken (extra : S) {V : List S} {s : S} (x : Var V s) :
    Var (extra :: V) s :=
  .tail extra x

theorem identity_apply {V : List S} {s : S} (x : Var V s) :
    identity x = x := rfl

theorem tail_injective (t : S) {V : List S} {s : S}
    {x y : Var V s} (h : Var.tail t x = Var.tail t y) : x = y := by
  injection h

/-- Weakening is injective on each scope and sort. -/
theorem weaken_injective (extra : S) {V : List S} {s : S}
    {x y : Var V s} (h : weaken extra x = weaken extra y) : x = y :=
  tail_injective extra h

/-- Weakening cannot produce the new head variable. This statement also
covers equal sorts because both sides then inhabit `Var (s :: V) s`. -/
theorem weaken_ne_head {V : List S} {s : S}
    (x : Var V s) : (Var.tail s x = Var.head (V := V) s) -> False := by
  intro h
  cases h

/-- No variable inhabits the empty scope. -/
theorem empty (s : S) (x : Var [] s) : False := by
  cases x

theorem head_ne_tail {V : List S} {s : S} (x : Var V s) :
    (Var.head (V := V) s = Var.tail s x) -> False := by
  intro h
  cases h

end Var

/-- Intrinsically typed terms of the reasoning logic. Function symbols have
an argument list indexed by `Fin`, and their identity is independent of that
signature. The empty index set represents a nullary application. -/
inductive Term {S : Type} (signature : Signature S) : List S -> S -> Type where
  | var {V : List S} {sort : S} (x : Var V sort) : Term signature V sort
  | apply {V : List S} (f : signature.Function)
      (arguments : (i : Fin (signature.functionArguments f).length) ->
        Term signature V ((signature.functionArguments f)[i])) :
      Term signature V (signature.functionResult f)

namespace Term

variable {S : Type} {signature : Signature S}

theorem var_injective {V : List S} {sort : S} {x y : Var V sort}
    (h : Term.var (signature := signature) x = Term.var y) : x = y := by
  cases h
  rfl

theorem apply_injective {V : List S} {f : signature.Function}
    {xs ys : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])}
    (h : Term.apply (signature := signature) f xs =
      Term.apply (signature := signature) f ys) : xs = ys := by
  cases h
  rfl

end Term

/-- Intuitionistic reasoning formulas. Equality compares two terms of the same
sort. Quantifiers bind one variable at the head of a sorted scope. -/
inductive Form {S : Type} (signature : Signature S) : List S -> Type where
  | atom {V : List S} (p : signature.Relation)
      (arguments : (i : Fin (signature.relationArguments p).length) ->
        Term signature V ((signature.relationArguments p)[i])) :
      Form signature V
  | eq {V : List S} {sort : S} (left right : Term signature V sort) :
      Form signature V
  | false {V : List S} : Form signature V
  | conj {V : List S} (left right : Form signature V) : Form signature V
  | disj {V : List S} (left right : Form signature V) : Form signature V
  | imp {V : List S} (antecedent consequent : Form signature V) :
      Form signature V
  | all {V : List S} (sort : S) (body : Form signature (sort :: V)) :
      Form signature V
  | ex {V : List S} (sort : S) (body : Form signature (sort :: V)) :
      Form signature V

end Logic.Reasoning
