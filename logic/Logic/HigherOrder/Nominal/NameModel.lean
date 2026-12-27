import Logic.HigherOrder.Nominal.Semantics

namespace Logic.HigherOrder.Nominal
open Logic.Nominal.Sets

/-- A nontrivial nominal interpretation for every signature. Base sorts and
    constructor applications have an infinite name carrier; arrows have the
    supported-function carrier. No object-language inhabitant is postulated. -/
def nameTypes (S : Signature) : TypeModel S.arity where
  base := fun _ => Space.names
  constructor := fun _ _ => Space.names

def nameValue {S : Signature} (n : Logic.Nominal.Name) :
    (A : Ty S.arity) -> ((nameTypes S).interp A).Carrier
  | .param i => nomatch i
  | .base _ => n
  | .con _ _ => n
  | .arrow A B => Map.constant ((nameTypes S).interp A) (nameValue n B)

def nameTerms (S : Signature) (n : Logic.Nominal.Name) : Model S where
  types := nameTypes S
  constant := fun c inst => nameValue n (TypeExpr.subst inst (S.constantType c))

def nameEnvironment (S : Signature) (n : Logic.Nominal.Name) (G : List (Ty S.arity)) :
    Environment (nameTerms S n) G := pack (nameTerms S n) (fun {A} _ => nameValue n A)

theorem nameAction (S : Signature) (s : Nat) (p : Permutation) (n : Logic.Nominal.Name) :
    ((nameTypes S).interp (.base s)).action.act p n = p.apply n := rfl

end Logic.HigherOrder.Nominal
