import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Structural

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate

/-- Construct exchange data directly; no choice from a permutation proof. -/
def Permutation.reflexive {X : Type} : (xs : List X) -> Permutation xs xs
  | [] => .nil
  | a :: xs => .cons a (reflexive xs)

def Permutation.pullFront {X : Type} (a : X) : (xs ys : List X) ->
    Permutation (xs ++ a :: ys) (a :: xs ++ ys)
  | [], ys => reflexive (a :: ys)
  | b :: xs, ys => .trans (.cons b (pullFront a xs ys)) (.swap a b (xs ++ ys))

def Permutation.appendRight {X : Type} {xs ys : List X} (p : Permutation xs ys)
    (zs : List X) : Permutation (xs ++ zs) (ys ++ zs) :=
  match p with
  | .nil => reflexive zs
  | .cons a p => .cons a (p.appendRight zs)
  | .swap a b xs => .swap a b (xs ++ zs)
  | .trans p q => .trans (p.appendRight zs) (q.appendRight zs)

def Permutation.appendComm {X : Type} : (xs ys : List X) -> Permutation (xs ++ ys) (ys ++ xs)
  | [], ys => Eq.ndrec (reflexive ys) (List.append_nil ys).symm
  | a :: xs, ys => .trans (.cons a (appendComm xs ys)) (reverse (pullFront a ys xs))
where
  reverse {xs ys : List X} (p : Permutation xs ys) : Permutation ys xs :=
    match p with
    | .nil => .nil
    | .cons a p => .cons a (reverse p)
    | .swap a b xs => .swap b a xs
    | .trans p q => .trans (reverse q) (reverse p)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
