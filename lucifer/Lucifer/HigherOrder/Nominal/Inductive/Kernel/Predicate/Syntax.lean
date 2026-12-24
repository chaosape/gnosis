import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Body

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- A predicate variable carries its entire typed argument context. -/
inductive Slot {A : Type} : List A -> A -> Type where
  | here {a p} : Slot (a :: p) a
  | there {a b p} : Slot p a -> Slot (b :: p) a

/- Predicate variables are syntactic slots, not Lean functions. Fixed leaves
    permit every checked kernel formula, including inductive invariants. -/
mutual
  inductive Template (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :
      List (Ty S.arity) -> Type where
    | hole {K G} (slot : Slot P K) (args : Substitution S K G) : Template S N P G
    | fixed {G} (a : Formula S N G) : Template S N P G
    | tensor {G} (a b : Template S N P G) : Template S N P G
    | lolli {G} (a b : Template S N P G) : Template S N P G
    | conj {G} (a b : Template S N P G) : Template S N P G
    | plus {G} (a b : Template S N P G) : Template S N P G
    | bang {G} (a : Template S N P G) : Template S N P G
    | all {G} (s : Ty S.arity) (a : Template S N P (s :: G)) : Template S N P G
    | ex {G} (s : Ty S.arity) (a : Template S N P (s :: G)) : Template S N P G
    | nabla {G} (s : Ty S.arity) (allowed : List.Mem s N) (a : Template S N P (s :: G)) : Template S N P G
    | mu {K G} (b : Definition S N P K K) (args : Substitution S K G) : Template S N P G
  inductive Definition (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :
      List (Ty S.arity) -> List (Ty S.arity) -> Type where
    | recur {K G} (args : Substitution S K G) : Definition S N P K G
    | fixed {K G} (a : Template S N P G) : Definition S N P K G
    | tensor {K G} (a b : Definition S N P K G) : Definition S N P K G
    | lolli {K G} (a : Template S N P G) (b : Definition S N P K G) : Definition S N P K G
    | conj {K G} (a b : Definition S N P K G) : Definition S N P K G
    | plus {K G} (a b : Definition S N P K G) : Definition S N P K G
    | bang {K G} (a : Definition S N P K G) : Definition S N P K G
    | all {K G} (s : Ty S.arity) (a : Definition S N P K (s :: G)) : Definition S N P K G
    | ex {K G} (s : Ty S.arity) (a : Definition S N P K (s :: G)) : Definition S N P K G
    | nabla {K G} (s : Ty S.arity) (allowed : List.Mem s N) (a : Definition S N P K (s :: G)) : Definition S N P K G
end

abbrev Assignment (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Formula S N K

variable {P : List (List (Ty S.arity))}

mutual
  def Template.instantiate (rho : Assignment S N P) {G} (a : Template S N P G) : Formula S N G :=
    match a with
    | .hole i args => substituteFormula args (rho i)
    | .fixed a => a
    | .tensor a b => .tensor (a.instantiate rho) (b.instantiate rho)
    | .lolli a b => .lolli (a.instantiate rho) (b.instantiate rho)
    | .conj a b => .conj (a.instantiate rho) (b.instantiate rho)
    | .plus a b => .plus (a.instantiate rho) (b.instantiate rho)
    | .bang a => .bang (a.instantiate rho)
    | .all s a => .all s (a.instantiate rho)
    | .ex s a => .ex s (a.instantiate rho)
    | .nabla s allowed a => .nabla s allowed (a.instantiate rho)
    | .mu b args => .mu (b.instantiate rho) args
  def Definition.instantiate (rho : Assignment S N P) {K G} (b : Definition S N P K G) : Body S N K G :=
    match b with
    | .recur args => .recur args
    | .fixed a => .fixed (a.instantiate rho)
    | .tensor a b => .tensor (a.instantiate rho) (b.instantiate rho)
    | .lolli a b => .lolli (a.instantiate rho) (b.instantiate rho)
    | .conj a b => .conj (a.instantiate rho) (b.instantiate rho)
    | .plus a b => .plus (a.instantiate rho) (b.instantiate rho)
    | .bang a => .bang (a.instantiate rho)
    | .all s a => .all s (a.instantiate rho)
    | .ex s a => .ex s (a.instantiate rho)
    | .nabla s allowed a => .nabla s allowed (a.instantiate rho)
end

def Template.substitute {G H} (sigma : Substitution S G H) (a : Template S N P G) : Template S N P H :=
  match a with
  | .hole i args => .hole i (composeSubstitution args sigma)
  | .fixed a => .fixed (substituteFormula sigma a)
  | .tensor a b => .tensor (a.substitute sigma) (b.substitute sigma)
  | .lolli a b => .lolli (a.substitute sigma) (b.substitute sigma)
  | .conj a b => .conj (a.substitute sigma) (b.substitute sigma)
  | .plus a b => .plus (a.substitute sigma) (b.substitute sigma)
  | .bang a => .bang (a.substitute sigma)
  | .all s a => .all s (a.substitute (liftSubstitution s sigma))
  | .ex s a => .ex s (a.substitute (liftSubstitution s sigma))
  | .nabla s allowed a => .nabla s allowed (a.substitute (liftSubstitution s sigma))
  | .mu b args => .mu b (composeSubstitution args sigma)

def Definition.substitute {K G H} (sigma : Substitution S G H) (b : Definition S N P K G) : Definition S N P K H :=
  match b with
  | .recur args => .recur (composeSubstitution args sigma)
  | .fixed a => .fixed (a.substitute sigma)
  | .tensor a b => .tensor (a.substitute sigma) (b.substitute sigma)
  | .lolli a b => .lolli (a.substitute sigma) (b.substitute sigma)
  | .conj a b => .conj (a.substitute sigma) (b.substitute sigma)
  | .plus a b => .plus (a.substitute sigma) (b.substitute sigma)
  | .bang a => .bang (a.substitute sigma)
  | .all s a => .all s (a.substitute (liftSubstitution s sigma))
  | .ex s a => .ex s (a.substitute (liftSubstitution s sigma))
  | .nabla s allowed a => .nabla s allowed (a.substitute (liftSubstitution s sigma))

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
