import Lucifer.FirstOrder.Term
import Lucifer.Nominal.Names

namespace Lucifer.Nominal
open FirstOrder

/-- An arbitrary distinguished name sort, with ordinary variables of every
    first-order sort. Both kinds of declaration occupy a typed term index. -/
inductive History (nameSort : Ty) : List Ty -> Type where
  | empty : History nameSort []
  | ordinary {G} (s : Ty) : History nameSort G -> History nameSort (s :: G)
  | fresh {G} : History nameSort G -> History nameSort (nameSort :: G)

namespace History

/-- The oldest part of the substitution remains accessible under a new
    ordinary declaration; only an actual fresh target declaration can supply
    the image of a source fresh declaration. -/
def assign {G D : List Ty} {s : Ty} (t : Term D s) (sigma : Substitution G D) :
    Substitution (s :: G) D :=
  fun ty => Fin.cases (motive := fun i => (s :: G)[i] = ty -> Term D ty)
    (fun eq => eq.rec t) (fun i h => sigma _ i h)

inductive Map {k : Ty} : {G D : List Ty} -> History k G -> History k D -> Type where
  | id {G} (h : History k G) : Map h h
  | assignVar {G D s} {g : History k G} {d : History k D} (t : Term D s) :
      Map g d -> Map (.ordinary s g) d
  | dropOrdinary {G} (s : Ty) (g : History k G) : Map g (.ordinary s g)
  | dropFresh {G} (g : History k G) : Map g (.fresh g)
  | liftOrdinary {G D} {g : History k G} {d : History k D} (s : Ty) :
      Map g d -> Map (.ordinary s g) (.ordinary s d)
  | liftFresh {G D} {g : History k G} {d : History k D} :
      Map g d -> Map (.fresh g) (.fresh d)
  | comp {G D E} {g : History k G} {d : History k D} {e : History k E} :
      Map g d -> Map d e -> Map g e

def Map.terms {k G D} {g : History k G} {d : History k D} : Map g d -> Substitution G D
  | .id _ => identitySubstitution _
  | .assignVar t m => assign t m.terms
  | .dropOrdinary s _ => weakeningSubstitution s
  | .dropFresh _ => weakeningSubstitution k
  | .liftOrdinary s m => liftSubstitution s m.terms
  | .liftFresh m => liftSubstitution k m.terms
  | .comp m n => composeSubstitution m.terms n.terms

end History
end Lucifer.Nominal
