import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Transport

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {s : Ty S.arity}
variable {mode : Mode} {h : History S N P G} {allowed : List.Mem s N}

/-- The right rule opens one name shared with the entire unchanged context. -/
theorem Derives.nablaR {g : Context S N P G} {a : Formula S N P (s :: G)}
    (p : Derives mode (.fresh s allowed h) (weakenTerm s g) a) :
    Derives mode h g (.nabla s allowed a) :=
  Derives.blockR (bodies := []) p

/-- The left rule is the singleton instance of shared block discharge. -/
theorem Derives.nablaL {g : Context S N P G} {a : Formula S N P (s :: G)} {c : Formula S N P G}
    (p : Derives mode (.fresh s allowed h) (a :: weakenTerm s g)
      (c.substitute (weakeningSubstitution s))) :
    Derives mode h (.nabla s allowed a :: g) c :=
  Derives.blockL (bodies := [a]) p

/-- Discharge the same fresh name from every premise and the conclusion. -/
theorem Derives.generic {bodies : Context S N P (s :: G)} {a : Formula S N P (s :: G)}
    (p : Derives mode (.fresh s allowed h) bodies a) :
    Derives mode h (bodies.map (.nabla s allowed)) (.nabla s allowed a) := by
  have opened : Derives mode (.fresh s allowed h) (bodies ++ weakenTerm s []) a := by
    simpa only [weakenTerm, List.map_nil, List.append_nil] using p
  simpa only [weakenTerm, List.map_nil, List.append_nil] using
    (Derives.blockR (g := []) opened)

theorem Derives.genericVacuousRight (a : Formula S N P G) :
    Derives mode h [a] (.nabla s allowed (a.substitute (weakeningSubstitution s))) :=
  Derives.nablaR .id

theorem Derives.genericVacuousLeft (a : Formula S N P G) :
    Derives mode h [.nabla s allowed (a.substitute (weakeningSubstitution s))] a :=
  Derives.nablaL .id

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
