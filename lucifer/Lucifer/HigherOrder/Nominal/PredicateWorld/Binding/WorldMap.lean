import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Syntax
import Lucifer.HigherOrder.Nominal.PredicateWorld.History

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
variable {S : Signature} {N : List (Ty S.arity)}

/-- Syntactic substitutions between mixed declaration histories. Predicate
    replacement carries a formula closure with explicit formal arguments and
    capture context. No semantic preservation premise is a constructor field. -/
inductive WorldMap : {P Q : List (List (Ty S.arity))} -> {G H : List (Ty S.arity)} ->
    History S N P G -> History S N Q H -> Type where
  | identity {P G} (h : History S N P G) : WorldMap h h
  | assignTerm {P Q G H s} {h : History S N P G} {k : History S N Q H}
      (t : Term S H s) : WorldMap h k -> WorldMap (.ordinary s h) k
  | assignPredicate {P Q G H K} {h : History S N P G} {k : History S N Q H}
      (a : Formula S N Q (K ++ H)) : WorldMap h k -> WorldMap (.predicate K h) k
  | dropOrdinary {P G} (h : History S N P G) (s : Ty S.arity) : WorldMap h (.ordinary s h)
  | dropFresh {P G} (h : History S N P G) (s : Ty S.arity) (allowed : List.Mem s N) : WorldMap h (.fresh s allowed h)
  | dropPredicate {P G} (h : History S N P G) (K : List (Ty S.arity)) : WorldMap h (.predicate K h)
  | liftOrdinary {P Q G H} {h : History S N P G} {k : History S N Q H}
      (s : Ty S.arity) : WorldMap h k -> WorldMap (.ordinary s h) (.ordinary s k)
  | liftFresh {P Q G H} {h : History S N P G} {k : History S N Q H}
      (s : Ty S.arity) (allowed : List.Mem s N) : WorldMap h k -> WorldMap (.fresh s allowed h) (.fresh s allowed k)
  | liftPredicate {P Q G H} {h : History S N P G} {k : History S N Q H}
      (K : List (Ty S.arity)) : WorldMap h k -> WorldMap (.predicate K h) (.predicate K k)
  | compose {P Q R G H J} {h : History S N P G} {k : History S N Q H} {l : History S N R J} :
      WorldMap h k -> WorldMap k l -> WorldMap h l

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
