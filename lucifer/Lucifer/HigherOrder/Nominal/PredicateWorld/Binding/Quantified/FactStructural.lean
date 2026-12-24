import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Derivation

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem Derives.dropFacts {mode : Mode} (fs : List (Equational.Fact S N G))
    {g : Context S N P G} {c} (p : Derives mode h g c) :
    Derives mode h (fs.map Formula.fact ++ g) c := by
  induction fs with
  | nil => exact p
  | cons f fs ih => exact .factL f ih

theorem Derives.contractFacts {mode : Mode} (fs : List (Equational.Fact S N G))
    {g : Context S N P G} {c} (p : Derives mode h (fs.map Formula.fact ++ fs.map Formula.fact ++ g) c) :
    Derives mode h (fs.map Formula.fact ++ g) c := by
  induction fs generalizing g with
  | nil => exact p
  | cons f fs ih =>
    have first : Derives mode h (.fact f :: (fs.map Formula.fact ++ fs.map Formula.fact ++ g)) c :=
      .contractFact f (.exchange (by
        simpa only [List.map_cons, List.cons_append, List.append_assoc] using
          List.Perm.cons (Formula.fact f)
            (show (fs.map Formula.fact ++ Formula.fact f :: (fs.map Formula.fact ++ g)).Perm
              (Formula.fact f :: (fs.map Formula.fact ++ (fs.map Formula.fact ++ g))) from List.perm_middle)) p)
    have middle : Derives mode h (fs.map Formula.fact ++ fs.map Formula.fact ++ (.fact f :: g)) c :=
      .exchange List.perm_middle.symm first
    exact .exchange List.perm_middle (ih middle)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
