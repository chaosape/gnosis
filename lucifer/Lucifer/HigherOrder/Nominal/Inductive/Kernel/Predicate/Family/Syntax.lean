import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceSyntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family

/-- Explicit mutually recursive specifications, possibly of different arities.
    All family calls are positive. Existing closed nested mu bodies may depend
    on these parameters; their joint interpretation is checked separately.
    This structure introduces no new kernel derivability constructor. -/
structure System (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) where
  body : {K : List (Ty S.arity)} -> Slot P K -> Template S N P K
  positive : forall {K} (i : Slot P K), (body i).checkVariance (fun _ => true) true = true


end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
