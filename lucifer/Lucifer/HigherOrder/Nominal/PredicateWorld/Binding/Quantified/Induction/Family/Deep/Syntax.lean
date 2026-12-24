import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Naturality

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P Q : List (List (Ty S.arity))} {G H K : List (Ty S.arity)}

/-- Add an unused capture context to a family of closed formal-argument formulas. -/
def raise (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P K) : Replacement S N R P G :=
  fun i => (f i).substitute (formalArguments _ G)

theorem raiseSubstitute (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P K) (sigma : Substitution S G H) :
    @Eq (Replacement S N R P H) (Replacement.mapTerms (raise f) sigma) (raise f) := by
  funext K i
  change ((f i).substitute _).substitute _ = (f i).substitute (formalArguments K H)
  rw [Formula.substituteComposition]
  apply congrArg (fun s : Substitution S K (K ++ H) => (f i).substitute s)
  funext s v
  exact underFormal sigma v

theorem raiseOpen (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P K) (i : Slot R K)
    (args : Substitution S K G) : (raise f i).openArguments args = (f i).substitute args := by
  rw [raise, Formula.openArguments, Formula.substituteComposition]
  apply congrArg (fun s : Substitution S K G => (f i).substitute s)
  funext s v
  exact appendFormal args Term.var v

mutual
  /-- Deeply translate legacy formulas; only atoms, units and tests remain fixed.
      In particular, fixed-point leaves are recursively elaborated. -/
  def embed {P G} (a : Inductive.Positive.Formula S N G) : Formula S N P G :=
    match a with
    | .atom p args => .fixed (.atom p args)
    | .equal t u => .fixed (.equal t u)
    | .fresh s allowed n v => .fixed (.fresh s allowed n v)
    | .one => .fixed .one
    | .top => .fixed .top
    | .zero => .fixed .zero
    | .tensor a b => .tensor (embed a) (embed b)
    | .lolli a b => .lolli (embed a) (embed b)
    | .conj a b => .conj (embed a) (embed b)
    | .plus a b => .plus (embed a) (embed b)
    | .bang a => .bang (embed a)
    | .all s a => .all s (embed a)
    | .ex s a => .ex s (embed a)
    | .nabla s allowed a => .nabla s allowed (embed a)
    | .mu b i args => leastAt (raise (fun j => pattern (b j))) i args
  def pattern {R P G sign} (a : Inductive.Positive.Pattern S N R sign G) : Formula S N (R ++ P) G :=
    match a with
    | .recur i args => .pred (Slots.left P i) args
    | .fixed a => embed a
    | .tensor a b => .tensor (pattern a) (pattern b)
    | .lolli a b => .lolli (pattern a) (pattern b)
    | .conj a b => .conj (pattern a) (pattern b)
    | .plus a b => .plus (pattern a) (pattern b)
    | .bang a => .bang (pattern a)
    | .all s a => .all s (pattern a)
    | .ex s a => .ex s (pattern a)
    | .nabla s allowed a => .nabla s allowed (pattern a)
end

def bodies (b : Inductive.Positive.Family S N R) : Bodies S N R P G := raise (fun i => pattern (b i))
def values (v : Inductive.Positive.Assignment S N R) : Replacement S N R P G := raise (fun i => embed (v i))

theorem bodiesSubstitute (b : Inductive.Positive.Family S N R) (sigma : Substitution S G H) :
    @Eq (Bodies S N R P H) (Family.substitute (bodies b) sigma) (bodies b) := raiseSubstitute _ sigma

theorem embedSubstitution {P G H} (a : Inductive.Positive.Formula S N G) (sigma : Substitution S G H) :
    embed (P := P) (Inductive.Positive.substituteFormula sigma a) = (embed a).substitute sigma := by
  match a with
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Inductive.Positive.substituteFormula, embed, Formula.substitute, embedSubstitution a sigma, embedSubstitution b sigma]
  | .bang a => simp only [Inductive.Positive.substituteFormula, embed, Formula.substitute, embedSubstitution a sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [Inductive.Positive.substituteFormula, embed, Formula.substitute, embedSubstitution a]
  | .mu b i args =>
    change leastAt (bodies b) i (composeSubstitution args sigma) = (leastAt (bodies b) i args).substitute sigma
    rw [leastAtSubstitute, bodiesSubstitute]
termination_by structural a

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
