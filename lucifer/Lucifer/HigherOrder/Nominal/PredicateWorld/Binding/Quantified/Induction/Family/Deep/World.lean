import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Filling
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Derivation

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

def history : {G : List (Ty S.arity)} -> Scoped.History S N G -> History S N [] G
  | _, .empty => .empty
  | _, .ordinary s h => .ordinary s (history h)
  | _, .fresh s allowed h => .fresh s allowed (history h)

theorem historyTerms (h : Scoped.History S N G) : (history h).terms = h := by
  induction h with
  | empty => rfl
  | ordinary s h ih => exact congrArg (Scoped.History.ordinary s) ih
  | fresh s allowed h ih => exact congrArg (Scoped.History.fresh s allowed) ih

def world (w : Equational.World S N G) : AssumedFacts.World S N [] G := .mk (history w.history) w.facts

theorem worldProves {w : Equational.World S N G} {f : Equational.Fact S N G} (p : w.Proves f) :
    (world w).Proves f := by
  change Equational.Entails (history w.history).terms w.facts f
  rw [historyTerms]
  exact p

theorem worldInconsistent {w : Equational.World S N G} (p : w.Inconsistent) : (world w).Inconsistent := by
  change Equational.Inconsistent (history w.history).terms w.facts
  rw [historyTerms]
  exact p

def emptyMap {P G} (h : History S N P G) : WorldMap .empty h :=
  match h with
  | .empty => .identity _
  | .ordinary s h => .compose (emptyMap h) (.dropOrdinary h s)
  | .fresh s allowed h => .compose (emptyMap h) (.dropFresh h s allowed)
  | .predicate K h => .compose (emptyMap h) (.dropPredicate h K)

def argumentMap (h : History S N P G) : {K : List (Ty S.arity)} -> (args : Substitution S K G) ->
    WorldMap (history (Inductive.parameterHistory K)) h
  | [], _ => emptyMap h
  | _ :: _, args => .assignTerm (args .here) (argumentMap h (fun v => args (.there v)))

theorem argumentMapTerms (h : History S N P G) (args : Substitution S K G) :
    @Eq (Substitution S K G) (argumentMap h args).terms args := by
  induction K with
  | nil => funext s v; exact nomatch v
  | cons s K ih =>
    funext t v
    cases v with
    | here => rfl
    | there v => exact congrFun (congrFun (ih (fun v => args (.there v))) t) v

/-- Closed formal-parameter proofs can be used after any mixed history. -/
theorem instantiateParameters {a b : Inductive.Positive.Formula S N K}
    (p : CutFree (history (Inductive.parameterHistory K)) [embed (P := []) a] (embed b))
    (h : History S N P G) (args : Substitution S K G) :
    CutFree h [(embed a).substitute args] ((embed b).substitute args) := by
  have result := p.substitute (argumentMap h args)
  change CutFree h [((embed a).substitute (argumentMap h args).terms).replace _]
    (((embed b).substitute (argumentMap h args).terms).replace _) at result
  rw [argumentMapTerms, <- embedSubstitution, <- embedSubstitution, embedReplace, embedReplace,
    embedSubstitution, embedSubstitution] at result
  exact result

def context (g : Inductive.Positive.Context S N G) : Context S N P G := g.map embed

theorem contextSubstitute (g : Inductive.Positive.Context S N G) {H} (sigma : Substitution S G H) :
    context (P := P) (g.map (Inductive.Positive.substituteFormula sigma)) =
      (context g).map (Formula.substitute sigma) := by
  simp only [context, List.map_map, Function.comp_def, embedSubstitution]

theorem contextWeaken (g : Inductive.Positive.Context S N G) (s : Ty S.arity) :
    context (P := P) (Inductive.Positive.weakenContext s g) = weakenTerm s (context g) := contextSubstitute g _

theorem contextReusable {g : Inductive.Positive.Context S N G} (r : Inductive.Positive.Reusable g) :
    Reusable (context (P := P) g) := by
  intro a mem
  let .intro b (.intro member eq) := List.mem_map.mp mem
  subst a
  let .intro c eq := r b member
  subst b
  exact .inl (.intro (embed c) rfl)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
