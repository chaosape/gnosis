import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Proof
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Examples
import Lucifer.Nominal.Sets.BinaryFixedPoint

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
open Lucifer.Nominal.Sets
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K : List (Ty S.arity)}

/-- A = seed + B; B = A. Both coordinates have the seed as their least meaning. -/
def seedCycle (a : Formula S N K) : System S N [K,K] where
  body := fun i => match i with
    | .here => .plus (.fixed a) (.hole (.there .here) (identitySubstitution K))
    | .there .here => .hole .here (identitySubstitution K)
    | .there (.there j) => nomatch j
  positive := by intro J i; cases i with
    | here => rfl
    | there i => cases i with
      | here => rfl
      | there j => nomatch j

def seedValuation (M : Scoped.SupportedModel S N) (a : Formula S N K) : Valuation M [K,K] :=
  fun i => match i with | .here => Formula.meaning M a | .there .here => Formula.meaning M a | .there (.there j) => nomatch j

theorem seedCycleUpper (M : Scoped.SupportedModel S N) (a : Formula S N K) :
    Below M ((seedCycle a).meaning M) (seedValuation M a) := by
  apply System.induction
  intro J i env r input
  cases i with
  | here =>
    change Kernel.interp M a env r \/ ((Formula.meaning M a).toFun (substituteEnvironment M.toModel (identitySubstitution K) env)).predicate.toFun r at input
    change ((Formula.meaning M a).toFun env).predicate.toFun r
    rw [Kernel.agreement]
    simp only [substitutionIdentity, Kernel.agreement] at input
    exact input.elim id id
  | there i =>
    cases i with
    | here =>
      change ((Formula.meaning M a).toFun (substituteEnvironment M.toModel (identitySubstitution K) env)).predicate.toFun r at input
      simpa only [substitutionIdentity, seedValuation] using input
    | there j => nomatch j

theorem seedCycleLower (M : Scoped.SupportedModel S N) (a : Formula S N K) :
    Below M (seedValuation M a) ((seedCycle a).meaning M) := by
  have first : M.action.RelationBelow (M.toModel.envSpace K) (Formula.meaning M a) ((seedCycle a).meaning M .here) := by
    intro env r input
    apply System.fold M (seedCycle a) .here env r
    exact Or.inl ((congrArg (fun q => q r) (Kernel.agreement M a env)).mp input)
  intro J i env r input
  cases i with
  | here => exact first env r input
  | there i =>
    cases i with
    | here =>
      apply System.fold M (seedCycle a) (.there .here) env r
      change (((seedCycle a).meaning M .here).toFun (substituteEnvironment M.toModel (identitySubstitution K) env)).predicate.toFun r
      rw [substitutionIdentity]
      exact first env r input
    | there j => nomatch j

theorem seedCycleExact (M : Scoped.SupportedModel S N) (a : Formula S N K) :
    @Eq (Valuation M [K,K]) ((seedCycle a).meaning M) (seedValuation M a) :=
  belowAntisymm M (seedCycleUpper M a) (seedCycleLower M a)

theorem emptyCycle (M : Scoped.SupportedModel S N) (i : Slot [K,K] K)
    (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    Not ((((seedCycle (Formula.zero : Formula S N K)).meaning M i).toFun env).predicate.toFun r) := by
  have same := congrArg (fun v : Valuation M [K,K] => v i) (seedCycleExact M (Formula.zero : Formula S N K))
  rw [same]
  cases i with
  | here => simp only [seedValuation, Kernel.agreement, Kernel.interp, not_false_eq_true]
  | there i => cases i with
    | here => simp only [seedValuation, Kernel.agreement, Kernel.interp, not_false_eq_true]
    | there j => nomatch j

-- Generic slot elimination avoids an unnecessary classical equality decision
-- in the matcher for two syntactically different argument contexts.
private def consFamily {A : Type} {P : List A} {a : A} {X : A -> Type}
    (head : X a) (tail : {b : A} -> Slot P b -> X b) : {b : A} -> Slot (a :: P) b -> X b :=
  fun i => match i with | .here => head | .there j => tail j

/-- A nullary predicate and a unary predicate may recurse into each other.
    No universal inhabitance assumption is imposed on the argument type. -/
def heterogeneous (s : Ty S.arity) (seed : Formula S N []) (test : Formula S N [s]) : System S N [[],[s]] where
  body := consFamily (.plus (.fixed seed) (.ex s (.hole (.there .here) (identitySubstitution [s]))))
    (consFamily (.tensor (.fixed test) (.hole .here (fun v => nomatch v))) (fun j => nomatch j))
  positive := by intro J i; cases i with
    | here => rfl
    | there i => cases i with
      | here => rfl
      | there j => nomatch j

/-- The inner fixed point depends on the outer recursive predicate. -/
def nested : System S N [K] where
  body := fun i => match i with
    | .here => .mu (.plus (.fixed (.hole .here (identitySubstitution K))) (.recur (identitySubstitution K))) (identitySubstitution K)
    | .there j => nomatch j
  positive := by intro J i; cases i with
    | here => rfl
    | there j => nomatch j

theorem seedTokenMeaning (r : Lucifer.Nominal.Bag) :
    ((((seedCycle (token : Formula S N [])).meaning (scopedBagModel S N) .here).toFun ()).predicate.toFun r <->
      r = Lucifer.Nominal.Bag.single 0) := by
  have same := congrArg (fun v : Valuation (scopedBagModel S N) [[],[]] => v .here)
    (seedCycleExact (scopedBagModel S N) (token : Formula S N []))
  rw [same]
  change ((Formula.meaning (scopedBagModel S N) (token : Formula S N [])).toFun ()).predicate.toFun r <-> _
  rw [Kernel.agreement]
  rfl

def zeroValuation (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) : Valuation M P :=
  fun _ => Formula.meaning M .zero

theorem nestedEmpty (M : Scoped.SupportedModel S N) (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    Not ((((nested : System S N [K]).meaning M .here).toFun env).predicate.toFun r) := by
  have upper : Below M ((nested : System S N [K]).meaning M) (zeroValuation M [K]) := by
    apply System.induction
    intro J i e resource input
    cases i with
    | here =>
      change ((Formula.meaning M (Formula.zero : Formula S N K)).toFun e).predicate.toFun resource
      change ((Definition.least M (zeroValuation M [K])
        (.plus (.fixed (.hole .here (identitySubstitution K))) (.recur (identitySubstitution K)))).toFun
          (substituteEnvironment M.toModel (identitySubstitution K) e)).predicate.toFun resource at input
      rw [substitutionIdentity] at input
      apply Definition.leastInduction M (zeroValuation M [K]) _ (Formula.meaning M (Formula.zero : Formula S N K)) ?_ e resource input
      intro formal q h
      simp only [Definition.evaluate, Template.interp, zeroValuation, substitutionIdentity] at h
      exact h.elim id id
    | there j => nomatch j
  intro h
  have result := upper .here env r h
  change ((Formula.meaning M (Formula.zero : Formula S N K)).toFun env).predicate.toFun r at result
  rw [Kernel.agreement] at result
  exact result

theorem seedTokenNotEmpty : Not
    ((((seedCycle (token : Formula S N [])).meaning (scopedBagModel S N) .here).toFun ()).predicate.toFun Lucifer.Nominal.Bag.empty) := by
  intro input
  have eq := (seedTokenMeaning (S := S) (N := N) _).mp input
  have impossible := congrArg (fun b : Lucifer.Nominal.Bag => b.count 0) eq
  contradiction

theorem seedTokenNotDuplicated : Not
    ((scopedBagModel S N).resources.pcm.star
      ((((seedCycle (token : Formula S N [])).meaning (scopedBagModel S N) .here).toFun ()).predicate.toFun)
      ((((seedCycle (token : Formula S N [])).meaning (scopedBagModel S N) .here).toFun ()).predicate.toFun)
      (Lucifer.Nominal.Bag.single 0)) := by
  intro input
  let .intro x (.intro y (.intro join (.intro hx hy))) := input
  have ex := (seedTokenMeaning (S := S) (N := N) x).mp hx
  have ey := (seedTokenMeaning (S := S) (N := N) y).mp hy
  subst x
  subst y
  have impossible := congrArg (fun b : Lucifer.Nominal.Bag => b.count 0) join
  contradiction

def seedAssignment (a : Formula S N K) : Assignment S N [K,K] :=
  fun i => match i with | .here => a | .there .here => a | .there (.there j) => nomatch j

theorem seedObligations (a : Formula S N K) : Obligations .free (seedCycle a) (seedAssignment a) := by
  intro J i
  cases i with
  | here =>
    have p : CutFree (parameterWorld K) [.plus a a] a := .plusL .id .id
    simpa only [seedCycle, seedAssignment, Template.instantiate, substituteFormulaIdentity] using p
  | there i =>
    cases i with
    | here =>
      have p : CutFree (parameterWorld K) [a] a := .id
      simpa only [seedCycle, seedAssignment, Template.instantiate, substituteFormulaIdentity] using p
    | there j => nomatch j

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
