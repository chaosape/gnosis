import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Syntax
import Logic.HigherOrder.Nominal.Inductive.Positive.Derivation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.ConservativityBoundary
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Detect only the outer constructor, not existential binders in subformulas. -/
def outerExistential {P G} : Formula S N P G -> Bool
  | .exPred _ _ => true
  | .fixed _ | .pred _ _ | .tensor _ _ | .lolli _ _ | .conj _ _ | .plus _ _
    | .bang _ | .all _ _ | .ex _ _ | .allPred _ _ | .nabla _ _ _ => false

private theorem allPredicatesNotExistential {P G}
    (R : List (List (Ty S.arity))) (a : Formula S N (R ++ P) G)
    (ha : outerExistential a = false) : outerExistential (allPredicates R a) = false := by
  induction R with
  | nil => exact ha
  | cons K R ih => exact ih (.allPred K a) rfl

/-- No deep translation has a predicate existential as its outer constructor.
    This is literal syntax, not a claim about provable equivalence. -/
theorem embedNotExistential {P G} (a : Inductive.Positive.Formula S N G) :
    outerExistential (embed (P := P) a) = false := by
  match a with
  | .mu _ _ _ => exact allPredicatesNotExistential _ _ rfl
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero
    | .tensor _ _ | .lolli _ _ | .conj _ _ | .plus _ _ | .bang _
    | .all _ _ | .ex _ _ | .nabla _ _ _ => rfl

def existentialConclusion {P G} : Formula S N P G -> Bool
  | .lolli _ b => outerExistential b
  | .fixed _ | .pred _ _ | .tensor _ _ | .conj _ _ | .plus _ _
    | .bang _ | .all _ _ | .ex _ _ | .allPred _ _ | .exPred _ _ | .nabla _ _ _ => false

private theorem allPredicatesNoExistentialConclusion {P G}
    (R : List (List (Ty S.arity))) (a : Formula S N (R ++ P) G)
    (ha : existentialConclusion a = false) :
    existentialConclusion (allPredicates R a) = false := by
  induction R with
  | nil => exact ha
  | cons K R ih => exact ih (.allPred K a) rfl

theorem embedNoExistentialConclusion {P G} (a : Inductive.Positive.Formula S N G) :
    existentialConclusion (embed (P := P) a) = false := by
  match a with
  | .lolli _ b => exact embedNotExistential b
  | .mu _ _ _ => exact allPredicatesNoExistentialConclusion _ _ rfl
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero
    | .tensor _ _ | .conj _ _ | .plus _ _ | .bang _
    | .all _ _ | .ex _ _ | .nabla _ _ _ => rfl

def noArgs {G} : Substitution S [] G := fun v => nomatch v

/-- A non-vacuous predicate existential that is provably equivalent to one. -/
def witness {P G} : Formula S N P G :=
  .exPred [] (.tensor (.pred .here noArgs) (.lolli (.pred .here noArgs) (.fixed .one)))

theorem witnessNotImage {P G} (a : Inductive.Positive.Formula S N G) :
    Not (embed (P := P) a = witness) := by
  intro eq
  have impossible := embedNotExistential (P := P) a
  rw [eq] at impossible
  cases impossible

theorem witnessFromOne {P G} (h : History S N P G) :
    CutFree h [.fixed .one] witness := by
  apply Derives.exPredR (Formula.fixed .one)
  exact .tensorR .id (.lolliR .id)

theorem witnessToOne {P G} (h : History S N P G) :
    CutFree h [witness] (.fixed .one) := by
  apply Derives.exPredL
  apply Derives.tensorL
  exact .exchange (.swap _ _ []) (.lolliL .id .id)

/-- The old singleton fixed point with the constant body one. -/
def unitFamily : Inductive.Positive.Family S N [[]] := fun i =>
  match i with
  | .here => .fixed .one
  | .there j => nomatch j

def unitPoint {G} : Inductive.Positive.Formula S N G := .mu unitFamily .here noArgs

/-- The premise formula after instantiating the encoded unit fixed point. -/
def unitInstance {P G} : Formula S N P G :=
  .lolli (.bang (.conj (.lolli (.fixed .one) witness) (.fixed .top))) witness

theorem unitInstanceNotImage {P G} (a : Inductive.Positive.Formula S N G) :
    Not (embed (P := P) a = unitInstance) := by
  intro eq
  have impossible := embedNoExistentialConclusion (P := P) a
  rw [eq] at impossible
  cases impossible

theorem unitInstanceProof {P G} (h : History S N P G) :
    CutFree h [unitInstance] (.fixed .one) := by
  apply Derives.lolliL (Gamma := []) (Delta := [])
  . apply Derives.promote Reusable.nil
    apply Derives.withR
    . exact .lolliR (witnessFromOne h)
    . exact .topR
  . exact witnessToOne h

/-- The first principal predicate instantiation can leave the literal image
    even in a cut-free proof whose entire end sequent is translated. -/
theorem translatedUnitViaWitness {P G} (h : History S N P G) :
    CutFree h [embed unitPoint] (embed Inductive.Positive.Formula.one) := by
  apply Derives.allPredL (witness (S := S) (N := N))
  change CutFree h
    [.lolli (.bang (.conj (.lolli (.fixed .one) (witness.openArguments (formalArguments [] G))) (.fixed .top)))
      (witness.openArguments noArgs)] (.fixed .one)
  simp only [Formula.openArguments, appendSubstitution, Formula.substituteIdentity]
  exact unitInstanceProof h

/-- The same end sequent has a direct old proof. The preceding example is
    a boundary for literal proof translation, not nonconservativity. -/
theorem oldUnit {G} (w : Equational.World S N G) :
    Inductive.Positive.CutFree w [unitPoint] .one := by
  apply Inductive.Positive.Derives.muL
    (I := fun _ => .one) (args' := noArgs)
  . intro J j
    cases j with
    | here => exact .id
    | there j => cases j
  . intro s v
    cases v
  . exact .id

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.ConservativityBoundary
