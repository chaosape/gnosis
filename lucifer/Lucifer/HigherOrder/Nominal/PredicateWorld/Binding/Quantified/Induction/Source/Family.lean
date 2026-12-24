import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Variance
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Family

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Inductive.Kernel.Predicate (Slot Template)
open Inductive.Mutual.Nested
open Inductive.Mutual.Lowering (allSlots allSlotsTrue)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G H K : List (Ty S.arity)}

abbrev Equations (S : Signature) (N : List (Ty S.arity)) (R : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot R K -> Template S N R K

def check (e : Equations S N R) : Bool := allSlots (fun i => (e i).checkVariance (fun _ => true) true)

theorem checkTrue (e : Equations S N R) : check e = true <->
    forall {K} (i : Slot R K), (e i).checkVariance (fun _ => true) true = true := allSlotsTrue _

def system (e : Equations S N R) (h : check e = true) : Inductive.Kernel.Predicate.Family.System S N R :=
  { body := e, positive := (checkTrue e).mp h }

def bodies (e : Equations S N R) : Family.Bodies S N R P G :=
  Family.Deep.raise (fun i => (template (e i)).rename (Slots.left P))

theorem bodiesPositive (e : Equations S N R) (h : check e = true) : Family.Positive (bodies (P := P) (G := G) e) := by
  intro K i
  have positive := (templateVariance (e i) true ((checkTrue e).mp h i)).rename (Slots.left P) (Family.familyMask R P)
    (fun j => Slots.joinLeft (fun _ => true) (fun _ => false) j)
  exact positive.substitute (formalArguments K G)

theorem bodiesSubstitute (e : Equations S N R) (sigma : Substitution S G H) :
    @Eq (Family.Bodies S N R P H) (Family.substitute (bodies e) sigma) (bodies e) := Family.Deep.raiseSubstitute _ sigma

/-- Elaboration does not depend on the positivity proof. Checking gates use
    as a recursive family; arbitrary templates remain valid specifications. -/
def result (e : Equations S N R) : Replacement S N R P G := Family.least (bodies e)

def call (e : Equations S N R) (i : Slot R K) (args : Substitution S K G) : Formula S N P G :=
  Family.leastAt (bodies e) i args

def compile (e : Equations S N R) : Option (Replacement S N R P G) := if check e then some (result e) else none

theorem compileSome (e : Equations S N R) (a : Replacement S N R P G) :
    compile e = some (@a) <-> check e = true /\ @Eq (Replacement S N R P G) (result e) a := by
  unfold compile
  split <;> simp_all

theorem compileNone (e : Equations S N R) : compile (P := P) (G := G) e = none <-> check e = false := by
  unfold compile
  split <;> simp_all

theorem compileSuccess (e : Equations S N R) : (compile (P := P) (G := G) e).isSome = check e := by
  unfold compile
  split <;> simp_all

/-- All positive systems in the old API are accepted, without the old
    additional strict-body or local-extraction tests. -/
theorem systemAccepted (f : Inductive.Kernel.Predicate.Family.System S N R) : check f.body = true :=
  (checkTrue f.body).mpr f.positive

theorem systemCompiled (f : Inductive.Kernel.Predicate.Family.System S N R) :
    compile (P := P) (G := G) f.body = some (result f.body : Replacement S N R P G) := (compileSome f.body _).mpr (.intro (systemAccepted f) rfl)

theorem openFormal (a : Formula S N P K) (args : Substitution S K G) :
    (a.substitute (formalArguments K G)).openArguments args = a.substitute args := by
  rw [Formula.openArguments, Formula.substituteComposition]
  apply congrArg (fun s : Substitution S K G => a.substitute s)
  funext s v
  exact appendFormal args Term.var v

theorem instantiateLeft (v : Replacement S N R P G) :
    @Eq (Replacement S N R P G) (Replacement.precompose (Slots.left P) (Family.instantiate v)) v := by
  funext J j
  exact Slots.joinLeft v (Replacement.identity P G) j

theorem fillTemplate (e : Equations S N R) (v : Replacement S N R P G) (i : Slot R K) :
    Family.fill (bodies e) v i = ((template (e i)).substitute (formalArguments K G)).replace (v.mapTerms (captureArguments K G)) := by
  rw [Family.fill, bodies, Family.Deep.raise, Formula.renameSubstitute, Formula.renameReplace,
    Replacement.precomposeMapTerms, instantiateLeft]

/-- The fold premise is literally the translated original equation at the
    chosen arguments and invariant family, including every nested binder. -/
theorem fillAt (e : Equations S N R) (v : Replacement S N R P G) (i : Slot R K) (args : Substitution S K G) :
    (Family.fill (bodies e) v i).openArguments args = ((template (e i)).substitute args).replace v := by
  rw [Family.fill, <- Formula.openReplace]
  change ((((template (e i)).rename (Slots.left P)).substitute (formalArguments K G)).openArguments args).replace (Family.instantiate v) = _
  rw [openFormal, Formula.renameSubstitute, Formula.renameReplace]
  rw [instantiateLeft]

theorem resultOpen (e : Equations S N R) (i : Slot R K) (args : Substitution S K G) :
    (result e i).openArguments args = call (P := P) e i args := Family.leastOpen _ _ _

theorem callSubstitute (e : Equations S N R) (i : Slot R K) (args : Substitution S K G) (sigma : Substitution S G H) :
    (call (P := P) e i args).substitute sigma = call e i (Lucifer.HigherOrder.Quantified.composeSubstitution args sigma) := by
  rw [call, Family.leastAtSubstitute, bodiesSubstitute]
  rfl

theorem bodiesExpanded (e : Equations S N R) (i : Slot R K) : Family.Deep.Expanded (bodies (P := P) (G := G) e i) :=
  (expandedRename (templateExpanded (e i)) (Slots.left P)).substitute (formalArguments K G)

theorem callExpanded (e : Equations S N R) (i : Slot R K) (args : Substitution S K G) : Family.Deep.Expanded (call (P := P) e i args) :=
  Family.Deep.expandedLeast (bodies e) (fun j => bodiesExpanded e j) i args

theorem resultExpanded (e : Equations S N R) (i : Slot R K) : Family.Deep.Expanded (result (P := P) (G := G) e i) := by
  change Family.Deep.Expanded (Family.leastAt (Family.substitute (bodies e) (captureArguments K G)) i (formalArguments K G))
  rw [bodiesSubstitute]
  exact callExpanded e i _

theorem compileExpanded (e : Equations S N R) (a : Replacement S N R P G) (h : compile e = some (@a)) (i : Slot R K) :
    Family.Deep.Expanded (a i) := by
  have eq := congrArg (fun f : Replacement S N R P G => f i) ((compileSome e a).mp h).2
  rw [<- eq]
  exact resultExpanded e i

/-- Elaborate a source specification at its simultaneous recursive solution. -/
def specification (e : Equations S N R) (a : Template S N R G) : Formula S N P G :=
  (template a).replace (result e)

def specificationContext (e : Equations S N R) (g : List (Template S N R G)) : Context S N P G :=
  g.map (specification e)


end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
