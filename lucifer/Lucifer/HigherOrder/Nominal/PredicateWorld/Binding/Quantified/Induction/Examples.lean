import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Nesting
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Rules
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Agreement
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Semantics
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.EqualityExamples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Examples
open Inductive.Kernel.Predicate (Slot)
open EqualityExamples (unaryArgs)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

def noArgs : Substitution S [] G := fun v => nomatch v

def chainBody (i : Slot P []) : Operator S N P G [] :=
  .plus (.fixed .one) (.tensor (.pred (.there i) noArgs) (.pred .here noArgs))

theorem chainPositive (i : Slot P []) : Positive (chainBody (S := S) (N := N) (G := G) i) :=
  .plus (.fixed _) (.tensor (.inactive _ _ rfl) (.active _ _ rfl))

def chain (i : Slot P []) : Formula S N P G := leastAt (chainBody i) noArgs

theorem openNil (a : Formula S N P G) : a.openArguments (K := []) noArgs = a :=
  Formula.substituteIdentity a

theorem chainFill (i : Slot P []) (value : Formula S N P G) :
    fill (chainBody i) value = .plus (.fixed .one) (.tensor (.pred i noArgs) value) := by
  change Formula.plus (.fixed .one) (.tensor _ _) = _
  congr 2
  . change Formula.pred i _ = Formula.pred i _
    congr 1
    funext s v
    cases v
  . change (value.substitute (fun v => .var v)).substitute (fun v => .var v) = value
    rw [Formula.substituteIdentity, Formula.substituteIdentity]

theorem chainEmpty (i : Slot P []) : CutFree h [] (chain i) := by
  have fold := (chainPositive (S := S) (N := N) (G := G) i).constructor h noArgs
  rw [chainFill, openNil] at fold
  exact cutAdmissible (.plusR1 .oneR) fold

theorem chainLeast (i : Slot P []) : least (chainBody (S := S) (N := N) (G := G) i) = chain i := by
  rw [<- openNil (least (chainBody i)), leastOpen]
  rfl

theorem chainCons (i : Slot P []) : CutFree h [.pred i noArgs, chain i] (chain i) := by
  have fold := (chainPositive (S := S) (N := N) (G := G) i).constructor h noArgs
  rw [chainFill, openNil, chainLeast] at fold
  exact cutAdmissible (.plusR2 (.tensorR .id .id)) fold

theorem chainInduction (i : Slot P []) (value : Formula S N P G)
    (base : CutFree h [] value) (next : CutFree h [.pred i noArgs, value] value) :
    CutFree h [chain i] value := by
  have closed : CutFree h [fill (chainBody i) value] value := by
    rw [chainFill]
    exact .plusL (.oneL base) (.tensorL next)
  have result := induction (chainBody i) value closed noArgs
  rw [openNil] at result
  exact result

theorem chainInductionUnder (i : Slot P []) (value : Formula S N P G) {d : Context S N P G}
    (reuse : Reusable d) (base : CutFree h d value)
    (next : CutFree h (d ++ [.pred i noArgs, value]) value) :
    CutFree h (d ++ [chain i]) value := by
  have closed : CutFree h (List.append d [fill (chainBody i) value]) value := by
    rw [chainFill]
    apply Derives.exchange List.perm_append_comm
    apply Derives.plusL
    . exact .oneL base
    . exact .tensorL (.exchange List.perm_append_comm next)
  have captured : d.map (Formula.substitute (captureArguments [] G)) = d := by
    have fn : Formula.substitute (captureArguments [] G) = (id : Formula S N P G -> Formula S N P G) :=
      funext Formula.substituteIdentity
    rw [fn, List.map_id]
  have step : CutFree (Binding.History.arguments [] h)
      (d.map (Formula.substitute (captureArguments [] G)) ++ [fill (chainBody i) value]) value := by
    rw [captured]
    exact closed
  have result := inductionUnder (chainBody i) value reuse step noArgs
  rw [openNil] at result
  exact result

/-- The recursive slot occurs twice negatively, hence positively overall. -/
def doubleNegative : Operator S N P G [] :=
  .lolli (.lolli (.pred .here noArgs) (.fixed .one)) (.fixed .one)

theorem doubleNegativePositive : Positive (doubleNegative (S := S) (N := N) (P := P) (G := G)) :=
  .lolli (.lolli (.active _ _ rfl) (.fixed _)) (.fixed _)

theorem negativeSlot {mask : Mask P} {K} (i : Slot P K) (args : Substitution S K G)
    (active : mask i = true) : Not (@Variance S N P G @mask false (@Formula.pred S N P G K i @args)) := by
  intro v
  cases v with
  | inactive _ _ impossible => rw [active] at impossible; cases impossible

theorem negativeLolli {mask : Mask P} {K} (i : Slot P K) (args : Substitution S K G)
    (active : mask i = true) : Not (@Variance S N P G @mask true (.lolli (@Formula.pred S N P G K i @args) (.fixed .one))) := by
  intro v
  cases v with
  | lolli domain _ => exact negativeSlot i args active domain

theorem negativeRejected : Not (Positive (Formula.lolli (.pred .here noArgs) (.fixed .one) : Operator S N P G [])) :=
  negativeLolli _ _ rfl

/-- Recursion below a predicate quantifier may refer to its new parameter. -/
def quantifiedBody : Operator S N P G [] :=
  .allPred [] (.lolli (.pred .here noArgs) (.tensor (.pred .here noArgs) (.pred (.there .here) noArgs)))

theorem quantifiedPositive : Positive (quantifiedBody (S := S) (N := N) (P := P) (G := G)) :=
  .allPred (.lolli (.inactive _ _ rfl) (.tensor (.inactive _ _ rfl) (.active _ _ rfl)))

def genericBody {s} (allowed : List.Mem s N) : Operator S N P G [] :=
  .nabla s allowed (.pred .here noArgs)

theorem genericPositive {s} (allowed : List.Mem s N) : Positive (genericBody (S := S) (P := P) (G := G) allowed) :=
  .nabla allowed (.active _ _ rfl)

/-- A typed path captures an arbitrary binary edge predicate and a destination.
    Existential recursion changes the current node while preserving the capture. -/
def pathBody (s : Ty S.arity) : Operator S N [[s,s]] [s] [s] :=
  .plus (.fixed (.equal (.var .here) (.var (.there .here))))
    (.ex s (.tensor
      (.pred (.there .here) (appendSubstitution (unaryArgs (.var (.there .here))) (unaryArgs (.var .here))))
      (.pred .here (unaryArgs (.var .here)))))

theorem pathPositive (s : Ty S.arity) : Positive (pathBody (S := S) (N := N) s) :=
  .plus (.fixed _) (.ex (.tensor (.inactive _ _ rfl) (.active _ _ rfl)))

theorem pathFixedPoint (s : Ty S.arity) (k : History S N [[s,s]] [s]) (t : Term S [s] s) :
    CutFree k [(fill (pathBody s) (least (pathBody s))).openArguments (unaryArgs t)]
      (leastAt (pathBody s) (unaryArgs t)) /\
    CutFree k [leastAt (pathBody s) (unaryArgs t)]
      ((fill (pathBody s) (least (pathBody s))).openArguments (unaryArgs t)) :=
  (pathPositive s).fixedPoint k (unaryArgs t)

theorem pathEmpty (s : Ty S.arity) (k : History S N [[s,s]] [s]) :
    CutFree k [] (leastAt (pathBody s) (unaryArgs (.var .here))) := by
  apply cutAdmissible (g := []) (d := []) _ ((pathPositive s).constructor k (unaryArgs (.var .here)))
  apply Derives.plusR1
  exact .factR (.refl _) .oneR

def edge {s} (t u : Term S [s] s) : Formula S N [[s,s]] [s] :=
  .pred .here (appendSubstitution (unaryArgs t) (unaryArgs u))

theorem pathRecursiveInstance {s} (value : Formula S N [[s,s]] [s,s]) (t u : Term S [s] s) :
    ((((value.substitute (underArguments [s] (captureArguments [s] [s]))).substitute
      (underArguments [s] (Lucifer.HigherOrder.Quantified.weakeningSubstitution s))).openArguments
        (unaryArgs (.var .here))).substitute
      (Lucifer.HigherOrder.Quantified.liftSubstitution s (appendSubstitution (unaryArgs t) Term.var))).substitute
        (Substitution.single u) = value.openArguments (unaryArgs u) := by
  simp only [Formula.openArguments, Formula.substituteComposition]
  congr 1
  funext z v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there no => cases no

theorem identityOfEqual {a b : Formula S N P G} (eq : a = b) : CutFree h [a] b := by
  rw [eq]
  exact .id

theorem pathCons (s : Ty S.arity) (k : History S N [[s,s]] [s]) (t u : Term S [s] s) :
    CutFree k [edge t u, leastAt (pathBody s) (unaryArgs u)] (leastAt (pathBody s) (unaryArgs t)) := by
  apply cutAdmissible (g := [edge t u, leastAt (pathBody s) (unaryArgs u)]) (d := []) _ ((pathPositive s).constructor k (unaryArgs t))
  apply Derives.plusR2
  apply Derives.exR u
  apply Derives.tensorR (Gamma := [edge t u]) (Delta := [leastAt (pathBody s) (unaryArgs u)])
  . apply identityOfEqual
    change Formula.pred .here _ = Formula.pred .here _
    congr 1
    funext z v
    cases v with
    | here => exact (instantiateWeaken t u).symm
    | there v => cases v with
      | here => rfl
      | there no => cases no
  . simp only [Formula.replace, Replacement.mapTerms, Replacement.single]
    rw [pathRecursiveInstance, leastOpen]
    exact .id

/-- A local chain definition captures the outer recursive predicate. -/
def nestedBody : Operator S N P G [] := leastAt (chainBody (.here : Slot ([] :: P) [])) noArgs

theorem nestedPositive : Positive (nestedBody (S := S) (N := N) (P := P) (G := G)) :=
  Variance.leastAt (.plus (.fixed _) (.tensor (.active _ _ rfl) (.inactive _ _ rfl))) noArgs

theorem nestedFixedPoint :
    CutFree h [(fill (nestedBody (S := S) (N := N) (P := P) (G := G)) (least nestedBody)).openArguments noArgs]
      (leastAt nestedBody noArgs) /\
    CutFree h [leastAt (nestedBody (S := S) (N := N) (P := P) (G := G)) noArgs]
      ((fill nestedBody (least nestedBody)).openArguments noArgs) :=
  nestedPositive.fixedPoint h noArgs

def constantBody (i : Slot P []) : Operator S N P G [] := .pred (.there i) noArgs

theorem constantPositive (i : Slot P []) : Positive (constantBody (S := S) (N := N) (G := G) i) :=
  .inactive _ _ rfl

def wrapped (i : Slot P []) : Formula S N P G := leastAt (constantBody i) noArgs

theorem constantFill (i : Slot P []) (value : Formula S N P G) : fill (constantBody i) value = .pred i noArgs := by
  change Formula.pred i _ = Formula.pred i _
  congr 1
  funext s v
  cases v

theorem wrap (i : Slot P []) : CutFree h [.pred i noArgs] (wrapped i) := by
  have proof := (constantPositive (S := S) (N := N) (G := G) i).constructor h noArgs
  rw [constantFill, openNil] at proof
  exact proof

theorem unwrap (i : Slot P []) : CutFree h [wrapped i] (.pred i noArgs) := by
  have proof := (constantPositive (S := S) (N := N) (G := G) i).unfold h noArgs
  rw [constantFill, openNil] at proof
  exact proof

theorem noInductiveDiscard : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [wrapped .here] (.fixed .one)) := by
  intro p
  apply Quantified.Examples.noDiscard (S := S) (N := N)
  have result := Derives.cut rfl ((wrap (h := History.predicate [] .empty) .here).ofCutFree .full) p
  exact result

theorem noInductiveDuplication : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [wrapped .here] (.tensor (wrapped .here) (wrapped .here))) := by
  intro p
  apply Quantified.Examples.noDuplication (S := S) (N := N)
  have unpack : Provable (S := S) (N := N) (.predicate [] .empty)
      [.tensor (wrapped .here) (wrapped .here)]
      (.tensor (.pred .here noArgs) (.pred .here noArgs)) :=
    .tensorL (.tensorR ((unwrap .here).ofCutFree .full) ((unwrap .here).ofCutFree .full))
  exact .cut rfl ((wrap .here).ofCutFree .full) (.cut rfl p unpack)

theorem normalizeInductiveCut (i : Slot P []) : CutFree h [.pred i noArgs] (.pred i noArgs) :=
  cutElimination (.cut rfl ((wrap i).ofCutFree .full) ((unwrap i).ofCutFree .full))

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Examples
