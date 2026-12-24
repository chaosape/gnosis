import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Examples
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRules
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedSemantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
open Kernel.Predicate (Slot)
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

/-- X = mu Y. (seed + X) + Y uses both recursive identities. -/
def seeded (a : Kernel.Formula S N K) : Kernel.Predicate.Definition S N [K] K K :=
  .plus (.fixed (.plus (.fixed a) (.hole .here (identitySubstitution K)))) (.recur (identitySubstitution K))

theorem seededAccepted (a : Kernel.Formula S N K) : acceptedBody (seeded a) = true := rfl

def seededResult (a : Kernel.Formula S N K) : Formula S N K :=
  result (seeded a) (seededAccepted a) (identitySubstitution K)

theorem seededCompiled (a : Kernel.Formula S N K) :
    compile (seeded a) (identitySubstitution K) = some (seededResult a) := rfl

theorem seededBuild (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (seededResult a)) := by
  apply Derives.muR
  simp only [joint, Nested.Slots.join]
  exact .muR (.plusR1 (.plusR1 .id))

/-- Source induction is enough: the local fixed point is discharged with the
    same invariant, without inserting its rules into the target calculus. -/
theorem seededStep (a : Kernel.Formula S N K) :
    CutFree (parameterWorld K)
      [Template.instantiate (Single.singleAssignment (Single.embed a)) (.mu (seeded a) (identitySubstitution K))]
      (Single.embed a) := by
  refine Derives.muL (I := Single.singleAssignment (Single.embed a)) ?_ (fun _ => .refl _) ?_
  . intro J i
    cases i with
    | here =>
      change CutFree (parameterWorld K)
        [.plus (.plus (Single.embed a) (substituteFormula (identitySubstitution K) (Single.embed a)))
          (substituteFormula (identitySubstitution K) (Single.embed a))] (Single.embed a)
      rw [substituteFormulaIdentity]
      exact .plusL (.plusL .id .id) .id
    | there j => nomatch j
  . change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) (Single.embed a)] (Single.embed a)
    rw [substituteFormulaIdentity]
    exact .id

theorem seededEliminate (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (seededResult a)] (substituteFormula args (Single.embed a)) :=
  instantiateProof (sourceInduction (seeded a) (seededAccepted a) (identitySubstitution K) (Single.embed a) (seededStep a)) w args

/-- The source-level application theorem consumes its selected occurrence
    and preserves two identical residual assumptions. -/
theorem seededUse (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [seededResult a, c, c] (.tensor (Single.embed a) (.tensor c c)) := by
  have p : Provable (parameterWorld K) [seededResult a] (substituteFormula (identitySubstitution K) (seededResult a)) := by
    rw [substituteFormulaIdentity]
    exact .id
  have q : Provable (parameterWorld K)
      (substituteFormula (identitySubstitution K) (Single.embed a) :: [c,c]) (.tensor (Single.embed a) (.tensor c c)) := by
    rw [substituteFormulaIdentity]
    exact .tensorR .id (.tensorR .id .id)
  exact applyResult (seeded a) (seededAccepted a) (identitySubstitution K) (Single.embed a)
    (identitySubstitution K) p ((seededStep a).ofCutFree .full) q

theorem seededNoDiscard (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [seededResult Kernel.token] .one) := by
  intro bad
  have p := seededBuild (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p
  exact noDiscard hist (.cut rfl (p.ofCutFree .full) bad)

theorem seededNoDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [seededResult Kernel.token]
      (.tensor (seededResult Kernel.token) (seededResult Kernel.token))) := by
  intro bad
  have p := seededBuild (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  have q := seededEliminate (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p q
  exact noDuplication hist (.cut rfl (p.ofCutFree .full)
    (.cut rfl bad (.tensorL (.tensorR (q.ofCutFree .full) (q.ofCutFree .full)))))

/-- The inner predicate is nullary while the outer predicate is unary. The
    existential quantifier supplies the outer call's argument locally. -/
def heterogeneousBody (s : Ty S.arity) (a : Kernel.Formula S N []) :
    Kernel.Predicate.Definition S N [[s]] [] [] :=
  .plus (.fixed (.plus (.fixed a) (.ex s (.hole .here (identitySubstitution [s]))))) (.recur (identitySubstitution []))

theorem heterogeneousAccepted (s : Ty S.arity) (a : Kernel.Formula S N []) :
    acceptedBody (heterogeneousBody s a) = true := rfl

theorem heterogeneousBuild (s : Ty S.arity) (a : Kernel.Formula S N []) :
    CutFree (parameterWorld [s]) [substituteFormula (show Substitution S [] [s] from fun v => nomatch v) (Single.embed a)]
      (result (heterogeneousBody s a) (heterogeneousAccepted s a) (fun v => nomatch v)) :=
  by
    apply Derives.muR
    apply Derives.muR
    apply Derives.plusR1
    apply Derives.plusR1
    change CutFree _ [substituteFormula _ (Single.embed a)] (substituteFormula _ (Single.embed a))
    have same : @Eq (Substitution S [] [s]) (Quantified.composeSubstitution
        (Quantified.composeSubstitution (identitySubstitution []) (show Substitution S [] [s] from fun v => nomatch v))
        (identitySubstitution [s])) (fun {A} v => nomatch v) := by
      funext A v
      nomatch v
    rw [same]
    exact .id

/-- The previously rejected captured example is accepted by this pass. -/
def unseeded : Kernel.Predicate.Definition S N [K] K K :=
  .plus (.fixed (.hole .here (identitySubstitution K))) (.recur (identitySubstitution K))

theorem unseededAccepted : acceptedBody (unseeded : Kernel.Predicate.Definition S N [K] K K) = true := rfl

theorem unseededSource : source (unseeded : Kernel.Predicate.Definition S N [K] K K) unseededAccepted (identitySubstitution K) =
    Kernel.Predicate.Family.nested := by
  unfold source Kernel.Predicate.Family.nested
  congr 1
  funext J i
  cases i with
  | here => rfl
  | there j => nomatch j

theorem unseededEmpty (M : Scoped.SupportedModel S N) (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    Not (interp M (result unseeded unseededAccepted (identitySubstitution K)) env r) := by
  rw [<- agreement, resultMeaning, unseededSource]
  exact Kernel.Predicate.Family.nestedEmpty M env r

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
