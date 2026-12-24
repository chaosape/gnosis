import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Soundness
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.CompletenessBoundary
import Lucifer.HigherOrder.Nominal.Scoped.BagModel

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

def token : Formula S N G :=
  .atom { name := 0, arity := 0, domain := Fin.elim0 } (fun i => nomatch i)

def listBody (a : Formula S N K) : Body S N K K :=
  .plus (.fixed .one) (.tensor (.fixed a) (.recur (identitySubstitution K)))

theorem listNil (w : World S N G) (a : Formula S N K) (args : Substitution S K G) :
    CutFree w [] (.mu (listBody a) args) := .muR (.plusR1 .oneR)

theorem listCons (w : World S N G) (a : Formula S N K) (args : Substitution S K G) :
    CutFree w [substituteFormula args a, .mu (listBody a) args] (.mu (listBody a) args) :=
  .muR (.plusR2 (.tensorR .id .id))

theorem listBuild (w : World S N G) (a : Formula S N K) (args : Substitution S K G) (n : Nat) :
    CutFree w (List.replicate n (substituteFormula args a)) (.mu (listBody a) args) := by
  induction n with
  | zero => exact listNil w a args
  | succ n ih => exact .muR (.plusR2 (.tensorR (Gamma := [substituteFormula args a]) .id ih))

theorem emptyRecursion (w : World S N G) (args : Substitution S K G) :
    CutFree w [.mu (.recur (identitySubstitution K)) args] .zero :=
  .muL (I := .zero) .id (fun _ => .refl _) .id

/-- An invariant can contain a fixed point itself; it is not required to be
    a formula in the old language or smaller than the inductive definition. -/
theorem seedInduction (w : World S N G) (a : Formula S N K) (args : Substitution S K G) :
    CutFree w [.mu (.plus (.fixed a) (.recur (identitySubstitution K))) args] (substituteFormula args a) := by
  apply Derives.muL (I := a) _ (fun _ => .refl _) .id
  simpa only [Body.fill, substituteFormulaIdentity] using
    (Derives.plusL .id .id : CutFree (parameterWorld K) [.plus a a] a)

theorem seedFold (w : World S N G) (a : Formula S N K) (args : Substitution S K G) :
    CutFree w [substituteFormula args a] (.mu (.plus (.fixed a) (.recur (identitySubstitution K))) args) := .muR (.plusR1 .id)

theorem genericEmpty (w : World S N G) (s : Ty S.arity) (allowed : List.Mem s N) (args : Substitution S K G) :
    CutFree w [.mu (.nabla s allowed (.recur (Quantified.weakeningSubstitution s))) args] .zero :=
  .muL (I := .zero) (.nablaL .zeroL) (fun _ => .refl _) .id

theorem consistency (hist : Scoped.History S N G) : Not (Provable (World.base hist) [] .zero) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  exact soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) Lucifer.Nominal.Bag.empty rfl

theorem noDiscard (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] .one) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) (Lucifer.Nominal.Bag.single 0)
  rw [interpContextSingleton (scopedBagModel S N) (token : Formula S N G) env] at valid
  have impossible := congrArg (fun b : Lucifer.Nominal.Bag => b.count 0) (valid rfl)
  contradiction

theorem noDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [token] (.tensor token token)) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) (Lucifer.Nominal.Bag.single 0)
  rw [interpContextSingleton (scopedBagModel S N) (token : Formula S N G) env] at valid
  let .intro x (.intro y (.intro join (.intro hx hy))) := valid rfl
  change x = Lucifer.Nominal.Bag.single 0 at hx
  change y = Lucifer.Nominal.Bag.single 0 at hy
  subst x
  subst y
  have impossible := congrArg (fun b : Lucifer.Nominal.Bag => b.count 0) join
  contradiction

/-- Eliminate a genuinely present cut between list construction and a client. -/
theorem listUse (w : World S N G) (a : Formula S N K) (args : Substitution S K G) (n : Nat)
    {d c} (client : CutFree w (.mu (listBody a) args :: d) c) :
    CutFree w (List.replicate n (substituteFormula args a) ++ d) c :=
  cutAdmissible (listBuild w a args n) client

theorem seedNested (w : World S N G) (b : Body S N K K) (args : Substitution S K G) :
    CutFree w [.mu (.plus (.fixed (definition b)) (.recur (identitySubstitution K))) args] (.mu b args) :=
  seedInduction w (definition b) args

theorem noEmptyRecursion (hist : Scoped.History S N G) (args : Substitution S K G) :
    Not (Provable (World.base hist) [] (.mu (.recur (identitySubstitution K)) args)) := by
  intro p
  exact consistency hist (.cut rfl p ((emptyRecursion _ args).ofCutFree .full))

end Lucifer.HigherOrder.Nominal.Inductive.Kernel
