import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Bundle

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
variable {S : Signature} {N : List (Ty S.arity)} {R P G H K}

abbrev Bodies (S : Signature) (N : List (Ty S.arity)) (R P : List (List (Ty S.arity))) (G : List (Ty S.arity)) :=
  {K : List (Ty S.arity)} -> Slot R K -> Formula S N (R ++ P) (K ++ G)

def substitute (b : Bodies S N R P G) (sigma : Substitution S G H) : Bodies S N R P H :=
  fun i => (b i).substitute (underArguments _ sigma)

def fill (b : Bodies S N R P G) (values : Replacement S N R P G) : Replacement S N R P G :=
  fun i => (b i).replace (Replacement.mapTerms (instantiate values) (captureArguments _ G))

def step (b : Bodies S N R P G) : Formula S N (R ++ P) G :=
  bundle R (fun i => allArguments _ (.lolli (b i) (.pred (Slots.left P i) (formalArguments _ G))))

def leastAt (b : Bodies S N R P G) (i : Slot R K) (args : Substitution S K G) : Formula S N P G :=
  allPredicates R (.lolli (.bang (step b)) (.pred (Slots.left P i) args))

def least (b : Bodies S N R P G) : Replacement S N R P G :=
  fun i => leastAt (substitute b (captureArguments _ G)) i (formalArguments _ G)

def obligation (b : Bodies S N R P G) (values : Replacement S N R P G) : Formula S N P G :=
  bundle R (fun i => allArguments _ (.lolli (fill b values i) (values i)))

theorem stepInstantiate (b : Bodies S N R P G) (values : Replacement S N R P G) :
    (step b).replace (instantiate values) = obligation b values := by
  rw [step, bundleReplace]
  unfold obligation
  congr 1
  funext K i
  rw [allArgumentsReplace]
  change allArguments K (.lolli (fill b values i)
    (((instantiate values (Slots.left P i)).substitute (underArguments K (captureArguments K G))).openArguments
      (formalArguments K G))) = _
  rw [instantiate, Slots.joinLeft, Formula.openRaised]

theorem leastInstance (b : Bodies S N R P G) (values : Replacement S N R P G)
    (i : Slot R K) (args : Substitution S K G) :
    (Formula.lolli (.bang (step b)) (.pred (Slots.left P i) args)).replace (instantiate values) =
      .lolli (.bang (obligation b values)) ((values i).openArguments args) := by
  change Formula.lolli (.bang ((step b).replace (instantiate values)))
    ((instantiate values (Slots.left P i)).openArguments args) = _
  rw [stepInstantiate, instantiate, Slots.joinLeft]

theorem eliminateWithStep {h : History S N P G} (b : Bodies S N R P G)
    (values : Replacement S N R P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [.bang (obligation b values), leastAt b i args] ((values i).openArguments args) := by
  have inst := allPredicatesLeft (h := h) R (.lolli (.bang (step b)) (.pred (Slots.left P i) args)) values
  rw [leastInstance] at inst
  have app : CutFree h [.lolli (.bang (obligation b values)) ((values i).openArguments args), .bang (obligation b values)]
      ((values i).openArguments args) := .lolliL .id .id
  exact .exchange (.swap _ _ []) (cutAdmissible inst app)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
