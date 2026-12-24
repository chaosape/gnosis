import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateAssignment

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- A candidate-valued expression is natural in every target-world action.
    The formula interpretation below is built structurally from these objects. -/
structure Expression (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) where
  eval : {Q H : _} -> {k : History S N Q H} -> Assignment k P G -> Saturated k
  natural : forall {Q R H J} {k : History S N Q H} {l : History S N R J}
    (e : Assignment k P G) (m : Action k l), eval (e.transport m) = (eval e).reindex m

namespace Expression
variable {P G Q R H J} {k : History S N Q H} {l : History S N R J}

def atom (a : Formula S N P G) : Expression S N P G where
  eval := fun e => proofCandidate (e.apply a)
  natural := by
    intro Q R H J k l e m
    apply Saturated.ext
    funext T L v n g
    change CutFree v g (n.apply ((e.transport m).apply a)) = CutFree v g ((m.compose n).apply (e.apply a))
    rw [Assignment.applyTransport, Action.applyComposition]

def slot {K} (i : Inductive.Kernel.Predicate.Slot P K) (args : Substitution S K G) : Expression S N P G where
  eval := fun e => (e.values i).reindex (Action.arguments _ (composeSubstitution args e.terms))
  natural := by
    intro Q R H J k l e m
    change ((e.values i).reindex (m.liftArguments K)).reindex
      (Action.arguments l (composeSubstitution args (composeSubstitution e.terms m.terms))) = _
    rw [Saturated.reindexComposition, Saturated.reindexComposition, Action.argumentsComposition]
    rw [Inductive.Positive.argsComposition]

def unit : Expression S N P G where
  eval := fun _ => Candidates.unit
  natural := by intro Q R H J k l e m; apply Saturated.ext; exact (closeReindex m empty).symm

def bottom : Expression S N P G where
  eval := fun _ => Candidates.bottom
  natural := by intro Q R H J k l e m; apply Saturated.ext; exact (closeReindex m (fun _ _ _ => False)).symm

def greatest : Expression S N P G where
  eval := fun _ => Candidates.greatest
  natural := by intro Q R H J k l e m; rfl

def tensor (a b : Expression S N P G) : Expression S N P G where
  eval := fun e => (a.eval e).tensor (b.eval e)
  natural := by
    intro Q R H J k l e m
    rw [a.natural, b.natural]
    apply Saturated.ext
    exact closeReindex m (product (a.eval e).predicate (b.eval e).predicate)

def plus (a b : Expression S N P G) : Expression S N P G where
  eval := fun e => (a.eval e).plus (b.eval e)
  natural := by
    intro Q R H J k l e m
    rw [a.natural, b.natural]
    apply Saturated.ext
    exact closeReindex m (union (a.eval e).predicate (b.eval e).predicate)

def conj (a b : Expression S N P G) : Expression S N P G where
  eval := fun e => (a.eval e).conj (b.eval e)
  natural := by intro Q R H J k l e m; rw [a.natural, b.natural]; rfl

def bang (a : Expression S N P G) : Expression S N P G where
  eval := fun e => (a.eval e).bang
  natural := by
    intro Q R H J k l e m
    rw [a.natural]
    apply Saturated.ext
    exact closeReindex m (reusable (a.eval e).predicate)

def lolli (a b : Expression S N P G) : Expression S N P G where
  eval := fun e => (a.eval e).lolli (b.eval e)
  natural := by
    intro Q R H J k l e m
    rw [a.natural, b.natural]
    apply Saturated.ext
    apply Eq.trans (b := @close S N R J l (reindex m (arrow (a.eval e).predicate (b.eval e).predicate)))
    . change @Eq (Predicate l) (close (arrow ((a.eval e).reindex m).predicate ((b.eval e).reindex m).predicate)) _
      apply congrArg (fun x : Predicate l => @close S N R J l x)
      funext T L v n g
      simp only [arrow, Saturated.reindex, Candidates.reindex, Action.associative]
    . exact closeReindex m _

def termFamily {s} (a : Expression S N P (s :: G)) (e : Assignment k P G) : Family (termIndices S N s) k where
  body := fun _ m t => a.eval ((e.transport m).term t)
  transport := by
    intro R T J L l v m n t
    change Term S J s at t
    change a.eval ((e.transport (m.compose n)).term (subst n.terms t)) = _
    rw [<- Assignment.transportComposition, <- Assignment.termTransport, a.natural]

def predicateFamily {K} (a : Expression S N (K :: P) G) (e : Assignment k P G) : Family (predicateIndices S N K) k where
  body := fun _ m p => a.eval ((e.transport m).predicate p)
  transport := by
    intro R T J L l v m n p
    change Parameter l K at p
    change a.eval ((e.transport (m.compose n)).predicate (p.transport n)) = _
    rw [<- Assignment.transportComposition, <- Assignment.predicateTransport, a.natural]

def all {s} (a : Expression S N P (s :: G)) : Expression S N P G where
  eval := fun e => (termFamily a e).universal
  natural := by
    intro Q R H J k l e m
    apply Saturated.ext
    funext T L v n g
    simp only [Family.universal, every, termFamily, Saturated.reindex, Candidates.reindex,
      Assignment.transportComposition, Action.associative]

def ex {s} (a : Expression S N P (s :: G)) : Expression S N P G where
  eval := fun e => (termFamily a e).existential
  natural := by
    intro Q R H J k l e m
    apply Saturated.ext
    apply Eq.trans (b := @close S N R J l (reindex m (some (termFamily a e))))
    . change @Eq (Predicate l) (close (some (termFamily a (e.transport m)))) _
      apply congrArg (fun x : Predicate l => @close S N R J l x)
      funext T L v n g
      simp only [some, termFamily, Candidates.reindex, Assignment.transportComposition]
    . exact closeReindex m _

def allPred {K} (a : Expression S N (K :: P) G) : Expression S N P G where
  eval := fun e => (predicateFamily a e).universal
  natural := by
    intro Q R H J k l e m
    apply Saturated.ext
    funext T L v n g
    simp only [Family.universal, every, predicateFamily, Saturated.reindex, Candidates.reindex,
      Assignment.transportComposition, Action.associative]

def exPred {K} (a : Expression S N (K :: P) G) : Expression S N P G where
  eval := fun e => (predicateFamily a e).existential
  natural := by
    intro Q R H J k l e m
    apply Saturated.ext
    apply Eq.trans (b := @close S N R J l (reindex m (some (predicateFamily a e))))
    . change @Eq (Predicate l) (close (some (predicateFamily a (e.transport m)))) _
      apply congrArg (fun x : Predicate l => @close S N R J l x)
      funext T L v n g
      simp only [some, predicateFamily, Candidates.reindex, Assignment.transportComposition]
    . exact closeReindex m _
end Expression

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
