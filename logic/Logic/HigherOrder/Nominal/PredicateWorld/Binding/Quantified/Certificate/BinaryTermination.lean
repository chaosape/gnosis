import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConstructorTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SweepStability

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Binary rule contexts run their two premises in parallel without adding
    a cut. Cut-free sweep stability makes their stopping behavior compositional. -/
structure BinarySweep (h : History S N P G) (g d out : Context S N P G)
    (a b c : Formula S N P G) where
  apply : Tree .full h g a -> Tree .full h d b -> Tree .full h out c
  hasCut : forall p q, (apply p q).hasCut = (p.hasCut || q.hasCut)
  sweep : forall p q, (apply p q).sweep.val = apply p.sweep.val q.sweep.val

theorem BinarySweep.reduce {g d out a b c} (u : BinarySweep h g d out a b c)
    (p : Tree .full h g a) (q : Tree .full h d b) (fuel : Nat) :
    ((u.apply p q).reduce fuel).val = u.apply (p.reduce fuel).val (q.reduce fuel).val := by
  induction fuel generalizing p q with
  | zero => rfl
  | succ fuel ih =>
    rw [Tree.reduceSuccessor, u.sweep, ih, p.reduceSuccessor, q.reduceSuccessor]

theorem BinarySweep.terminates {g d out a b c} (u : BinarySweep h g d out a b c)
    (p : Tree .full h g a) (q : Tree .full h d b) (hp : Terminates p) (hq : Terminates q) :
    Terminates (u.apply p q) := by
  let .intro m hm := hp
  let .intro n hn := hq
  refine .intro (m + n) ?_
  rw [u.reduce, u.hasCut, p.reduceStable m n hm]
  have right : (q.reduce (m + n)).val.hasCut = false := by
    rw [Nat.add_comm m n, q.reduceStable n m hn]
    exact hn
  rw [hm, right]
  rfl

theorem BinarySweep.member {g d out a b c} (u : BinarySweep h g d out a b c)
    (x : Candidates.Saturated h a) (y : Candidates.Saturated h b)
    (p : Tree .full h g a) (q : Tree .full h d b)
    (hp : x.predicate p) (hq : y.predicate q) (accepted : (u.apply p q).check = true) :
    (Candidates.terminatingCandidate h c).predicate (u.apply p q) :=
  .intro accepted (u.terminates p q (x.membersTerminate p hp).2 (y.membersTerminate q hq).2)

namespace BinarySweep

def tensorR {g d a b} : BinarySweep h g d (g ++ d) a b (.tensor a b) :=
  .mk Tree.tensorR (fun _ _ => rfl) (fun _ _ => rfl)
def lolliL {g d a b c} : BinarySweep h g (b :: d) (.lolli a b :: g ++ d) a c c :=
  .mk Tree.lolliL (fun _ _ => rfl) (fun _ _ => rfl)
def withR {g a b} : BinarySweep h g g g a b (.conj a b) :=
  .mk Tree.withR (fun _ _ => rfl) (fun _ _ => rfl)
def plusL {g a b c} : BinarySweep h (a :: g) (b :: g) (.plus a b :: g) c c c :=
  .mk Tree.plusL (fun _ _ => rfl) (fun _ _ => rfl)

end BinarySweep
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
