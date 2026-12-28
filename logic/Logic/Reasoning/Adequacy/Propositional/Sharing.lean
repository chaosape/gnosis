import Logic.Reasoning.Adequacy.Propositional.Expressions
import Logic.Reasoning.Specification.Propositional.Internal.Sharing

/-! Correspondence for the actual premises and conclusions of sharedTensor
and looseTensor. Neither internal tensor theorem is used in this proof. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Logic.Certificate.CutElimination
open Logic (Context Mode)
variable {m : Mode} {g l r d : Context} {a b : Logic.Formula} {i j n : Nat}

def quoteG : Context -> Bits
  | [] => tip
  | c :: h => pushF (qF c) (quoteG h)

theorem eval_quote (g : Context) : evalG (quoteG g) = g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    change slF (qF c) :: evalG (quoteG g) = c :: g
    rw [formula_round, ih]

theorem eval_num (n : Nat) : evalN (num n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem liftCore {x : Bits} (p : Holds x) : Proves x :=
  Higher.Horn.sound (groundRules extended .free (V := []) []).1 p

theorem loads (g : Context) : Proves (loadG (quoteG g) (qG g)) := by
  induction g with
  | nil => exact groundSteps.loadNil
  | cons a g ih => exact groundSteps.loadCons _ _ _ ih

theorem loadsCat (g d : Context) :
    Proves (loadG (cat (quoteG g) (quoteG d)) (qG (g ++ d))) :=
  groundSteps.loadApp _ _ _ _ _ (loads g) (loads d) (liftCore (qAppend g d))

theorem values (n : Nat) : Proves (valueN (num n) (num n)) := by
  induction n with
  | zero => exact groundSteps.valZero
  | succ n ih => exact groundSteps.valNext _ _ ih

theorem costValue (d : Context) (k : Nat) {x : Bits} (p : Proves (valueN x (num k))) :
    Proves (valueN (cost (quoteG d) x) (num (k + 2 * d.length + 1))) := by
  induction d generalizing x k with
  | nil => exact groundSteps.valExit _ _ (groundSteps.valNext _ _ p)
  | cons c d ih =>
    rw [List.length_cons, Nat.mul_succ, show k + (2 * d.length + 2) + 1 =
      (k + 2) + 2 * d.length + 1 by omega]
    exact groundSteps.valMore _ _ _ _ (ih (k+2)
      (groundSteps.valNext _ _ (groundSteps.valNext _ _ p)))

def sharedCost (i j : Nat) (d : Context) : Bits :=
  cost (quoteG d) (next (peak (num i) (num j)))

theorem sharedCost_value (i j : Nat) (d : Context) :
    Proves (valueN (sharedCost i j d) (num (max i j + 2 * d.length + 2))) := by
  have h := groundSteps.valPeak _ _ _ _ _ (values i) (values j) (liftCore (maxIntro i j))
  have k := costValue d (max i j + 1) (groundSteps.valNext _ _ h)
  rwa [show max i j + 1 + 2 * d.length + 1 = max i j + 2 * d.length + 2 by omega] at k

theorem budget_iff {x : Bits} (value : Proves (valueN x (num n))) :
    Proves (budget (qM m) x (cat (quoteG g) (quoteG d)) (qF a)) <->
      Within m n (g ++ d) a := by
  constructor
  next =>
    intro h
    have v : evalN x = count (num n) := Higher.Horn.sound standardClosed value
    have p : Within (slMode (qM m)) (evalN x)
        (evalG (quoteG g) ++ evalG (quoteG d)) (slF (qF a)) :=
      Higher.Horn.sound standardClosed h
    rwa [mode_round, v, count_num, eval_quote, eval_quote, formula_round] at p
  next =>
    intro h
    exact groundSteps.start _ _ _ _ _ _ (loadsCat g d) value (liftCore (bound_iff.mpr h))

theorem input_iff :
    Proves (budget (qM m) (num n) (cat (quoteG g) (quoteG d)) (qF a)) <->
      Within m n (g ++ d) a := budget_iff (values n)

theorem output_iff :
    Proves (budget (qM m) (sharedCost i j d) (cat (quoteG g) (quoteG d))
      (times (qF a) (qF b))) <->
      Within m (max i j + 2 * d.length + 2) (g ++ d) (.tensor a b) :=
  budget_iff (a := .tensor a b) (sharedCost_value i j d)

theorem split_iff :
    Proves (equiv (quoteG g) (cat (quoteG l) (quoteG r))) <-> g.Perm (l ++ r) := by
  constructor
  next =>
    intro h
    have p : (evalG (quoteG g)).Perm (evalG (quoteG l) ++ evalG (quoteG r)) :=
      Higher.Horn.sound standardClosed h
    rwa [eval_quote, eval_quote, eval_quote] at p
  next =>
    intro h
    cases qPerm h; rename_i w hw
    exact groundSteps.reorder _ _ _ _ _ (loads g) (loadsCat l r) (liftCore hw)

def Shared (d : Context) := Higher.Derives .free [] (ask boxedLists (quoteG d))

theorem shared_iff : Shared d <-> Logic.Reusable d := by
  constructor
  next =>
    intro h
    have law : Closed boxedLists (fun x : Bits => Logic.Reusable (evalG x)) := by
      refine And.intro ?_ ?_
      next => intro a ma; cases ma
      intro a x ih c mem
      change List.Mem c ((.bang (slF a)) :: evalG x) at mem
      cases mem with
      | head => exact Exists.intro _ rfl
      | tail _ m => exact ih m
    have p : Logic.Reusable (evalG (quoteG d)) := Higher.Horn.sound law h
    rwa [eval_quote] at p
  next =>
    intro h
    have close := groundRules boxedLists .free (V := []) []
    induction d with
    | nil => exact close.1
    | cons c d ih =>
      cases h List.mem_cons_self; rename_i b e
      subst c
      exact close.2 (qF b) (quoteG d) (ih h.tail)

open Higher.Subst

theorem witness (u v w : Code []) (h : Higher.Derives .free [] (loose u v w)) :
    exists i : Bits, Proves (budget (read u) i (read v) (read w)) := by
  let body := query extended (budget (up u) v0 (up v) (up w))
  have k : exists t : Code [], Higher.Forces Higher.trivialModel () (push t empty) body :=
    h.soundness Higher.trivialModel () empty (by intro _ mem; cases mem)
  cases k; rename_i t p
  have q : Higher.Forces Higher.trivialModel () empty (body.openAt t) := by
    apply Eq.mpr (Higher.Forces.openAt (M := Higher.trivialModel) () empty t body)
    have eq : image empty t = t := by
      have e : (empty : Higher.Subst [] []) = Assignment.identity [] := by funext _ j; cases j
      rw [e, image_id]
    rw [eq]
    exact p
  change Higher.Forces Higher.trivialModel () empty (query extended
    (budget (image (inst t) (up u)) t (image (inst t) (up v)) (image (inst t) (up w)))) at q
  rw [openUp, openUp, openUp] at q
  refine Exists.intro (read t) ((Higher.Horn.exact_iff _ _ _).mpr ?_)
  intro P law
  have obs := Higher.Horn.reflect law (t := budget u t v w) q
  have fork (a b : Code []) : read (pair a b) = Bits.pair (read a) (read b) := rfl
  unfold budget at obs
  rw [fork, fork, fork, fork, show read (num 18) = num 18 from read_encode (num 18)] at obs
  exact obs

/-- Reflect the existential by interpreting its witness in the separating
model. No assumption that arbitrary terms are unary numerals is needed. -/
theorem loose_iff :
    Higher.Derives .free (V := []) [] (loose (encode (qM m))
      (encode (cat (quoteG g) (quoteG d))) (encode (qF a))) <->
    Logic.Derives m (g ++ d) a := by
  rw [<- within_iff]
  constructor
  next =>
    intro h
    have k := witness _ _ _ h
    rw [read_encode, read_encode, read_encode] at k
    cases k; rename_i t q
    have obs : Within (slMode (qM m)) (evalN t)
        (evalG (cat (quoteG g) (quoteG d))) (slF (qF a)) := Higher.Horn.sound standardClosed q
    rw [mode_round, formula_round] at obs
    change Within m (evalN t) (evalG (quoteG g) ++ evalG (quoteG d)) a at obs
    rw [eval_quote, eval_quote] at obs
    exact Exists.intro _ obs
  next =>
    intro h
    cases h; rename_i n p
    exact hide (n := encode (num n)) (input_iff.mpr p)

end Logic.Reasoning.Specification.Propositional.Internal
