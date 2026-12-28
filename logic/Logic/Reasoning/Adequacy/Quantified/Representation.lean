import Logic.Reasoning.Adequacy.Quantified.Replay
import Logic.Reasoning.Specification.Indexed.Reuse

/-! The entire typed certificate language has literal quotations in R.
The theorem about equality below is at a fixed type, which for evidence
includes the whole expected claim. It does not identify convertible
terms with identical syntax. -/

namespace Logic.Reasoning.Adequacy.Quantified

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness

open BinderTrial Specification.Indexed
open Specification.Propositional.Internal (count count_num)
variable {S : Logic.HigherOrder.Signature} {N : List (Ty S.arity)}
  {P : List (List (Ty S.arity))} {G : List (Ty S.arity)}

def tree : Code -> Bits
  | .nat n => leaf n
  | .pair l r => fork (tree l) (tree r)

def recover : Bits -> Code
  | .tip => .nat 0
  | .pair .tip n => .nat (count n)
  | .pair (.pair _ x) y => .pair (recover x) (recover y)

theorem recover_tree (x : Code) : recover (tree x) = x := by
  induction x with
  | nat n => exact congrArg Code.nat (count_num n)
  | pair x y l r => exact congr (congrArg Code.pair l) r

variable {X : Type} [Codec X]

def data (x : X) := tree (put x)
def quoteR (x : X) := Higher.Horn.encode (V := []) (data x)

theorem read_quote (x : X) :
    get (X := X) (recover (Higher.Horn.read (quoteR x))) = some x := by
  rw [quoteR, Higher.Horn.read_encode, data, recover_tree, roundTrip]

theorem literal_iff {mode : RMode} (x y : X) :
    Higher.Derives mode [] (.eq (quoteR x) (quoteR y)) <-> x = y := by
  constructor
  next =>
    intro h
    have k := (Higher.Horn.code_eq_iff (data x) (data y)).mp h
    apply Option.some.inj
    rw [<- read_quote x, <- read_quote y, quoteR, quoteR, k]
  next => intro h; subst y; exact .same _ _

theorem claim_iff {mode : RMode} (c k : Claim S) :
    Higher.Derives mode [] (.eq (quoteR c) (quoteR k)) <-> c = k :=
  literal_iff c k

theorem evidence_iff {mode : RMode} {c : Claim S} (t u : Evidence c) :
    Higher.Derives mode [] (.eq (quoteR t) (quoteR u)) <-> t = u :=
  literal_iff t u

theorem reuseCons (a : Binding.Formula S N P G) (g : Bits) :
    Reuse (fork (data a) g) <-> reusableFormula a = true /\ Reuse g := by
  constructor
  next =>
    intro h
    cases a with
    | fixed a =>
      cases a <;> cases h <;> exact And.intro rfl (by assumption)
    | _ => cases h <;> exact And.intro rfl (by assumption)
  next =>
    intro h
    have k := (reusableFormula_iff a).mp h.1
    cases k with
    | inl boxed =>
      cases boxed; rename_i b e
      subst a
      exact .bang (data b) _ h.2
    | inr fact =>
      cases fact; rename_i f e
      subst a
      cases f with
      | equal => exact .equal _ _ h.2
      | fresh => exact .fresh _ _ h.2

theorem reusableInR (g : Binding.Quantified.Context S N P G) :
    Higher.Derives .free [] (Higher.Horn.ask reuseProgram (data g)) <->
      Binding.Quantified.Reusable g := by
  rw [Specification.Indexed.reuse_iff, <- reusable_iff]
  induction g with
  | nil => exact Iff.intro (fun _ => rfl) (fun _ => .nil)
  | cons a g ih =>
    change Reuse (fork (data a) (data g)) <-> (reusableFormula a && reusable g) = true
    rw [reuseCons, ih, Bool.and_eq_true]

end Logic.Reasoning.Adequacy.Quantified
