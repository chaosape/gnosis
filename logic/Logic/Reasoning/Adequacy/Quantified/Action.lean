import Logic.Reasoning.Specification.Indexed.Action
import Logic.Reasoning.Adequacy.Quantified.Terms

/-! Computational correspondence for arbitrary open terms. The
environment can be an explicit vector, a pending weakening, a lift,
a composition or a concatenation of arguments and captures. -/
namespace Logic.Reasoning.Adequacy.Quantified.Action

open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Logic.HigherOrder.Quantified (composeSubstitution weakeningSubstitution)
open Specification.Indexed Specification.Indexed.Action
open BinderTrial (Bits)
open Higher.Horn (ask)

variable {S : Logic.HigherOrder.Signature} {G D E K : List (Ty S.arity)}
  {a b : Ty S.arity} {e f : Bits}

local notation "Tm" => Logic.HigherOrder.Term
local notation "Va" => Logic.HigherOrder.Var
local notation "Su" => Logic.HigherOrder.Substitution

def Realizes (e : Bits) (sigma : Su S G D) :=
  forall {s} (i : Va G s), Eval (lookup e (data i)) (data (sigma i))

def Renames (S : Logic.HigherOrder.Signature) {G D : List (Ty S.arity)}
    (e : Bits) (r : Logic.HigherOrder.Renaming G D) :=
  Realizes (S := S) e (fun i => Logic.HigherOrder.Term.var (r i))

theorem reindex {r : Logic.HigherOrder.Renaming G D} (h : Renames S e r) (a : Ty S.arity) :
    Renames S (under e) (r.lift a) := by
  intro t i
  cases i with
  | here => exact .keep
  | there j =>
    exact .lift (h j) (.variableAt (.weaken (i := data (r j))))

theorem renameTerm {r : Logic.HigherOrder.Renaming G D} (h : Renames S e r) (t : Tm S G a) :
    Eval (run e (data t)) (data (rename r t)) := by
  induction t generalizing D e with
  | var i => exact .variableAt (h i)
  | const => exact .constant
  | app _ _ ih jh => exact .application (ih h) (jh h)
  | lam _ ih => exact .lambda (ih (reindex h _))

theorem shiftTerm (s : Ty S.arity) (t : Tm S G a) :
    Eval (run shift (data t)) (data (weaken s t)) :=
  renameTerm (r := Logic.HigherOrder.Var.there) (D := s :: G) (fun {_} i => .weaken (i := data i)) t

theorem lift {sigma : Su S G D} (h : Realizes e sigma) (s : Ty S.arity) :
    Realizes (under e) (sigma.lift s) := by
  intro t i
  cases i with
  | here => exact .keep
  | there j => exact .lift (h j) (shiftTerm s (sigma j))

theorem runTerm {sigma : Su S G D} (h : Realizes e sigma) (t : Tm S G a) :
    Eval (run e (data t)) (data (Logic.HigherOrder.subst sigma t)) := by
  induction t generalizing D e with
  | var i => exact .variableAt (h i)
  | const => exact .constant
  | app _ _ ih jh => exact .application (ih h) (jh h)
  | lam _ ih => exact .lambda (ih (lift h _))

def table (sigma : Su S G D) := data (X := Su S G D) (@sigma)

theorem transform {sigma : Su S G D} (h : Realizes e sigma) (ts : Su S K G) :
    Eval (many e (table ts)) (table (composeSubstitution ts sigma)) := by
  induction K with
  | nil => exact .none
  | cons a K ih =>
    exact .more (runTerm h (ts .here)) (ih (fun i => ts (.there i)))

theorem appendEnv {sigma : Su S G D} (h : Realizes e sigma) (ts : Su S K D) :
    Realizes (Specification.Indexed.Action.append (table ts) e) (appendSubstitution ts sigma) := by
  induction K with
  | nil => exact fun {_} i => .empty (h i)
  | cons a K ih =>
    intro t i
    cases i with
    | here => exact .prefixHead
    | there j => exact .prefixTail (ih (fun i => ts (.there i)) j)

theorem empty : Realizes (S := S) (G := G) unitEnv Logic.HigherOrder.Term.var :=
  fun {_} i => .identity (i := data i)

theorem weakening (s : Ty S.arity) : Realizes (S := S) (G := G) shift (weakeningSubstitution s) :=
  fun {_} i => .weaken (i := data i)

theorem plug (u : Tm S G a) : Realizes (single (data u)) (Logic.HigherOrder.Substitution.single u) := by
  intro t i
  cases i with
  | here => exact .head
  | there j => exact .tail (.identity (i := data j))

theorem chain {sigma : Su S G D} {tau : Su S D E}
    (h : Realizes e sigma) (k : Realizes f tau) :
    Realizes (compose e f) (composeSubstitution sigma tau) :=
  fun {_} i => .chain (h i) (runTerm k (sigma i))

theorem manyBinders {sigma : Su S G D} (h : Realizes e sigma) (K : List (Ty S.arity)) :
    exists y, Eval (wrap (data K) e) y /\ Realizes y (underArguments K sigma) := by
  induction K with
  | nil => exact Exists.intro e (And.intro .base h)
  | cons a K ih =>
    cases ih; rename_i u hu
    exact Exists.intro (under u) (And.intro (.step hu.1) (lift hu.2 a))

theorem tableAt (sigma : Su S G D) (i : Va G a) :
    Eval (lookup (Specification.Indexed.Action.append (table sigma) unitEnv) (data i))
      (data (sigma i)) := by
  induction i with
  | here => exact .prefixHead
  | there v ih => exact .prefixTail (ih (fun i => sigma (.there i)))

def explicit (sigma : Su S G D) := Specification.Indexed.Action.append (table sigma) unitEnv

theorem realizesTable (sigma : Su S G D) : Realizes (explicit sigma) sigma :=
  fun {_} i => tableAt sigma i

def Computes (m : RMode) (z y : Bits) :=
  Higher.Derives m [] (ask program (Higher.Horn.Algebra.pair z y))

theorem exactResult {m : RMode} {z x : Bits} (h : Eval z x) (y : Bits) :
    Computes m z y <-> y = x := by
  rw [Computes, eval_iff]
  exact Iff.intro (fun p => functional p h) (fun p => by rw [p]; exact h)

theorem subst_iff {m : RMode} (sigma : Su S G D) (t : Tm S G a) (y : Bits) :
    Computes m (run (explicit sigma) (data t)) y <->
      y = data (Logic.HigherOrder.subst sigma t) :=
  exactResult (runTerm (realizesTable sigma) t) y

theorem instantiate_iff {m : RMode} (t : Tm S (a :: G) b) (u : Tm S G a) (y : Bits) :
    Computes m (run (single (data u)) (data t)) y <->
      y = data (Logic.HigherOrder.instantiate t u) :=
  exactResult (runTerm (plug u) t) y

theorem composition_iff {m : RMode} (sigma : Su S G D) (tau : Su S D E) (t : Tm S G a) (y : Bits) :
    Computes m (run (compose (explicit sigma) (explicit tau)) (data t)) y <->
      y = data (Logic.HigherOrder.subst tau (Logic.HigherOrder.subst sigma t)) := by
  rw [substComposition]
  exact exactResult (runTerm (chain (realizesTable sigma) (realizesTable tau)) t) y

end Logic.Reasoning.Adequacy.Quantified.Action
