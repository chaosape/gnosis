import Logic.Reasoning.Declarations.JointRecursion
import Logic.Reasoning.Specification.Propositional.Internal.Data
import Logic.Reasoning.Specification.Propositional.ProofCheck.Family
import Logic.Reasoning.Specification.Propositional.EvidenceModel

/-! The generated first-order and higher-order judgments agree on
closed constructor equality at every sort. The source may use any
realized joint recursive theory. Neither proof is restricted to a
constructor-only derivation. -/

namespace Logic.Reasoning.GeneratedBridge
open Higher.Horn BinderTrial
open Specification.Propositional.Internal (num count count_num)

def fields : List Bits -> Bits
  | [] => .tip
  | x :: xs => .pair x (fields xs)

theorem fields_inj : Function.Injective fields := by
  intro a b
  induction a generalizing b with
  | nil => cases b <;> intro h <;> first | rfl | cases h
  | cons x xs ih =>
    cases b with
    | nil => intro h; cases h
    | cons y ys =>
      intro h
      have k := Bits.pair.inj h
      exact congr (congrArg List.cons k.1) (ih k.2)

variable {S : Type} {G : Data.Grammar S} {s : S}

def pack : {s : S} -> Data.Tree G s -> Bits
  | _, .node c ts => .pair (num (G.constructorId c)) (fields (List.ofFn (fun i => pack (ts i))))

theorem pack_inj : Function.Injective (pack (G := G) (s := s)) := by
  intro x y
  induction x with
  | node c ts ih =>
    cases y with
    | node d us =>
      intro h
      rw [pack, pack] at h
      have same := congrArg count (Bits.pair.inj h).1
      rw [count_num, count_num] at same
      have eq := G.constructorId_injective same
      subst d
      have k := fields_inj (Bits.pair.inj h).2
      apply congrArg (Data.Tree.node c)
      funext i
      apply ih
      have atI := congrArg (fun xs => xs[i.val]?) k
      simpa only [List.getElem?_ofFn, i.isLt, dite_eq_left, Option.some.injEq] using atI

def same (x y : Data.Tree G s) : Higher.Formula [] :=
  .eq (encode (pack x)) (encode (pack y))

theorem higher_iff {mode : RMode} {x y : Data.Tree G s} :
    Higher.Derives mode [] (same x y) <-> x = y := by
  rw [same, code_eq_iff]
  exact Iff.intro (fun h => pack_inj h) (congrArg pack)

variable {sig : Signature S} {D : DataDescription S sig}
    {rank : sig.Function -> Nat} {family : DefinitionFamily D rank}
    {M : KripkeModel S sig}

def term : {s : S} -> D.Carrier s -> Term sig [] s
  | _, .node (Subtype.mk c rfl) ts => .apply (D.function c) (fun i => term (ts i))

theorem term_eval (data : DataRealization D M) (t : D.Carrier s) :
    (data.carrierEquiv s).toFun (Term.eval (Env.empty M) (term t)) = t := by
  induction t with
  | node c ts ih =>
    cases c; rename_i c h
    cases h
    rw [term, Term.eval, data.constructor_agrees]
    exact congrArg (Data.Tree.node _) (funext ih)

theorem joint_iff (realized : JointRealization family M) (w : M.frame.World)
    {mode : RMode} {x y : D.Carrier s} :
    JointDerives family mode [] (.eq (term x) (term y)) <-> x = y := by
  constructor
  next =>
    intro h
    have eq : Term.eval (Env.empty M) (term x) = Term.eval (Env.empty M) (term y) :=
      h.soundness M realized w (Env.empty M) (by intro _ i; cases i)
    have k := congrArg (realized.data.carrierEquiv s).toFun eq
    rwa [term_eval, term_eval] at k
  next => intro h; subst y; exact .eqRefl _

theorem transfer (realized : JointRealization family M) (w : M.frame.World)
    {mode : RMode} {x y : D.Carrier s} :
    JointDerives family mode [] (.eq (term x) (term y)) <->
      Higher.Derives mode [] (same x y) :=
  (joint_iff realized w).trans higher_iff.symm

open Specification.Propositional

theorem contextTransfer {mode : RMode} {s : PermutationTheory.Kind}
    (x y : PermutationTheory.grammar.Carrier s) :
    JointDerives PermutationTheory.evidenceFamily mode [] (.eq (term x) (term y)) <->
      Higher.Derives mode [] (same x y) :=
  transfer PermutationTheory.evidenceJoint ()

theorem checkerTransfer {mode : RMode} {s : ProofCheck.SortCode}
    (x y : ProofCheck.description.Carrier s) :
    JointDerives ProofCheck.proofCheckerFamily mode [] (.eq (term x) (term y)) <->
      Higher.Derives mode [] (same x y) :=
  transfer ProofCheck.proofCheckerJoint ()

end Logic.Reasoning.GeneratedBridge
