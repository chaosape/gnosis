import Verifier.StreamMemory
import Logic.Reasoning.Adequacy.Quantified.Sequents

/-! The SL part of a contract quotes two open endpoint sequents.
Check a proof tree for each, under a supplied closed action derivation.
The input contexts are lists of linear facts. No contraction or weakening
is available. The reusable context is empty in this fragment. -/

namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language.ProgramMachine.Linear (Atom Context pack collect)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified (CutFree Derives)

inductive Side where
  | before | after | empty
  deriving DecidableEq, Repr

def Side.context (g h : Context) : Side -> Context
  | .before => g
  | .after => h
  | .empty => []

inductive Goal where
  | action
  | pack (side : Side)
  | tensor (a b : Goal)
  deriving DecidableEq, Repr

def Goal.formula (g h : Context) (action : Atom) : Goal -> Atom
  | .action => action
  | .pack s => Gnosis.Language.ProgramMachine.Linear.pack (s.context g h)
  | .tensor x y => .tensor (x.formula g h action) (y.formula g h action)

structure Sequent where
  side : Side
  goal : Goal
  deriving DecidableEq, Repr

def Sequent.linear (j : Sequent) : Check := fun g h a =>
  CutFree .empty (j.side.context g h) (j.goal.formula g h a)

/-- Quote the actual finite context and action in the full SL theory in R. -/
def Sequent.holds (j : Sequent) : Check := fun g h a =>
  Logic.Reasoning.Adequacy.Quantified.Sequents.holds .free .empty
    (j.side.context g h) (j.goal.formula g h a)

theorem Sequent.holds_iff (j : Sequent) (g h : Context) (a : Atom) :
    j.holds g h a <-> j.linear g h a :=
  Logic.Reasoning.Adequacy.Quantified.Sequents.derives_iff .free .empty _ _

inductive Tree where
  | action
  | collect (side : Side)
  | tensorR (left : Side) (first second : Tree)

structure Derived where
  conclusion : Sequent
  proof : Lifts conclusion.linear

theorem Derived.quoted (d : Derived) : Lifts d.conclusion.holds :=
  fun g h a act => (d.conclusion.holds_iff g h a).mpr (d.proof g h a act)

def Tree.derive : Tree -> Except String Derived
  | .action => return .mk (.mk .empty .action) (fun _ _ _ action => action)
  | .collect s => return .mk (.mk s (.pack s)) (fun _ _ _ _ => Gnosis.Language.ProgramMachine.Linear.collect _)
  | .tensorR left x y => do
    let first <- x.derive
    let second <- y.derive
    if first.conclusion.side != left then throw "tensorR left context disagrees with its proof"
    let a := first.conclusion
    let b := second.conclusion
    if nil : a.side = .empty then
      return .mk (.mk b.side (.tensor a.goal b.goal)) (by
        intro g h op act
        have h1 : CutFree .empty (a.side.context g h) (a.goal.formula g h op) :=
          first.proof g h op act
        rw [nil] at h1
        exact .tensorR (Gamma := []) h1 (second.proof g h op act))
    else if nil : b.side = .empty then
      return .mk (.mk a.side (.tensor a.goal b.goal)) (by
        intro g h op act
        have h2 : CutFree .empty (b.side.context g h) (b.goal.formula g h op) :=
          second.proof g h op act
        rw [nil] at h2
        have t := Derives.tensorR (Delta := []) (first.proof g h op act) h2
        rw [List.append_nil] at t
        exact t)
    else throw "tensorR requires disjoint contexts"

def Tree.check (t : Tree) (goal : Sequent) : Except String (PLift (Lifts goal.holds)) := do
  let d <- t.derive
  if same : d.conclusion = goal then return .up (by rw [<- same]; exact d.quoted)
  else throw s!"expected {repr goal}, derived {repr d.conclusion}"

end Gnosis.Verifier.Stream.Copy
