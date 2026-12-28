import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tree

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G}
  {h : History S N P G} {g : Context S N P G} {a b c : Formula S N P G}

namespace Inversion

/-- Decompositions available from the left. Shared generic blocks require
    a choice of occurrences and are not opened by this test. -/
def left : Formula S N P G -> Bool
  | .fixed .one | .fixed .zero | .tensor _ _ | .plus _ _ | .ex _ _ | .exPred _ _ => true
  | _ => false

/-- Promotion can be required only where its side condition holds.
    Close the unit immediately when the context is empty. -/
def right (g : Context S N P G) : Formula S N P G -> Bool
  | .fixed .top | .lolli _ _ | .conj _ _ | .all _ _ | .allPred _ _ => true
  | .bang _ => reusable g
  | .fixed .one => g.isEmpty
  | _ => false

def stable (g : Context S N P G) (c : Formula S N P G) : Bool :=
  !(g.any left || right g c)

theorem stable_perm {d : Context S N P G} (e : Permutation g d) :
    stable g c = stable d c := by
  have l : g.any left = d.any left := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun x => and_congr_left' (e.sound.mem_iff)
  have r : reusable g = reusable d := by
    rw [Bool.eq_iff_iff, reusable, reusable, List.all_eq_true, List.all_eq_true]
    exact forall_congr' fun x => imp_congr e.sound.mem_iff Iff.rfl
  have z : g.isEmpty = d.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    rw [<- List.length_eq_zero_iff, <- List.length_eq_zero_iff, e.sound.length_eq]
  unfold stable
  rw [l]
  cases c with
  | fixed f => cases f <;> simp only [right, z]
  | _ => simp only [right, r]

/-- A finite depth counts choices below the current inversion phase.
    None checks all phases, including both branches of every choice. -/
def descend : Option Nat -> Bool
  | some 0 => false
  | _ => true

def nextDepth (n : Option Nat) := n.map Nat.pred

end Inversion

open Inversion

/-- Read the proof from conclusion to premises. Exchange only moves
    occurrences. Every choice, including identity, needs a stable sequent.
    Closing rules with no premises can end a branch immediately. -/
def Tree.inversionOK {m P G} {h : History S N P G} {g c}
    (p : Tree m h g c) (n : Option Nat) : Bool :=
  match p with
  | .cut _ _ => false
  | .oneR | .topR | .zeroL => true
  | .exchange _ x | .oneL x | .tensorL x | .lolliR x | .promote x
  | .allR x | .exL x | .allPredR x | .exPredL x => x.inversionOK n
  | .withR x y | .plusL x y => x.inversionOK n && y.inversionOK n
  | .id | .facts _ | .absurdFacts _ => stable g c
  | .withL1 x | .withL2 x | .plusR1 x | .plusR2 x | .derelict x | .weaken x
  | .contract x | .allL _ x | .exR _ x | .allPredL _ x | .exPredR _ x
  | .blockR x | .blockL x | .factL _ x | .contractFact _ x | .factR _ x
  | .rewrite _ x => stable g c && (!descend n || x.inversionOK (nextDepth n))
  | .tensorR x y | .lolliL x y =>
    stable g c && (!descend n || (x.inversionOK (nextDepth n) && y.inversionOK (nextDepth n)))
termination_by structural p

variable {m : Mode}

/-- Full recursive test. Neither the checker nor this ordering convention
    changes which certificates the kernel accepts. -/
def Tree.checkEager (p : Tree m h g c) : Bool := p.check && p.inversionOK none

theorem Tree.eagerCutFree (p : Tree m h g c) (ok : p.inversionOK none = true) :
    p.hasCut = false := by
  induction p <;> simp_all only [inversionOK, descend, nextDepth, Option.map_none,
    Bool.not_true, Bool.false_or, Bool.and_eq_true, hasCut, Bool.false_eq_true]

theorem Tree.checkEager_iff (p : Tree m h g c) :
    p.checkEager = true <-> p.check = true /\ p.hasCut = false /\ p.inversionOK none = true := by
  rw [checkEager, Bool.and_eq_true]
  exact .intro (fun h => .intro h.1 (.intro (p.eagerCutFree h.2) h.2))
    (fun h => .intro h.1 h.2.2)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
