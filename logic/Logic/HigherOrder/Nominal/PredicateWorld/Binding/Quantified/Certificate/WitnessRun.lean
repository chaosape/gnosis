import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessTree
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessEnumeration
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Reduction

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
variable {S : Signature} {N : List (Ty S.arity)}

abbrev CutFreeTree {P G} (h : History S N P G) (g : Context S N P G) (c : Formula S N P G) :=
  {p : Tree .free h g c // p.check = true /\ p.hasCut = false}

variable {P G} {h : History S N P G} {g d : Context S N P G} {a c : Formula S N P G}

/-- No result can bypass the original checker, including one obtained
    by enumeration. A failed trial is local to this particular code. -/
def trial (h : History S N P G) (g : Context S N P G) (c : Formula S N P G) (n : Nat) :
    Option (CutFreeTree h g c) := do
  let p <- getTree .free h g c (enumerate n)
  if ok : p.check = true /\ p.hasCut = false then some (.mk p ok) else none

theorem trialComplete (p : CutFreeTree h g c) :
    trial h g c (emit (putTree p.val) 0) = some p := by
  simp [trial, enumerateEmit, treeRoundTrip, p.property]

theorem reachable (ex : Nonempty (CutFreeTree h g c)) : Acc (Miss (trial h g c)) 0 := by
  let .intro p := ex
  exact reaches _ _ (trialComplete p)

abbrev State {P G} (h : History S N P G) (g : Context S N P G) (c : Formula S N P G) :=
  {p : Tree .full h g c // p.check = true}

/-- One pass only. A residual cut continues from the latest state,
    without restarting at the original proof. -/
def advance (p : State h g c) : Sum (CutFreeTree h g c) (State h g c) :=
  let q := p.val.sweep
  if no : q.val.hasCut = false then
    .inl (.mk (q.val.reclassify .free) (.intro
      ((q.val.reclassifyCheckOfNoCut .free no).trans (q.property p.property))
      ((q.val.reclassifyHasCut .free).trans no)))
  else .inr (.mk q.val (q.property p.property))

/-- This is the only termination obligation for cutting two cut-free trees.
    It concerns the fair search. It imposes no conditions on sweep. -/
def Ready (S : Signature) (N : List (Ty S.arity)) : Prop :=
  forall {P G} {h : History S N P G} {g d a c},
    CutFreeTree h g a -> CutFreeTree h (a :: d) c -> Acc (Miss (trial h (g ++ d) c)) 0

def full (p : CutFreeTree h g c) : State h g c :=
  .mk (p.val.reclassify .full)
    ((p.val.reclassifyCheckOfNoCut .full p.property.2).trans p.property.1)

def initial (p : CutFreeTree h g a) (q : CutFreeTree h (a :: d) c) : State h (g ++ d) c :=
  let left := full p
  let right := full q
  .mk (.cut left.val right.val) (by
    simp only [Tree.check, fullMode, left.property, right.property, Bool.and_self])

def join (ready : Ready S N) (p : CutFreeTree h g a) (q : CutFreeTree h (a :: d) c) :
    CutFreeTree h (g ++ d) c :=
  seek (trial h (g ++ d) c) advance 0 (ready p q) (initial p q)

def joinReplay (p : CutFreeTree h g a) (q : CutFreeTree h (a :: d) c) (rounds : Nat) :
    Option (CutFreeTree h (g ++ d) c) :=
  replay (trial h (g ++ d) c) advance rounds 0 (initial p q)

theorem joinAgreement (ready : Ready S N) (p : CutFreeTree h g a) (q : CutFreeTree h (a :: d) c) :
    Exists fun rounds => joinReplay p q rounds = some (join ready p q) :=
  seekAgreement _ _ _ (ready p q) (initial p q)

theorem joinCorrect (ready : Ready S N) (p : CutFreeTree h g a) (q : CutFreeTree h (a :: d) c) :
    (join ready p q).val.check = true /\ (join ready p q).val.hasCut = false :=
  (join ready p q).property

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
