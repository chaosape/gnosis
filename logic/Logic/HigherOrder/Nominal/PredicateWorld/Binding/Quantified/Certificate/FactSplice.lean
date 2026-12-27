import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Facts
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Focus

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

def Member.appendLeft {X : Type} {a : X} (xs : List X) {ys} (p : Member a ys) : Member a (xs ++ ys) :=
  match xs with
  | [] => p
  | _ :: xs => .tail (p.appendLeft xs)

def Member.appendRight {X : Type} {a : X} {xs} (p : Member a xs) (ys : List X) : Member a (xs ++ ys) :=
  match p with
  | .head => .head
  | .tail p => .tail (p.appendRight ys)

inductive Focus.Use {X : Type} (a b : X) (rest : List X) : Type where
  | selected : b = a -> Use a b rest
  | other : Member b rest -> Use a b rest

/-- Classify an assumption reference by position, not by equality of facts. -/
def Focus.classify {X : Type} {a b : X} {fs rest} (focus : Focus a fs rest)
    (position : Member b fs) : Use a b rest :=
  match focus with
  | .head =>
    match position with
    | .head => .selected rfl
    | .tail p => .other p
  | .tail f =>
    match position with
    | .head => .other .head
    | .tail p =>
      match f.classify p with
      | .selected eq => .selected eq
      | .other p => .other (.tail p)

/-- Substitute finite assumption certificates. This operates entirely on
    fact data, independently of object entailment or logical cut. -/
def FactTree.bind {G} {h : Scoped.History S N G} {fs gs f}
    (p : FactTree h fs f) (values : {b : Equational.Fact S N G} -> Member b fs -> FactTree h gs b) :
    FactTree h gs f :=
  match p with
  | .hyp position => values position
  | .convert t u => .convert t u
  | .symm p => .symm (p.bind values)
  | .trans p q => .trans (p.bind values) (q.bind values)
  | .congr body p => .congr body (p.bind values)
  | .history evidence => .history evidence
  | .freshCongr p q r => .freshCongr (p.bind values) (q.bind values) (r.bind values)

theorem FactTree.bindAccepted {G} {h : Scoped.History S N G} {fs gs f}
    (p : FactTree h fs f) (values : {b : Equational.Fact S N G} -> Member b fs -> FactTree h gs b)
    (hp : p.check = true) (hv : forall {b} (position : Member b fs), (values position).check = true) :
    (p.bind values).check = true := by
  induction p with
  | hyp position => exact hv position
  | convert t u => exact hp
  | symm p ih | congr body p ih => exact ih hp
  | trans p q ih jh =>
    simp only [check, Bool.and_eq_true] at hp
    exact Bool.and_eq_true_iff.mpr (.intro (ih hp.1) (jh hp.2))
  | history evidence => rfl
  | freshCongr p q r ih jh kh =>
    simp only [check, Bool.and_eq_true] at hp
    exact Bool.and_eq_true_iff.mpr (.intro
      (Bool.and_eq_true_iff.mpr (.intro (ih hp.1.1) (jh hp.1.2))) (kh hp.2))

def FactTree.splice {G} {h : Scoped.History S N G} {pre fs rest a b}
    (evidence : FactTree h pre a) (focus : Focus a fs rest) (consumer : FactTree h fs b) :
    {out : FactTree h (pre ++ rest) b // evidence.check = true -> consumer.check = true -> out.check = true} := by
  let lifted := evidence.bind (fun position => .hyp (position.appendRight rest))
  let values := fun {f} (position : Member f fs) =>
    match focus.classify position with
    | .selected eq => Eq.ndrec (motive := fun fact => FactTree h (pre ++ rest) fact) lifted eq.symm
    | .other position => FactTree.hyp (position.appendLeft pre)
  refine .mk (consumer.bind values) ?_
  intro accepted ok
  apply consumer.bindAccepted values ok
  intro f position
  dsimp only [values]
  cases focus.classify position with
  | selected eq =>
    cases eq
    exact evidence.bindAccepted _ accepted (fun _ => rfl)
  | other position => rfl

theorem FactTree.spliceAccepted {G} {h : Scoped.History S N G} {pre fs rest a b}
    (evidence : FactTree h pre a) (focus : Focus a fs rest) (consumer : FactTree h fs b)
    (hp : evidence.check = true) (hq : consumer.check = true) :
    (evidence.splice focus consumer).val.check = true := (evidence.splice focus consumer).property hp hq

def ConflictTree.splice {G} {h : Scoped.History S N G} {pre fs rest a}
    (evidence : FactTree h pre a) (focus : Focus a fs rest) (consumer : ConflictTree h fs) :
    {out : ConflictTree h (pre ++ rest) // evidence.check = true -> consumer.check = true -> out.check = true} :=
  .mk (.mk consumer.sort consumer.allowed consumer.term (evidence.splice focus consumer.evidence).val)
    (evidence.splice focus consumer.evidence).property

def InstanceTree.splice {P G} {h : History S N P G} {pre fs rest f a b}
    (evidence : FactTree h.terms pre f) (focus : Focus f fs rest) (consumer : InstanceTree h fs a b) :
    {out : InstanceTree h (pre ++ rest) a b // evidence.check = true -> consumer.check = true -> out.check = true} := by
  cases consumer with
  | substitute body sigma tau labels equal =>
    refine .mk (.substitute body sigma tau labels (fun v => (evidence.splice focus (equal v)).val)) ?_
    intro hp hq
    apply (allVars_iff _ _).mpr
    intro s v
    exact (evidence.splice focus (equal v)).property hp ((allVars_iff _ _).mp hq v)

theorem InstanceTree.spliceAccepted {P G} {h : History S N P G} {pre fs rest f a b}
    (evidence : FactTree h.terms pre f) (focus : Focus f fs rest) (consumer : InstanceTree h fs a b)
    (hp : evidence.check = true) (hq : consumer.check = true) :
    (InstanceTree.splice evidence focus consumer).val.check = true :=
  (InstanceTree.splice evidence focus consumer).property hp hq

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
