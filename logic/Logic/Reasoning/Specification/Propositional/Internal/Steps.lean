import Logic.Reasoning.Specification.Propositional.Internal.Expressions
import Logic.Reasoning.Higher.Horn.Rules

/-! A field presentation of closure under the compiled clauses. Both
directions reduce to the literal clause definitions. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

variable {X : Type} [Algebra X]

structure Steps (P : X -> Prop) : Prop where
  loadNil :
    P (loadG tip tip)
  loadCons (g h a : X) :
    P (loadG g h) ->
    P (loadG (pushF a g) (pair a h))
  loadApp (g h d k l : X) :
    P (loadG g h) ->
    P (loadG d k) ->
    P (append h k l) ->
    P (loadG (cat g d) l)
  valZero :
    P (valueN tip tip)
  valNext (n i : X) :
    P (valueN n i) ->
    P (valueN (next n) (next i))
  valPeak (n i l j k : X) :
    P (valueN n i) ->
    P (valueN l j) ->
    P (maximum i j k) ->
    P (valueN (peak n l) k)
  valExit (n i : X) :
    P (valueN (next n) i) ->
    P (valueN (cost tip n) i)
  valMore (d n i a : X) :
    P (valueN (cost d (next (next n))) i) ->
    P (valueN (cost (pushF a d) n) i)
  reorder (g h d k w : X) :
    P (loadG g h) ->
    P (loadG d k) ->
    P (perm h k w) ->
    P (equiv g d)
  refl (g : X) :
    P (equiv g g)
  symm (g d : X) :
    P (equiv g d) ->
    P (equiv d g)
  trans (g d k : X) :
    P (equiv g d) ->
    P (equiv d k) ->
    P (equiv g k)
  lift (g d h k : X) :
    P (equiv g d) ->
    P (equiv h k) ->
    P (equiv (cat g h) (cat d k))
  assoc (g d h : X) :
    P (equiv (cat (cat g d) h) (cat g (cat d h)))
  swap (g d : X) :
    P (equiv (cat g d) (cat d g))
  unit (g : X) :
    P (equiv (cat tip g) g)
  cons (a d g : X) :
    P (equiv (cat (pushF a d) g) (pushF a (cat d g)))
  keep (g d a : X) :
    P (equiv g d) ->
    P (equiv (pushF a g) (pushF a d))
  start (g h n i m a : X) :
    P (loadG g h) ->
    P (valueN n i) ->
    P (bound m i h a) ->
    P (budget m n g a)
  extendByOne (m n g a : X) :
    P (budget m n g a) ->
    P (budget m (next n) g a)
  exchangeStep (m n g a d : X) :
    P (budget m n g a) ->
    P (equiv g d) ->
    P (budget m (next n) d a)
  contractStep (m n b g a : X) :
    P (budget m n (pushF (box b) (pushF (box b) g)) a) ->
    P (budget m (next n) (pushF (box b) g) a)
  tensorStep (m i g a j d b : X) :
    P (budget m i g a) ->
    P (budget m j d b) ->
    P (budget m (next (peak i j)) (cat g d) (times a b))
  exitCost (m n g a : X) :
    P (budget m (next n) g a) ->
    P (budget m (cost tip n) g a)
  moreCost (m d n g a b : X) :
    P (budget m (cost d (next (next n))) g a) ->
    P (budget m (cost (pushF b d) n) g a)

theorem steps_iff (P : X -> Prop) : Closed steps P <-> Steps P := by
  constructor
  next =>
    intro h
    exact {
      loadNil := h.1.1
      loadCons := h.1.2.1
      loadApp := h.1.2.2.1
      valZero := h.1.2.2.2.1
      valNext := h.1.2.2.2.2.1
      valPeak := h.1.2.2.2.2.2.1
      valExit := h.1.2.2.2.2.2.2.1
      valMore := h.1.2.2.2.2.2.2.2
      reorder := h.2.1.1
      refl := h.2.1.2.1
      symm := h.2.1.2.2.1
      trans := h.2.1.2.2.2.1
      lift := h.2.1.2.2.2.2.1
      assoc := h.2.1.2.2.2.2.2.1
      swap := h.2.1.2.2.2.2.2.2.1
      unit := h.2.1.2.2.2.2.2.2.2.1
      cons := h.2.1.2.2.2.2.2.2.2.2.1
      keep := h.2.1.2.2.2.2.2.2.2.2.2
      start := h.2.2.1
      extendByOne := h.2.2.2.1
      exchangeStep := h.2.2.2.2.1
      contractStep := h.2.2.2.2.2.1
      tensorStep := h.2.2.2.2.2.2.1
      exitCost := h.2.2.2.2.2.2.2.1
      moreCost := h.2.2.2.2.2.2.2.2 }
  next =>
    intro h
    exact And.intro (And.intro h.loadNil (
    And.intro h.loadCons (
    And.intro h.loadApp (
    And.intro h.valZero (
    And.intro h.valNext (
    And.intro h.valPeak (
    And.intro h.valExit (
    h.valMore)))))))) (
    And.intro (And.intro h.reorder (
    And.intro h.refl (
    And.intro h.symm (
    And.intro h.trans (
    And.intro h.lift (
    And.intro h.assoc (
    And.intro h.swap (
    And.intro h.unit (
    And.intro h.cons (
    h.keep)))))))))) (
    (And.intro h.start (
    And.intro h.extendByOne (
    And.intro h.exchangeStep (
    And.intro h.contractStep (
    And.intro h.tensorStep (
    And.intro h.exitCost (
    h.moreCost)))))))))

def Proves (x : Bits) : Prop := Higher.Derives .free [] (ask extended x)

theorem operations {V : List Ty} (H : Higher.Context V) :
    Steps (fun t => Higher.Derives .free H (query extended t)) :=
  (steps_iff _).mp (Higher.Horn.rules extended .free H).2

theorem groundSteps : Steps Proves :=
  (steps_iff _).mp (groundRules extended .free (V := []) []).2

end Logic.Reasoning.Specification.Propositional.Internal
