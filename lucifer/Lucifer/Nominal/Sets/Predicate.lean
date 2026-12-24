import Lucifer.Nominal.Sets.Arrow
import Lucifer.Nominal.FunctionSupport

namespace Lucifer.Nominal.Sets

abbrev Truth := Space.trivial Prop
abbrev Predicate (X : Space) := Map X Truth

/-- The finite-permutation support condition implies the transposition
    support condition used by the existing cofinite semantics. -/
theorem predicateSupport {S : List Name} (P : Predicate Space.names)
    (supported : (functionAction Space.names Truth).Supports S P.toFun) :
    Lucifer.Nominal.Supports S P.toFun := by
  intro a b ha hb n
  have eq := functionSupport.mp supported (Permutation.transposition a b)
    (Permutation.transpositionFixes ha hb) n
  exact iff_of_eq eq

theorem genericAtFresh {S : List Name} (P : Predicate Space.names)
    (supported : (functionAction Space.names Truth).Supports S P.toFun)
    {a : Name} (fresh : Outside a S) : Cofinite P.toFun <-> P.toFun a :=
  cofinite_iff_fresh (predicateSupport P supported) fresh

theorem evenNameExcluded : Not (Exists fun P : Predicate Space.names =>
    P.toFun = FunctionSupport.evenName) := by
  intro representation
  let .intro P eq := representation
  let .intro S supported := P.finite
  exact FunctionSupport.evenNameNotSupported S (eq.subst (predicateSupport P supported))

/-- Cofinite truth is invariant under all finite name permutations. -/
theorem cofinitePermutation (p : Permutation) (P : Name -> Prop) :
    Cofinite (fun n => P (p.unapply n)) <-> Cofinite P := by
  constructor
  . intro h
    let .intro E hE := h
    refine .intro (E.map p.unapply) (fun n hn => ?_)
    have fresh : Outside (p.apply n) E := by
      intro mem
      apply hn
      exact List.mem_map.mpr (.intro (p.apply n) (.intro mem (p.leftInv n)))
    simpa only [p.leftInv] using hE (p.apply n) fresh
  . intro h
    let .intro E hE := h
    refine .intro (E.map p.apply) (fun n hn => ?_)
    apply hE
    intro mem
    apply hn
    exact List.mem_map.mpr (.intro (p.unapply n) (.intro mem (p.rightInv n)))

/-- Generic quantification is a supported operation, so it can occur inside
    higher-order semantic expressions without losing finite support. -/
def generic : Map (Space.names.arrow Truth) Truth where
  toFun := fun P => Cofinite P.toFun
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ P
    exact propext (cofinitePermutation p P.toFun)

def universal (X : Space) : Map (X.arrow Truth) Truth where
  toFun := fun P => forall x, P.toFun x
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ P
    apply propext
    constructor
    . intro h x
      simpa only [Space.arrow, Map.rename, functionAction, X.action.cancelLeft, Truth, Space.trivial] using h (X.action.act p x)
    . intro h x
      exact h (X.action.act p.inverse x)

def existential (X : Space) : Map (X.arrow Truth) Truth where
  toFun := fun P => exists x, P.toFun x
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ P
    apply propext
    constructor
    . intro h
      let .intro x hx := h
      exact .intro (X.action.act p.inverse x) hx
    . intro h
      let .intro x hx := h
      refine .intro (X.action.act p x) ?_
      simpa only [Space.arrow, Map.rename, functionAction, X.action.cancelLeft, Truth, Space.trivial] using hx

end Lucifer.Nominal.Sets
