import Lucifer.Nominal.PrefixSemantics
import Lucifer.Nominal.Symmetry

namespace Lucifer.Nominal
open FirstOrder

theorem outsideSwap {a b n xs} :
    Outside (swap a b n) (List.map (swap a b) xs) <-> Outside n xs := by
  constructor
  . exact fun h hn => h (List.mem_map.mpr (.intro n (.intro hn rfl)))
  . intro h m
    let .intro i (.intro hi eq) := List.mem_map.mp m
    have e := congrArg (swap a b) eq
    simp only [swap_twice] at e
    exact h (e.subst hi)

private theorem cofiniteMap {a b} {P Q : Name -> Prop} (h : forall n, P n -> Q (swap a b n))
    (p : Cofinite P) : Cofinite Q := by
  let .intro E he := p
  refine .intro (E.map (swap a b)) (fun n hn => ?_)
  have outside : Outside (swap a b n) E :=
    (outsideSwap (a := a) (b := b)).mp (by simpa only [swap_twice] using hn)
  simpa only [swap_twice] using h _ (he _ outside)

/-- One transposition with its action on atom values and support membership. -/
structure NameSwap {k : Ty} {M : FOModel} (N : NameDomain k M.base) (a b : Name) extends Symmetry M where
  atomMap : forall n, value k (N.atom n) = N.atom (swap a b n)
  outside : forall s v n, Outside (swap a b n) (N.names s (value s v)) <-> Outside n (N.names s v)
  fixes : forall s v, Outside a (N.names s v) -> Outside b (N.names s v) -> value s v = v

namespace NameSwap
variable {k : Ty} {M : FOModel} {N : NameDomain k M.base} {a b : Name} (T : NameSwap N a b)

theorem legalMap {G} (g : History k G) (e : Environment M.base G)
    (ha : Outside a N.parameters) (hb : Outside b N.parameters) (legal : N.Legal g e) :
    N.Legal g (T.env e) := by
  induction g with
  | empty => trivial
  | ordinary _ _ ih => exact ih _ legal
  | fresh g ih =>
    let .intro prev (.intro n (.intro eq (.intro hp he))) := legal
    refine .intro (ih _ prev) (.intro (swap a b n) (.intro ?_ (.intro ?_ ?_)))
    . change T.value k (e 0) = _
      rw [eq, T.atomMap]
    . by_cases na : n = a
      . simpa only [na, swap_left] using hb
      by_cases nb : n = b
      . simpa only [nb, swap_right] using ha
      simpa only [swap, na, nb, ite_false] using hp
    . exact fun i => (T.outside _ _ n).mpr (he i)

theorem holdsMap {G} (B : Prefix.Goal k G) (e : Environment M.base G) (r) :
    Prefix.holds M N B e r <-> Prefix.holds M N B (T.env e) (T.resource r) := by
  suffices forward : forall {G} (A : Prefix.Goal k G) (env : Environment M.base G) s,
      Prefix.holds M N A env s -> Prefix.holds M N A (T.env env) (T.resource s) by
    exact .intro (forward B e r) (fun h => by
      simpa only [T.envTwice, T.resourceTwice] using forward B _ _ h)
  intro G A
  induction A with
  | fo A => exact fun env s => (T.interpMap A env s).mp
  | equal t u =>
    intro env s h
    refine .intro (T.discard h.1) ?_
    rw [T.evaluateMap, T.evaluateMap, h.2]
  | fresh n t =>
    intro env s h
    let .intro discard (.intro atom (.intro eq outside)) := h
    refine .intro (T.discard discard) (.intro (swap a b atom) (.intro ?_ ?_))
    . rw [T.evaluateMap, eq, T.atomMap]
    . rw [T.evaluateMap]
      exact (T.outside _ _ _).mpr outside
  | nabla body ih =>
    intro env s h
    apply cofiniteMap (a := a) (b := b) (p := h)
    intro n hn
    simpa only [T.envExtend, T.atomMap] using ih _ _ hn

end NameSwap

/-- Only swaps away from the fixed signature parameters are needed. Each
    resource has some finite support; its enumeration need not be unique. -/
structure FreshSwaps {k : Ty} (M : FOModel) (N : NameDomain k M.base) where
  transposition : forall a b, Outside a N.parameters -> Outside b N.parameters -> NameSwap N a b
  finiteResource : forall r, Exists fun R : List Name => forall a b ha hb,
    Outside a R -> Outside b R -> (transposition a b ha hb).resource r = r

/-- A finite exception set can be chosen independently of the body: it
    includes the signature parameters and supports of environment and resource. -/
theorem FreshSwaps.freshWitness {k G} {M : FOModel} {N : NameDomain k M.base} (swaps : FreshSwaps M N)
    (env : Environment M.base G) (r : M.resources.pcm.Resource) :
    Exists fun S : List Name => forall (B : Prefix.Goal k (k :: G)) a, Outside a S ->
      (Prefix.holds M N (.nabla B) env r <-> Prefix.holds M N B (extendEnvironment k (N.atom a) env) r) := by
  let .intro E he := N.finiteAvoids env
  let .intro R hr := swaps.finiteResource r
  refine .intro (N.parameters ++ (E ++ R)) (fun B a ha => cofinite_iff_fresh ?_ ha)
  intro x y hx hy n
  have px := outsideAppend.mp hx
  have py := outsideAppend.mp hy
  have ex := outsideAppend.mp px.2
  have ey := outsideAppend.mp py.2
  let T := swaps.transposition x y px.1 py.1
  have fixed : T.env env = env := funext fun i => T.fixes _ _ (he x ex.1 i) (he y ey.1 i)
  have fr : T.resource r = r := hr x y px.1 py.1 ex.2 ey.2
  have h := T.holdsMap B (extendEnvironment k (N.atom n) env) r
  rw [T.envExtend, T.atomMap, fixed, fr] at h
  exact h.symm

end Lucifer.Nominal
