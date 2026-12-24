import Lucifer.Nominal.Sets.Predicate

namespace Lucifer.Nominal.Sets
universe u v

/-- Freshness means that some finite support omits the name. This definition
    does not require choosing a least support or a support-list algorithm. -/
def Fresh (X : Space.{u}) (a : Name) (x : X.Carrier) : Prop :=
  Exists fun S : List Name => X.action.Supports S x /\ Outside a S

theorem freshCofinite (X : Space.{u}) (x : X.Carrier) : Cofinite (fun a => Fresh X a x) := by
  let .intro S hs := X.finite x
  exact .intro S (fun _ ha => .intro S (.intro hs ha))

theorem freshTransport {X : Space.{u}} {a : Name} {x : X.Carrier}
    (fresh : Fresh X a x) (p : Permutation) : Fresh X (p.apply a) (X.action.act p x) := by
  let .intro S (.intro hs ha) := fresh
  refine .intro (S.map p.apply) (.intro (X.action.supportTransport hs p) ?_)
  intro mem
  let .intro n (.intro hn same) := List.mem_map.mp mem
  have eq := congrArg p.unapply same
  simp only [p.leftInv] at eq
  exact ha (eq.subst hn)

theorem freshEquivariant (X : Space.{u}) (p : Permutation) (a : Name) (x : X.Carrier) :
    Fresh X (p.apply a) (X.action.act p x) <-> Fresh X a x := by
  constructor
  . intro h
    have result := freshTransport h p.inverse
    change Fresh X (p.unapply (p.apply a)) (X.action.act p.inverse (X.action.act p x)) at result
    simpa only [p.leftInv, X.action.cancelLeft] using result
  . intro h
    exact freshTransport h p

theorem freshName (a b : Name) : Fresh Space.names a b <-> Not (a = b) := by
  constructor
  . intro fresh same
    subst b
    let .intro S (.intro supported outside) := fresh
    let .intro c hc := existsFresh (a :: S)
    have cs : Outside c S := fun mem => hc (.tail _ mem)
    have ca : Not (c = a) := by intro eq; subst c; exact hc (.head S)
    have fixed := supported (Permutation.transposition a c) (Permutation.transpositionFixes outside cs)
    change swap a c a = a at fixed
    exact ca ((swap_left a c).symm.trans fixed)
  . intro different
    refine .intro [b] (.intro (fun p fixed => fixed b (.head _)) ?_)
    intro mem
    exact different (List.mem_singleton.mp mem)

theorem freshProduct {X : Space.{u}} {Y : Space.{v}} {a : Name} {x : X.Carrier} {y : Y.Carrier} :
    Fresh (X.product Y) a (x,y) <-> Fresh X a x /\ Fresh Y a y := by
  constructor
  . intro h
    let .intro S (.intro hs ha) := h
    exact .intro (.intro S (.intro (fun p hp => congrArg Prod.fst (hs p hp)) ha))
      (.intro S (.intro (fun p hp => congrArg Prod.snd (hs p hp)) ha))
  . intro h
    let .intro S (.intro hs ha) := h.1
    let .intro T (.intro ht hb) := h.2
    refine .intro (S ++ T) (.intro ?_ (outsideAppend.mpr (.intro ha hb)))
    intro p hp
    have both := Permutation.fixesAppend.mp hp
    exact Prod.ext (hs p both.1) (ht p both.2)

/-- Applying a supported function cannot introduce a name fresh for both
    the function and its argument. -/
theorem freshApplication {X : Space.{u}} {Y : Space.{v}} {a : Name}
    {f : Map X Y} {x : X.Carrier} (hf : Fresh (X.arrow Y) a f) (hx : Fresh X a x) :
    Fresh Y a (f.toFun x) := by
  let .intro S (.intro hs ha) := hf
  let .intro T (.intro ht hb) := hx
  refine .intro (S ++ T) (.intro ?_ (outsideAppend.mpr (.intro ha hb)))
  intro p hp
  have both := Permutation.fixesAppend.mp hp
  have eq : (functionAction X Y).Supports S f.toFun := fun p hp => congrArg Map.toFun (hs p hp)
  have applied := functionSupport.mp eq p both.1 x
  rw [ht p both.2] at applied
  exact applied.symm

/-- Equality and freshness are equivariant predicates on higher-order values.
    These semantic operations do not introduce object-language axioms. -/
def equality (X : Space.{u}) : Map (X.product X) Truth where
  toFun := fun xy => xy.1 = xy.2
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ xy
    apply propext
    exact .intro (X.action.injective p) (congrArg (X.action.act p))

def freshness (X : Space.{u}) : Map (Space.names.product X) Truth where
  toFun := fun nx => Fresh X nx.1 nx.2
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ nx
    exact propext (freshEquivariant X p nx.1 nx.2)

end Lucifer.Nominal.Sets
