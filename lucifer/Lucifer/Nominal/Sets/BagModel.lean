import Lucifer.Nominal.Sets.Connectives
import Lucifer.Nominal.Bags

namespace Lucifer.Nominal.Sets.BagModel

/-- Extend the existing name-bag resource model from transpositions to
    arbitrary finite permutations without changing its multiplicities. -/
def permute (p : Permutation) (x : Bag) : Bag where
  count := fun n => x.count (p.unapply n)
  finite := by
    let .intro E hE := x.finite
    refine .intro (E.map p.apply) (fun n hn => hE _ ?_)
    intro mem
    exact hn (List.mem_map.mpr (.intro (p.unapply n) (.intro mem (p.rightInv n))))

def action : Action Bag where
  act := permute
  identity := fun _ => Bag.ext (fun _ => rfl)
  compose := fun _ _ _ => Bag.ext (fun _ => rfl)

theorem finite (x : Bag) : Exists fun S : List Name => action.Supports S x := by
  let .intro E hE := x.finite
  refine .intro E (fun p hp => Bag.ext (fun n => ?_))
  change x.count (p.unapply n) = x.count n
  by_cases mem : List.Mem n E
  . have fixed := congrArg p.unapply (hp n mem)
    rw [p.leftInv] at fixed
    rw [fixed.symm]
  . have outside : Outside (p.unapply n) E := by
      intro h
      have fixed := hp (p.unapply n) h
      rw [p.rightInv] at fixed
      apply mem
      rw [fixed]
      exact h
    rw [hE n mem, hE _ outside]

theorem permuteEmpty (p : Permutation) : permute p Bag.empty = Bag.empty := rfl

theorem permuteSingle (p : Permutation) (n : Name) : permute p (Bag.single n) = Bag.single (p.apply n) := by
  apply Bag.ext
  intro m
  have same : p.unapply m = n <-> m = p.apply n := by
    constructor
    . intro eq
      have h := congrArg p.apply eq
      exact (p.rightInv m).symm.trans h
    . intro eq
      rw [eq, p.leftInv]
  simp only [permute, Bag.single, same]

theorem permuteJoin (p : Permutation) (x y r : Bag) :
    Bag.model.Join (permute p x) (permute p y) (permute p r) <-> Bag.model.Join x y r := by
  change permute p (Bag.add x y) = permute p r <-> Bag.add x y = r
  exact .intro (action.injective p) (congrArg (permute p))

def resources : ResourceAction Bag.model.asResource where
  action := action
  finite := finite
  join := permuteJoin
  discard := by
    intro p r
    change permute p r = Bag.empty <-> r = Bag.empty
    rw [<- permuteEmpty p]
    exact .intro (action.injective p) (congrArg (permute p))

def singleton : Map Space.names resources.space where
  toFun := Bag.single
  finite := .intro [] (functionSupport.mpr (fun p _ n => (permuteSingle p n).symm))

def ownsPredicate (n : Name) : Predicate resources.space :=
  (equality resources.space).compose ((Map.identity _).pair (Map.constant _ (Bag.single n)))

def owns (n : Name) : resources.Assertion where
  predicate := ownsPredicate n
  stable := by
    intro x y r join discard own
    change x = Bag.empty at discard
    subst x
    have eq := (Bag.model.leftId y r).mp join
    exact eq.symm.subst own

def ownership : Map Space.names resources.assertions where
  toFun := owns
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ n
    apply ResourceAction.Assertion.ext resources
    funext r
    apply propext
    change r = Bag.single (p.apply n) <-> permute p.inverse r = Bag.single n
    rw [<- permuteSingle p n]
    constructor
    . intro eq
      rw [eq]
      exact action.cancelLeft p (Bag.single n)
    . intro eq
      have h := congrArg (permute p) eq
      exact (action.cancelRight p r).symm.trans h

theorem noDiscard (n : Name) : Not (forall r, (owns n).predicate.toFun r ->
    (resources.one).predicate.toFun r) := by
  intro valid
  have h := congrArg (fun r : Bag => r.count n) (valid (Bag.single n) rfl)
  simp [Bag.single, Bag.model, Bag.empty] at h

theorem noDuplication (n : Name) : Not (forall r, (owns n).predicate.toFun r ->
    (resources.tensor.toFun (owns n,owns n)).predicate.toFun r) := by
  intro valid
  let .intro x (.intro y (.intro join (.intro hx hy))) := valid (Bag.single n) rfl
  change x = Bag.single n at hx
  change y = Bag.single n at hy
  subst x y
  have h := congrArg (fun r : Bag => r.count n) join
  simp [Bag.single, Bag.add] at h

end Lucifer.Nominal.Sets.BagModel
