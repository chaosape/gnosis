import Lucifer.Nominal.Sets.Action

namespace Lucifer.Nominal.Sets
universe u v w

/-- The usual conjugation action on functions. This action exists on the
    full function type; only its finitely supported elements form an arrow. -/
def functionAction (X : Space.{u}) (Y : Space.{v}) : Action (X.Carrier -> Y.Carrier) where
  act := fun p f x => Y.action.act p (f (X.action.act p.inverse x))
  identity := fun f => by
    funext x
    simp only [Permutation.inverseIdentity, X.action.identity, Y.action.identity]
  compose := fun p q f => by
    funext x
    simp only [Permutation.inverseCompose, X.action.compose, Y.action.compose]

theorem functionSupport {X : Space.{u}} {Y : Space.{v}} {S : List Name} {f : X.Carrier -> Y.Carrier} :
    (functionAction X Y).Supports S f <->
      forall p, p.Fixes S -> forall x, f (X.action.act p x) = Y.action.act p (f x) := by
  constructor
  . intro supported p fixed x
    have result := congrFun (supported p fixed) (X.action.act p x)
    change Y.action.act p (f (X.action.act p.inverse (X.action.act p x))) = f (X.action.act p x) at result
    rw [X.action.cancelLeft] at result
    exact result.symm
  . intro equivariant p fixed
    funext x
    change Y.action.act p (f (X.action.act p.inverse x)) = f x
    have result := equivariant p fixed (X.action.act p.inverse x)
    rw [X.action.cancelRight] at result
    exact result.symm

/-- Every arrow value carries a proof of finite support. No arbitrary
    function is implicitly admitted to this carrier. -/
structure Map (X : Space.{u}) (Y : Space.{v}) where
  toFun : X.Carrier -> Y.Carrier
  finite : Exists fun S : List Name => (functionAction X Y).Supports S toFun

namespace Map

theorem ext {X : Space.{u}} {Y : Space.{v}} {f g : Map X Y} (same : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases same
  rfl

def rename {X : Space.{u}} {Y : Space.{v}} (p : Permutation) (f : Map X Y) : Map X Y where
  toFun := (functionAction X Y).act p f.toFun
  finite := by
    let .intro S support := f.finite
    exact .intro (S.map p.apply) ((functionAction X Y).supportTransport support p)

end Map

namespace Space

abbrev arrow (X : Space.{u}) (Y : Space.{v}) : Space where
  Carrier := Map X Y
  action := {
    act := Map.rename
    identity := fun f => Map.ext ((functionAction X Y).identity f.toFun)
    compose := fun p q f => Map.ext ((functionAction X Y).compose p q f.toFun) }
  finite := by
    intro f
    let .intro S support := f.finite
    exact .intro S (fun p fixed => Map.ext (support p fixed))

end Space

namespace Map

def identity (X : Space.{u}) : Map X X where
  toFun := id
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

def constant (X : Space.{u}) {Y : Space.{v}} (y : Y.Carrier) : Map X Y where
  toFun := fun _ => y
  finite := by
    let .intro S support := Y.finite y
    exact .intro S (functionSupport.mpr (fun p fixed _ => (support p fixed).symm))

def compose {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (f : Map Y Z) (g : Map X Y) : Map X Z where
  toFun := fun x => f.toFun (g.toFun x)
  finite := by
    let .intro S sf := f.finite
    let .intro T sg := g.finite
    refine .intro (S ++ T) (functionSupport.mpr (fun p fixed x => ?_))
    have both := Permutation.fixesAppend.mp fixed
    rw [functionSupport.mp sg p both.2, functionSupport.mp sf p both.1]

def pair {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (f : Map X Y) (g : Map X Z) : Map X (Y.product Z) where
  toFun := fun x => (f.toFun x, g.toFun x)
  finite := by
    let .intro S sf := f.finite
    let .intro T sg := g.finite
    refine .intro (S ++ T) (functionSupport.mpr (fun p fixed x => ?_))
    have both := Permutation.fixesAppend.mp fixed
    exact Prod.ext (functionSupport.mp sf p both.1 x) (functionSupport.mp sg p both.2 x)

def first (X : Space.{u}) (Y : Space.{v}) : Map (X.product Y) X where
  toFun := Prod.fst
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

def second (X : Space.{u}) (Y : Space.{v}) : Map (X.product Y) Y where
  toFun := Prod.snd
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

def application (X : Space.{u}) (Y : Space.{v}) : Map ((X.arrow Y).product X) Y where
  toFun := fun fx => fx.1.toFun fx.2
  finite := by
    refine .intro [] (functionSupport.mpr (fun p fixed fx => ?_))
    change Y.action.act p (fx.1.toFun (X.action.act p.inverse (X.action.act p fx.2))) = _
    rw [X.action.cancelLeft]

def fixArgument {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (f : Map (X.product Y) Z) (x : X.Carrier) : Map Y Z where
  toFun := fun y => f.toFun (x,y)
  finite := by
    let .intro S sf := f.finite
    let .intro T sx := X.finite x
    refine .intro (S ++ T) (functionSupport.mpr (fun p fixed y => ?_))
    have both := Permutation.fixesAppend.mp fixed
    have result := functionSupport.mp sf p both.1 (x,y)
    change f.toFun (X.action.act p x, Y.action.act p y) = Z.action.act p (f.toFun (x,y)) at result
    rw [sx p both.2] at result
    exact result

def curry {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (f : Map (X.product Y) Z) : Map X (Y.arrow Z) where
  toFun := fixArgument f
  finite := by
    let .intro S sf := f.finite
    refine .intro S (functionSupport.mpr (fun p fixed x => ?_))
    apply Map.ext
    funext y
    have result := functionSupport.mp sf p fixed (x,Y.action.act p.inverse y)
    change f.toFun (X.action.act p x, Y.action.act p (Y.action.act p.inverse y)) =
      Z.action.act p (f.toFun (x,Y.action.act p.inverse y)) at result
    rw [Y.action.cancelRight] at result
    exact result

def uncurry {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (f : Map X (Y.arrow Z)) : Map (X.product Y) Z :=
  (application Y Z).compose ((f.compose (first X Y)).pair (second X Y))

theorem curryBeta {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (f : Map (X.product Y) Z)
    (x : X.Carrier) (y : Y.Carrier) : ((curry f).toFun x).toFun y = f.toFun (x,y) := rfl

theorem curryEta {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (f : Map X (Y.arrow Z)) :
    curry (uncurry f) = f := by
  apply Map.ext
  funext x
  apply Map.ext
  funext y
  rfl

theorem uncurryCurry {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (f : Map (X.product Y) Z) :
    uncurry (curry f) = f := by
  apply Map.ext
  funext xy
  cases xy
  rfl

end Map
end Lucifer.Nominal.Sets
