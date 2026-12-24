import Lucifer.Derivation
import Lucifer.Semantics.Algebra
import Lucifer.Semantics.Quotient

/-! The Lindenbaum algebra. Only this particular model uses derivability.
    Quotienting by mutual entailment gives an antisymmetric order without
    choosing representatives. -/
namespace Lucifer.Lindenbaum
open Formula
open Lucifer.Quotient (liftPair onTwo onThree)

abbrev Entails (A B : Formula) := Provable [A] B

private theorem compose {G A B} (d : Provable G A) (e : Entails A B) : Provable G B := by
  simpa only [List.append_nil] using Derives.cut (D := []) rfl d e

def equivalent : Setoid Formula where
  r A B := Entails A B /\ Entails B A
  iseqv := {
    refl := fun _ => .intro .id .id
    symm := fun h => .intro h.right h.left
    trans := fun h k => .intro (compose h.left k.left) (compose k.right h.right)
  }

abbrev Value := Quotient equivalent
def denote (A : Formula) : Value := Quotient.mk equivalent A

def le : Value -> Value -> Prop :=
  liftPair Entails (fun h k => propext (.intro
    (fun d => compose (compose h.right d) k.left)
    (fun d => compose (compose h.left d) k.right)))

private theorem tensorMono {a b x y} (h : Entails a b) (k : Entails x y) :
    Entails (a ** x) (b ** y) :=
  .tensorL (.tensorR (G := [a]) (D := [x]) h k)

private theorem homMono {a b x y} (h : Entails b a) (k : Entails x y) :
    Entails (a -o x) (b -o y) :=
  .lolliR (.exchange (.swap _ _ _) (.lolliL (G := [b]) (D := []) h k))

private theorem meetMono {a b x y} (h : Entails a b) (k : Entails x y) :
    Entails (a & x) (b & y) := .withR (.withL1 h) (.withL2 k)

private theorem joinMono {a b x y} (h : Entails a b) (k : Entails x y) :
    Entails (a + x) (b + y) := .plusL (.plusR1 h) (.plusR2 k)

private theorem bangMono {a b} (h : Entails a b) : Entails (!a) (!b) :=
  .promote Reusable.nil.cons (.derelict h)

def mul : Value -> Value -> Value :=
  liftPair (fun a b => denote (a ** b)) (fun h k => Quotient.sound
    (.intro (tensorMono h.left k.left) (tensorMono h.right k.right)))

def hom : Value -> Value -> Value :=
  liftPair (fun a b => denote (a -o b)) (fun h k => Quotient.sound
    (.intro (homMono h.right k.left) (homMono h.left k.right)))

def meet : Value -> Value -> Value :=
  liftPair (fun a b => denote (a & b)) (fun h k => Quotient.sound
    (.intro (meetMono h.left k.left) (meetMono h.right k.right)))

def join : Value -> Value -> Value :=
  liftPair (fun a b => denote (a + b)) (fun h k => Quotient.sound
    (.intro (joinMono h.left k.left) (joinMono h.right k.right)))

def box (u : Value) : Value :=
  Quotient.liftOn u (fun a => denote (!a)) (fun _ _ h => Quotient.sound
    (.intro (bangMono h.left) (bangMono h.right)))

private theorem swap (a b : Formula) : Entails (a ** b) (b ** a) :=
  .tensorL (.exchange (.swap _ _ _) (.tensorR (G := [b]) (D := [a]) .id .id))

private theorem regroup (a b c : Formula) : equivalent.r ((a ** b) ** c) (a ** (b ** c)) := by
  constructor
  . exact .tensorL (.tensorL (.tensorR (G := [a]) (D := [b, c]) .id
      (.tensorR (G := [b]) (D := [c]) .id .id)))
  . have d : Provable [a, b, c] ((a ** b) ** c) :=
      .tensorR (G := [a, b]) (D := [c]) (.tensorR (G := [a]) (D := [b]) .id .id) .id
    apply Derives.tensorL
    apply Derives.exchange (.swap _ _ _)
    apply Derives.tensorL
    exact .exchange (List.perm_append_singleton a [b, c]).symm d

private theorem curry (a b c : Formula) :
    Entails (a ** b) c <-> Entails b (a -o c) := by
  constructor
  . intro d
    exact .lolliR (compose (.tensorR (G := [a]) (D := [b]) .id .id) d)
  . intro d
    have app : Provable [a -o c, a] c := .lolliL (G := [a]) (D := []) .id .id
    exact .tensorL (.exchange (.swap _ _ _) (.cut (D := [a]) rfl d app))

/-- Each operation descends to equivalence classes. Its algebraic laws
    follow from derivations on representatives. -/
def model : AlgebraModel where
  Carrier := Value
  le := le
  refl x := Quotient.inductionOn x (fun _ => Derives.id)
  trans := by
    apply onThree
    exact fun _ _ _ h k => compose h k
  antisymm := by
    apply onTwo
    exact fun _ _ h k => Quotient.sound (And.intro h k)
  unit := denote one
  mul := mul
  hom := hom
  leftId := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    apply Quotient.sound
    exact And.intro (.tensorL (.oneL .id)) (.tensorR (G := []) (D := [a]) .oneR .id)
  comm := by
    apply onTwo
    exact fun a b => Quotient.sound (And.intro (swap a b) (swap b a))
  assoc := by
    apply onThree
    exact fun a b c => Quotient.sound (regroup a b c)
  residual := by
    apply onThree
    exact curry
  meet := meet
  join := join
  greatest := denote top
  least := denote zero
  glb := by
    apply onThree
    intro a b c
    change Entails a (b & c) <-> Entails a b /\ Entails a c
    exact .intro (fun d => .intro (compose d (.withL1 .id)) (compose d (.withL2 .id)))
      (fun h => .withR h.left h.right)
  lub := by
    apply onThree
    intro a b c
    change Entails (a + b) c <-> Entails a c /\ Entails b c
    exact .intro (fun d => .intro (compose (.plusR1 .id) d) (compose (.plusR2 .id) d))
      (fun h => .plusL h.left h.right)
  leTop x := Quotient.inductionOn x (fun _ => Derives.topR)
  botLe x := Quotient.inductionOn x (fun _ => Derives.zeroL)
  box := box
  boxMono := by
    apply onTwo
    exact fun _ _ h => bangMono h
  boxUnit := Derives.oneL (.promote Reusable.nil .oneR)
  boxMul := by
    apply onTwo
    intro a b
    change Entails ((!a) ** (!b)) (!(a ** b))
    exact .tensorL (.promote (Reusable.cons Reusable.nil.cons)
      (.tensorR (G := [!a]) (D := [!b]) (.derelict .id) (.derelict .id)))
  unbox x := Quotient.inductionOn x (fun _ => Derives.derelict .id)
  dig x := Quotient.inductionOn x (fun _ => Derives.promote Reusable.nil.cons .id)
  drop x := Quotient.inductionOn x (fun _ => Derives.weaken .oneR)
  copy := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    exact Derives.contract (.tensorR (G := [!a]) (D := [!a]) .id .id)
  val i := denote (atom i)

end Lucifer.Lindenbaum
