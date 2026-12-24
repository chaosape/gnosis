import Lucifer.HigherOrder.Quantified.Derivation
import Lucifer.Semantics.Algebra
import Lucifer.Semantics.Quotient

/-! The Lindenbaum algebra. Only this particular model uses derivability.
    Quotienting by mutual entailment gives an antisymmetric order without
    choosing representatives. -/
namespace Lucifer.HigherOrder.Quantified.Indexed.Canonical

variable {S : Signature} {p : Ty S.arity}
open Quantified.Formula
variable {H : List (Ty S.arity)}
local infixr:70 " ** " => Quantified.Formula.tensor
local infixr:66 " & " => Quantified.Formula.conj
local infixr:60 " -o " => Quantified.Formula.lolli
local prefix:max "!" => Quantified.Formula.bang
local instance : Add (Quantified.Formula S p H) := .mk Quantified.Formula.plus
open Lucifer.Quotient (liftPair onTwo onThree)

abbrev Entails (A B : Formula S p H) := Provable [A] B

theorem compose {G : Context S p H} {A B} (d : Provable G A) (e : Entails A B) : Provable G B := by
  simpa only [List.append_nil] using Derives.cut (Delta := []) rfl d e

def equivalent (S : Signature) (p : Ty S.arity) (H : List (Ty S.arity)) : Setoid (Formula S p H) where
  r A B := Entails A B /\ Entails B A
  iseqv := {
    refl := fun _ => .intro .id .id
    symm := fun h => .intro h.right h.left
    trans := fun h k => .intro (compose h.left k.left) (compose k.right h.right)
  }

abbrev Value (S : Signature) (p : Ty S.arity) (H : List (Ty S.arity)) := Quotient (equivalent S p H)
def denote (A : Formula S p H) : Value S p H := Quotient.mk (equivalent S p H) A

def le : Value S p H -> Value S p H -> Prop :=
  liftPair Entails (fun h k => propext (.intro
    (fun d => compose (compose h.right d) k.left)
    (fun d => compose (compose h.left d) k.right)))

private theorem tensorMono {a b x y : Formula S p H} (h : Entails a b) (k : Entails x y) :
    Entails (a ** x) (b ** y) :=
  .tensorL (.tensorR (Gamma := [a]) (Delta := [x]) h k)

private theorem homMono {a b x y : Formula S p H} (h : Entails b a) (k : Entails x y) :
    Entails (a -o x) (b -o y) :=
  .lolliR (.exchange (.swap _ _ _) (.lolliL (Gamma := [b]) (Delta := []) h k))

private theorem meetMono {a b x y : Formula S p H} (h : Entails a b) (k : Entails x y) :
    Entails (a & x) (b & y) := .withR (.withL1 h) (.withL2 k)

private theorem joinMono {a b x y : Formula S p H} (h : Entails a b) (k : Entails x y) :
    Entails (a + x) (b + y) := .plusL (.plusR1 h) (.plusR2 k)

private theorem reusableNil : Reusable ([] : Context S p H) := fun _ h => nomatch h

private theorem reusableCons {D : Context S p H} {a : Formula S p H} (u : Reusable D) :
    Reusable ((!a) :: D) := by
  intro x hx
  cases hx with
  | head => exact .intro a rfl
  | tail _ h => exact u _ h

private theorem bangMono {a b : Formula S p H} (h : Entails a b) : Entails (!a) (!b) :=
  .promote (reusableCons reusableNil) (.derelict h)

def mul : Value S p H -> Value S p H -> Value S p H :=
  liftPair (fun a b => denote (a ** b)) (fun h k => Quotient.sound
    (.intro (tensorMono h.left k.left) (tensorMono h.right k.right)))

def hom : Value S p H -> Value S p H -> Value S p H :=
  liftPair (fun a b => denote (a -o b)) (fun h k => Quotient.sound
    (.intro (homMono h.right k.left) (homMono h.left k.right)))

def meet : Value S p H -> Value S p H -> Value S p H :=
  liftPair (fun a b => denote (a & b)) (fun h k => Quotient.sound
    (.intro (meetMono h.left k.left) (meetMono h.right k.right)))

def join : Value S p H -> Value S p H -> Value S p H :=
  liftPair (fun a b => denote (a + b)) (fun h k => Quotient.sound
    (.intro (joinMono h.left k.left) (joinMono h.right k.right)))

def box (u : Value S p H) : Value S p H :=
  Quotient.liftOn u (fun a => denote (!a)) (fun _ _ h => Quotient.sound
    (.intro (bangMono h.left) (bangMono h.right)))

private theorem swap (a b : Formula S p H) : Entails (a ** b) (b ** a) :=
  .tensorL (.exchange (.swap _ _ _) (.tensorR (Gamma := [b]) (Delta := [a]) .id .id))

private theorem regroup (a b c : Formula S p H) : (equivalent S p H).r ((a ** b) ** c) (a ** (b ** c)) := by
  constructor
  . exact .tensorL (.tensorL (.tensorR (Gamma := [a]) (Delta := [b, c]) .id
      (.tensorR (Gamma := [b]) (Delta := [c]) .id .id)))
  . have d : Provable [a, b, c] ((a ** b) ** c) :=
      .tensorR (Gamma := [a, b]) (Delta := [c]) (.tensorR (Gamma := [a]) (Delta := [b]) .id .id) .id
    apply Derives.tensorL
    apply Derives.exchange (.swap _ _ _)
    apply Derives.tensorL
    exact .exchange (List.perm_append_singleton a [b, c]).symm d

private theorem curry (a b c : Formula S p H) :
    Entails (a ** b) c <-> Entails b (a -o c) := by
  constructor
  . intro d
    exact .lolliR (compose (.tensorR (Gamma := [a]) (Delta := [b]) .id .id) d)
  . intro d
    have app : Provable [a -o c, a] c := .lolliL (Gamma := [a]) (Delta := []) .id .id
    exact .tensorL (.exchange (.swap _ _ _) (.cut (Delta := [a]) rfl d app))

/-- Each operation descends to equivalence classes. Its algebraic laws
    follow from derivations on representatives. -/
def fiber (S : Signature) (p : Ty S.arity) (H : List (Ty S.arity)) : AlgebraModel where
  Carrier := Value S p H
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
    exact And.intro (.tensorL (.oneL .id)) (.tensorR (Gamma := []) (Delta := [a]) .oneR .id)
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
  boxUnit := Derives.oneL (.promote reusableNil .oneR)
  boxMul := by
    apply onTwo
    intro a b
    change Entails ((!a) ** (!b)) (!(a ** b))
    exact .tensorL (.promote (reusableCons (reusableCons reusableNil))
      (.tensorR (Gamma := [!a]) (Delta := [!b]) (.derelict .id) (.derelict .id)))
  unbox x := Quotient.inductionOn x (fun _ => Derives.derelict .id)
  dig x := Quotient.inductionOn x (fun _ => Derives.promote (reusableCons reusableNil) .id)
  drop x := Quotient.inductionOn x (fun _ => Derives.weaken .oneR)
  copy := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    exact Derives.contract (.tensorR (Gamma := [!a]) (Delta := [!a]) .id .id)
  val _ := denote one

end Lucifer.HigherOrder.Quantified.Indexed.Canonical
