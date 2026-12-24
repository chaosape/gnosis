import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Structural
import Lucifer.Semantics.Algebra
import Lucifer.Semantics.Quotient

/-! The Lindenbaum algebra. Only this particular model uses derivability.
    Quotienting by mutual entailment gives an antisymmetric order without
    choosing representatives. -/
namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Canonical

variable {S : Signature} {N : List (Ty S.arity)} {P H}
variable {w : History S N P H}
local infixr:70 " ** " => Formula.tensor
local infixr:66 " & " => Formula.conj
local infixr:60 " -o " => Formula.lolli
local prefix:max "!" => Formula.bang
local instance : Add (Formula S N P H) := .mk Formula.plus
open Lucifer.Quotient (liftPair onTwo onThree)

abbrev Entails (A B : Formula S N P H) := Provable w [A] B

theorem compose {G : Context S N P H} {A B} (d : Provable w G A) (e : Entails (w := w) A B) : Provable w G B := by
  simpa only [List.append_nil] using Derives.cut (d := []) rfl d e

def equivalent (w : History S N P H) : Setoid (Formula S N P H) where
  r A B := Entails (w := w) A B /\ Entails (w := w) B A
  iseqv := {
    refl := fun _ => .intro .id .id
    symm := fun h => .intro h.right h.left
    trans := fun h k => .intro (compose h.left k.left) (compose k.right h.right)
  }

abbrev Value (w : History S N P H) := Quotient (equivalent w)
def denote (w : History S N P H) (A : Formula S N P H) : Value w := Quotient.mk (equivalent w) A

def le : Value w -> Value w -> Prop :=
  liftPair (Entails (w := w)) (fun h k => propext (.intro
    (fun d => compose (compose h.right d) k.left)
    (fun d => compose (compose h.left d) k.right)))

private theorem tensorMono {a b x y : Formula S N P H} (h : Entails (w := w) a b) (k : Entails (w := w) x y) :
    Entails (w := w) (a ** x) (b ** y) :=
  .tensorL (.tensorR (Gamma := [a]) (Delta := [x]) h k)

private theorem homMono {a b x y : Formula S N P H} (h : Entails (w := w) b a) (k : Entails (w := w) x y) :
    Entails (w := w) (a -o x) (b -o y) :=
  .lolliR (.exchange (.swap _ _ _) (.lolliL (Gamma := [b]) (Delta := []) h k))

private theorem meetMono {a b x y : Formula S N P H} (h : Entails (w := w) a b) (k : Entails (w := w) x y) :
    Entails (w := w) (a & x) (b & y) := .withR (.withL1 h) (.withL2 k)

private theorem joinMono {a b x y : Formula S N P H} (h : Entails (w := w) a b) (k : Entails (w := w) x y) :
    Entails (w := w) (a + x) (b + y) := .plusL (.plusR1 h) (.plusR2 k)

private theorem reusableNil : Reusable ([] : Context S N P H) := Reusable.nil

private theorem reusableCons {D : Context S N P H} {a : Formula S N P H} (u : Reusable D) :
    Reusable ((!a) :: D) := Reusable.cons u

private theorem bangMono {a b : Formula S N P H} (h : Entails (w := w) a b) : Entails (w := w) (!a) (!b) :=
  .promote (reusableCons reusableNil) (.derelict h)

def mul : Value w -> Value w -> Value w :=
  liftPair (fun a b => denote w (a ** b)) (fun h k => Quotient.sound
    (.intro (tensorMono h.left k.left) (tensorMono h.right k.right)))

def hom : Value w -> Value w -> Value w :=
  liftPair (fun a b => denote w (a -o b)) (fun h k => Quotient.sound
    (.intro (homMono h.right k.left) (homMono h.left k.right)))

def meet : Value w -> Value w -> Value w :=
  liftPair (fun a b => denote w (a & b)) (fun h k => Quotient.sound
    (.intro (meetMono h.left k.left) (meetMono h.right k.right)))

def join : Value w -> Value w -> Value w :=
  liftPair (fun a b => denote w (a + b)) (fun h k => Quotient.sound
    (.intro (joinMono h.left k.left) (joinMono h.right k.right)))

def box (u : Value w) : Value w :=
  Quotient.liftOn u (fun a => denote w (!a)) (fun _ _ h => Quotient.sound
    (.intro (bangMono h.left) (bangMono h.right)))

private theorem swap (a b : Formula S N P H) : Entails (w := w) (a ** b) (b ** a) :=
  .tensorL (.exchange (.swap _ _ _) (.tensorR (Gamma := [b]) (Delta := [a]) .id .id))

private theorem regroup (a b c : Formula S N P H) : (equivalent w).r ((a ** b) ** c) (a ** (b ** c)) := by
  constructor
  . exact .tensorL (.tensorL (.tensorR (Gamma := [a]) (Delta := [b, c]) .id
      (.tensorR (Gamma := [b]) (Delta := [c]) .id .id)))
  . have d : Provable w [a, b, c] ((a ** b) ** c) :=
      .tensorR (Gamma := [a, b]) (Delta := [c]) (.tensorR (Gamma := [a]) (Delta := [b]) .id .id) .id
    apply Derives.tensorL
    apply Derives.exchange (.swap _ _ _)
    apply Derives.tensorL
    exact .exchange (List.perm_append_singleton a [b, c]).symm d

private theorem curry (a b c : Formula S N P H) :
    Entails (w := w) (a ** b) c <-> Entails (w := w) b (a -o c) := by
  constructor
  . intro d
    exact .lolliR (compose (.tensorR (Gamma := [a]) (Delta := [b]) .id .id) d)
  . intro d
    have app : Provable w [a -o c, a] c := .lolliL (Gamma := [a]) (Delta := []) .id .id
    exact .tensorL (.exchange (.swap _ _ _) (.cut (d := [a]) rfl d app))

/-- Each operation descends to equivalence classes. Its algebraic laws
    follow from derivations on representatives. -/
def fiber (w : History S N P H) : AlgebraModel where
  Carrier := Value w
  le := le (w := w)
  refl x := Quotient.inductionOn x (fun _ => Derives.id)
  trans := by
    apply onThree
    exact fun _ _ _ h k => compose h k
  antisymm := by
    apply onTwo
    exact fun _ _ h k => Quotient.sound (And.intro h k)
  unit := denote w (.fixed .one)
  mul := mul (w := w)
  hom := hom (w := w)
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
  meet := meet (w := w)
  join := join (w := w)
  greatest := denote w (.fixed .top)
  least := denote w (.fixed .zero)
  glb := by
    apply onThree
    intro a b c
    change Entails (w := w) a (b & c) <-> Entails (w := w) a b /\ Entails (w := w) a c
    exact .intro (fun d => .intro (compose d (.withL1 .id)) (compose d (.withL2 .id)))
      (fun h => .withR h.left h.right)
  lub := by
    apply onThree
    intro a b c
    change Entails (w := w) (a + b) c <-> Entails (w := w) a c /\ Entails (w := w) b c
    exact .intro (fun d => .intro (compose (.plusR1 .id) d) (compose (.plusR2 .id) d))
      (fun h => .plusL h.left h.right)
  leTop x := Quotient.inductionOn x (fun _ => Derives.topR)
  botLe x := Quotient.inductionOn x (fun _ => Derives.zeroL)
  box := box (w := w)
  boxMono := by
    apply onTwo
    exact fun _ _ h => bangMono h
  boxUnit := Derives.oneL (.promote reusableNil .oneR)
  boxMul := by
    apply onTwo
    intro a b
    change Entails (w := w) ((!a) ** (!b)) (!(a ** b))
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
  val _ := denote w (.fixed .one)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Canonical
