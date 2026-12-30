import Logic.Reasoning.Higher.Horn.Model
import Logic.Reasoning.Higher.Cut

/-! A finite proof may cite any ground instance of a fixed relation
on data. Models may extend it, for example to test an invariant. -/
namespace Gnosis.Verifier.LocalEvidence
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Subst
open Horn (Code encode read observe)

abbrev Facts := Nat -> Bits -> Prop

private def testAt (f : Facts) (n : Nat) : (a : Ty) -> SyntaxValue [] a -> Prop
  | .arr (.arr .code (.arr .code .code)) (.arr .code .code), z => f n (observe z)
  | _, _ => False

def model (f : Facts) : Model [] where
  frame := trivialModel.frame
  test := fun {a} n _ z => testAt f n a z
  future := fun _ h => h

def Supported (f : Facts) (A : Formula []) :=
  exists H, (forall B, List.Mem B H -> exists n d, B = .rel n (encode d) /\ f n d) /\
    Derives .free H A

variable {f g : Facts} {B C : Formula []} {n : Nat} {d : Bits}

theorem Supported.test (h : f n d) : Supported f (.rel n (encode d)) := by
  refine .intro [_] (.intro ?_ (.hyp _ (.head _)))
  intro _ mem
  cases mem with
  | head => exact .intro n (.intro d (.intro rfl h))
  | tail _ m => cases m

theorem Supported.pair (l : Supported f B) (r : Supported f C) : Supported f (.conj B C) := by
  let .intro H (.intro a h) := l
  let .intro K (.intro b k) := r
  refine .intro (H ++ K) (.intro ?_ (.pair _ _
    (Inclusion.transport h (fun m => List.mem_append_left _ m))
    (Inclusion.transport k (fun m => List.mem_append_right _ m))))
  intro A mem
  exact (List.mem_append.mp mem).elim (a A) (b A)

theorem Supported.closed (p : Derives .free [] B) : Supported f B :=
  .intro [] (.intro (fun _ m => nomatch m) p)

theorem Supported.sound (h : Supported f B) (ok : forall i t, f i t -> g i t) :
    Forces (model g) () empty B := by
  let .intro H (.intro valid p) := h
  apply p.soundness
  intro A mem
  let .intro i (.intro t (.intro eq hit)) := valid A mem
  rw [eq]
  change g i (read (image empty (encode t)))
  rw [Horn.image_encode, Horn.read_encode]
  exact ok i t hit

end Gnosis.Verifier.LocalEvidence
