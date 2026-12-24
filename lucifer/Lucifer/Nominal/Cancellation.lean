import Lucifer.Nominal.Bags

namespace Lucifer.Nominal.Cancellation
open Bag

/-- Pointwise exclusive-or of counts. Equal resources cancel at every name. -/
def combine (x y : Bag) : Bag where
  count n := x.count n ^^^ y.count n
  finite := by
    let .intro xs hx := x.finite
    let .intro ys hy := y.finite
    refine .intro (xs ++ ys) (fun n hn => ?_)
    have h := outsideAppend.mp hn
    rw [hx n h.1, hy n h.2]
    rfl

def model : PartialModel where
  Resource := Bag
  unit := empty
  Join x y r := combine x y = r
  unique := fun h k => h.symm.trans k
  leftId := by
    intro x r
    have h : combine empty x = x := Bag.ext fun n => Nat.zero_xor (x.count n)
    change combine empty x = r <-> r = x
    rw [h, eq_comm]
  comm := by
    rintro x y _ rfl
    exact Bag.ext fun n => Nat.xor_comm (y.count n) (x.count n)
  reassoc := by
    rintro x y z _ _ rfl rfl
    exact .intro (combine y z) (.intro rfl (Bag.ext fun n => (Nat.xor_assoc _ _ _).symm))
  val a r := r = single a

theorem joinRename {x y r : Bag} (h : model.Join x y r) (a b : Name) :
    model.Join (rename a b x) (rename a b y) (rename a b r) := by
  cases h
  rfl

/-- The predicate used in the counterexample has empty parameter support. -/
theorem singleSupported : SupportsFamily [] (fun n r => r = single n) := by
  intro a b _ _ n r
  change rename a b r = single (swap a b n) <-> r = single n
  rw [<- renameSingle]
  exact .intro (fun h => by simpa only [renameTwice] using congrArg (rename a b) h)
    (congrArg (rename a b))

theorem hiddenSplit :
    Cofinite (fun a => model.star (fun x => x = single a) (fun y => y = single a) empty) /\
    Not (model.star (fun x => Cofinite (fun a => x = single a))
                    (fun y => Cofinite (fun a => y = single a)) empty) := by
  constructor
  . refine .intro [] (fun a _ => model.starIntro ?_ rfl rfl)
    exact Bag.ext fun n => Nat.xor_self ((single a).count n)
  . intro h
    let .intro x (.intro _ (.intro _ (.intro (.intro E he) _))) := h
    let .intro S hs := x.finite
    let .intro a ha := existsFresh (E ++ S)
    have fresh := outsideAppend.mp ha
    have zero := hs a fresh.2
    rw [he a fresh.1] at zero
    simp [single] at zero

end Lucifer.Nominal.Cancellation
