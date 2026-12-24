import Lucifer.Inductive.General.Candidate

namespace Lucifer.Inductive.General
open Phase

mutual
  def Formula.interp : Formula -> Pred
    | .atom n => fun g => CutFree g (.atom n)
    | .one => unit
    | .zero => bottom
    | .top => greatest
    | .tensor a b => tensor a.interp b.interp
    | .lolli a b => hom a.interp b.interp
    | .conj a b => meet a.interp b.interp
    | .plus a b => join a.interp b.interp
    | .bang a => box a.interp
    | .mu b => least b.interp
  def Body.interp : Body -> Pred -> Pred
    | .recur, x => x
    | .fixed a, _ => a.interp
    | .tensor a b, x => tensor (a.interp x) (b.interp x)
    | .lolli a b, x => hom a.interp (b.interp x)
    | .conj a b, x => meet (a.interp x) (b.interp x)
    | .plus a b, x => join (a.interp x) (b.interp x)
    | .bang a, x => box (a.interp x)
end

theorem Body.interpMono (b : Body) : Monotone b.interp := by
  intro x y h
  cases b with
  | recur => exact h
  | fixed => exact fun _ h => h
  | tensor a b => exact tensorMono (a.interpMono h) (b.interpMono h)
  | lolli a b => exact fun g hg d hd => b.interpMono h _ (hg d hd)
  | conj a b => exact fun g hg => .intro (a.interpMono h g hg.left) (b.interpMono h g hg.right)
  | plus a b => exact joinMono (a.interpMono h) (b.interpMono h)
  | bang a => exact boxMono (a.interpMono h)
termination_by structural b

mutual
  /-- Identity membership and reflection are proved together. -/
  theorem Formula.fundamental (a : Formula) : Candidate a a.interp := by
    cases a with
    | atom n => exact Candidate.proof _
    | one => exact Candidate.one
    | zero => exact Candidate.zero
    | top => exact Candidate.top
    | tensor a b => exact Candidate.tensor a.fundamental b.fundamental
    | lolli a b => exact Candidate.lolli a.fundamental b.fundamental
    | conj a b => exact Candidate.conj a.fundamental b.fundamental
    | plus a b => exact Candidate.plus a.fundamental b.fundamental
    | bang a => exact Candidate.bang a.fundamental
    | mu b => exact Candidate.mu b b.interp b.interpMono (fun h => b.fundamental h)
  theorem Body.fundamental (b : Body) {i x} (h : Candidate i x) :
      Candidate (b.fill i) (b.interp x) := by
    cases b with
    | recur => exact h
    | fixed a => exact a.fundamental
    | tensor a b => exact Candidate.tensor (a.fundamental h) (b.fundamental h)
    | lolli a b => exact Candidate.lolli a.fundamental (b.fundamental h)
    | conj a b => exact Candidate.conj (a.fundamental h) (b.fundamental h)
    | plus a b => exact Candidate.plus (a.fundamental h) (b.fundamental h)
    | bang a => exact Candidate.bang (a.fundamental h)
end

theorem Body.interpFill (b : Body) (i : Formula) : (b.fill i).interp = b.interp i.interp := by
  cases b with
  | recur | fixed => rfl
  | tensor a b | lolli a b | conj a b | plus a b =>
    simp only [Body.fill, Formula.interp, Body.interp]
    first
    | rw [a.interpFill i, b.interpFill i]
    | rw [b.interpFill i]
  | bang a => simp only [Body.fill, Formula.interp, Body.interp, a.interpFill i]
termination_by structural b

theorem Formula.closed (a : Formula) : Closed a.interp := a.fundamental.closed

theorem Formula.identity (a : Formula) : a.interp [a] := a.fundamental.identity

theorem Formula.reflects (a : Formula) {g} (h : a.interp g) : CutFree g a :=
  a.fundamental.reflects g h

end Lucifer.Inductive.General
