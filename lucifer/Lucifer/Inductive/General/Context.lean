import Lucifer.Inductive.General.Operations

namespace Lucifer.Inductive.General
open Phase

def context : Context -> Pred
  | [] => unit
  | a :: g => tensor a.interp (context g)

theorem contextClosed (g : Context) : Closed (context g) := by
  cases g <;> exact closedClose _

theorem contextSingleton (a : Formula) : context [a] = a.interp := by
  rw [context, context, tensorComm, tensorUnit a.closed]

theorem contextAppend (g d : Context) : context (g ++ d) = tensor (context g) (context d) := by
  induction g with
  | nil => exact (tensorUnit (contextClosed d)).symm
  | cons a g ih => simp only [List.cons_append, context, ih, tensorAssoc]

theorem contextPerm {g d : Context} (p : g.Perm d) : context g = context d := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [context, context, ih]
  | swap a b g =>
    simp only [context]
    rw [<- tensorAssoc, tensorComm b.interp a.interp, tensorAssoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem contextIdentity (g : Context) : context g g := by
  induction g with
  | nil => exact enter rfl
  | cons a g ih => exact tensorIntro a.identity ih

theorem contextReusable {g : Context} (h : Reusable g) : Below (context g) (box (context g)) := by
  induction g with
  | nil => exact boxUnit
  | cons a g ih =>
    let .intro b hb := h a (.head _)
    subst a
    exact fun d hd => boxMul _ _ d (tensorMono (boxDig _) (ih h.tail) d hd)

end Lucifer.Inductive.General
