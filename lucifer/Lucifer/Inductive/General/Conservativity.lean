import Lucifer.Inductive.General.Cut

namespace Lucifer.Inductive.General

def Formula.Pure : Formula -> Prop
  | .atom _ | .one | .top | .zero => True
  | .tensor a b | .lolli a b | .conj a b | .plus a b => a.Pure /\ b.Pure
  | .bang a => a.Pure
  | .mu _ => False

def Formula.erase : Formula -> Lucifer.Formula
  | .atom n => .atom n
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor a b => .tensor a.erase b.erase
  | .lolli a b => .lolli a.erase b.erase
  | .conj a b => .conj a.erase b.erase
  | .plus a b => .plus a.erase b.erase
  | .bang a => .bang a.erase
  | .mu _ => .zero

def PureContext (g : Context) : Prop := forall a, List.Mem a g -> a.Pure

namespace PureContext

theorem cons {a g} (h : a.Pure) (k : PureContext g) : PureContext (a :: g) := by
  intro b hb
  cases hb with
  | head => exact h
  | tail _ hb => exact k b hb

theorem head {a g} (h : PureContext (a :: g)) : a.Pure := h a (.head _)
theorem tail {a g} (h : PureContext (a :: g)) : PureContext g := fun b hb => h b (.tail _ hb)

theorem left {g d} (h : PureContext (g ++ d)) : PureContext g :=
  fun a ha => h a (List.mem_append.mpr (.inl ha))

theorem right {g d} (h : PureContext (g ++ d)) : PureContext d :=
  fun a ha => h a (List.mem_append.mpr (.inr ha))

end PureContext

theorem eraseReusable {g} (h : Reusable g) : Lucifer.Reusable (g.map Formula.erase) := by
  intro a ha
  let .intro b (.intro hb eq) := List.mem_map.mp ha
  let .intro c hc := h b hb
  subst b
  exact .intro c.erase eq.symm

/-- Induction invariants cannot affect a fixed-point-free end sequent once
    cuts have been removed. Neither mu rule can conclude such a sequent. -/
theorem eraseCutFree {g c} (d : CutFree g c) (hg : PureContext g) (hc : c.Pure) :
    Lucifer.CutFree (g.map Formula.erase) c.erase := by
  induction d with
  | id => exact .id
  | exchange p _ ih => exact .exchange (p.map _) (ih (fun a ha => hg a (p.mem_iff.mp ha)) hc)
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL (ih hg.tail hc)
  | tensorR _ _ ih1 ih2 =>
    simpa only [List.map_append, Formula.erase] using Lucifer.Derives.tensorR
      (ih1 hg.left hc.left) (ih2 hg.right hc.right)
  | tensorL _ ih => exact .tensorL (ih (hg.tail.cons hg.head.right |>.cons hg.head.left) hc)
  | lolliR _ ih => exact .lolliR (ih (hg.cons hc.left) hc.right)
  | lolliL _ _ ih1 ih2 =>
    simpa only [List.map_cons, List.map_append, Formula.erase] using Lucifer.Derives.lolliL
      (ih1 hg.tail.left hg.head.left) (ih2 (hg.tail.right.cons hg.head.right) hc)
  | withR _ _ ih1 ih2 => exact .withR (ih1 hg hc.left) (ih2 hg hc.right)
  | withL1 _ ih => exact .withL1 (ih (hg.tail.cons hg.head.left) hc)
  | withL2 _ ih => exact .withL2 (ih (hg.tail.cons hg.head.right) hc)
  | plusR1 _ ih => exact .plusR1 (ih hg hc.left)
  | plusR2 _ ih => exact .plusR2 (ih hg hc.right)
  | plusL _ _ ih1 ih2 =>
    exact .plusL (ih1 (hg.tail.cons hg.head.left) hc) (ih2 (hg.tail.cons hg.head.right) hc)
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote h _ ih => exact .promote (eraseReusable h) (ih hg hc)
  | derelict _ ih => exact .derelict (ih (hg.tail.cons hg.head) hc)
  | weaken _ ih => exact .weaken (ih hg.tail hc)
  | contract _ ih => exact .contract (ih (hg.cons hg.head) hc)
  | muR => exact hc.elim
  | muL => exact hg.head.elim
  | cut h => cases h

theorem pureEmbed (a : Lucifer.Formula) : (Formula.embed a).Pure := by
  induction a with
  | atom | one | top | zero => exact True.intro
  | tensor a b ia ib | lolli a b ia ib | conj a b ia ib | plus a b ia ib => exact .intro ia ib
  | bang a ia => exact ia

theorem eraseEmbed (a : Lucifer.Formula) : (Formula.embed a).erase = a := by
  induction a <;> simp_all [Formula.embed, Formula.erase]

theorem conservativity {g : Lucifer.Context} {c : Lucifer.Formula}
    (d : Provable (g.map Formula.embed) (Formula.embed c)) : Lucifer.CutFree g c := by
  have h := eraseCutFree (cutElimination d) (by
    intro a ha
    let .intro b (.intro _ eq) := List.mem_map.mp ha
    subst a
    exact pureEmbed b) (pureEmbed c)
  have eq : (g.map Formula.embed).map Formula.erase = g := by
    clear d h
    induction g with
    | nil => rfl
    | cons a g ih => simp only [List.map_cons, eraseEmbed, ih]
  rw [eq, eraseEmbed] at h
  exact h

end Lucifer.Inductive.General
