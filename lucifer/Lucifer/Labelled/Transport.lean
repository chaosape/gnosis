import Lucifer.Labelled.Derivation

namespace Lucifer.Labelled

def Formula.subst {L K} (f : L -> Formula K) : Formula L -> Formula K
  | .atom a => f a
  | .one => .one
  | .tensor A B => .tensor (subst f A) (subst f B)
  | .lolli A B => .lolli (subst f A) (subst f B)
  | .conj A B => .conj (subst f A) (subst f B)
  | .plus A B => .plus (subst f A) (subst f B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (subst f A)

def Formula.toNat {L} (f : L -> Nat) : Formula L -> Lucifer.Formula
  | .atom a => .atom (f a)
  | .one => .one
  | .tensor A B => .tensor (toNat f A) (toNat f B)
  | .lolli A B => .lolli (toNat f A) (toNat f B)
  | .conj A B => .conj (toNat f A) (toNat f B)
  | .plus A B => .plus (toNat f A) (toNat f B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (toNat f A)

def Formula.ofNat {L} (f : Nat -> Formula L) : Lucifer.Formula -> Formula L
  | .atom a => f a
  | .one => .one
  | .tensor A B => .tensor (ofNat f A) (ofNat f B)
  | .lolli A B => .lolli (ofNat f A) (ofNat f B)
  | .conj A B => .conj (ofNat f A) (ofNat f B)
  | .plus A B => .plus (ofNat f A) (ofNat f B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (ofNat f A)

def Formula.map {L K} (f : L -> K) : Formula L -> Formula K := Formula.subst (fun a => .atom (f a))

theorem Formula.substIdentity {L} (A : Formula L) : A.subst Formula.atom = A := by
  induction A <;> simp_all only [subst]

theorem Formula.substComposition {L K J} (A : Formula L) (f : L -> Formula K) (g : K -> Formula J) :
    (A.subst f).subst g = A.subst (fun a => (f a).subst g) := by
  induction A <;> simp_all only [subst]

theorem reusableSubst {L K} (f : L -> Formula K) {G} (h : Reusable G) :
    Reusable (G.map (Formula.subst f)) := by
  intro B hb
  let .intro A ha := List.mem_map.mp hb
  let .intro C hc := h ha.1
  rw [<- ha.2, hc]
  exact .intro _ rfl

theorem reusableToNat {L} (f : L -> Nat) {G} (h : Reusable G) :
    Lucifer.Reusable (G.map (Formula.toNat f)) := by
  intro B hb
  let .intro A ha := List.mem_map.mp hb
  let .intro C hc := h ha.1
  rw [<- ha.2, hc]
  exact .intro _ rfl

theorem reusableOfNat {L} (f : Nat -> Formula L) {G} (h : Lucifer.Reusable G) :
    Reusable (G.map (Formula.ofNat f)) := by
  intro B hb
  let .intro A ha := List.mem_map.mp hb
  let .intro C hc := h ha.1
  rw [<- ha.2, hc]
  exact .intro _ rfl

theorem Derives.subst {L K m} {G : Context L} {C} (p : Derives m G C) (f : L -> Formula K) :
    Derives m (G.map (Formula.subst f)) (Formula.subst f C) := by
  induction p with
  | id => exact .id
  | oneR => exact .oneR
  | topR => exact .topR
  | zeroL => exact .zeroL
  | exchange perm _ ih => exact .exchange (perm.map _) ih
  | oneL _ ih => exact .oneL ih
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | tensorR _ _ ih jh => simpa only [List.map_append, Formula.subst] using Derives.tensorR ih jh
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, Formula.subst] using Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | plusL _ _ ih jh => exact .plusL ih jh
  | promote h _ ih => exact .promote (reusableSubst f h) ih
  | cut mode _ _ ih jh => simpa only [List.map_append] using Derives.cut mode ih jh

theorem Derives.toNat {L m} {G : Context L} {C} (p : Derives m G C) (f : L -> Nat) :
    Lucifer.Derives m (G.map (Formula.toNat f)) (Formula.toNat f C) := by
  induction p with
  | id => exact .id
  | oneR => exact .oneR
  | topR => exact .topR
  | zeroL => exact .zeroL
  | exchange perm _ ih => exact .exchange (perm.map _) ih
  | oneL _ ih => exact .oneL ih
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | tensorR _ _ ih jh => simpa only [List.map_append, Formula.toNat] using Lucifer.Derives.tensorR ih jh
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, Formula.toNat] using Lucifer.Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | plusL _ _ ih jh => exact .plusL ih jh
  | promote h _ ih => exact .promote (reusableToNat f h) ih
  | cut mode _ _ ih jh => simpa only [List.map_append] using Lucifer.Derives.cut mode ih jh

theorem Derives.ofNat {L m G C} (p : Lucifer.Derives m G C) (f : Nat -> Formula L) :
    Derives m (G.map (Formula.ofNat f)) (Formula.ofNat f C) := by
  induction p with
  | id => exact .id
  | oneR => exact .oneR
  | topR => exact .topR
  | zeroL => exact .zeroL
  | exchange perm _ ih => exact .exchange (perm.map _) ih
  | oneL _ ih => exact .oneL ih
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | tensorR _ _ ih jh => simpa only [List.map_append, Formula.ofNat] using Derives.tensorR ih jh
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, Formula.ofNat] using Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | plusL _ _ ih jh => exact .plusL ih jh
  | promote h _ ih => exact .promote (reusableOfNat f h) ih
  | cut mode _ _ ih jh => simpa only [List.map_append] using Derives.cut mode ih jh

theorem Derives.ofCutFree {L} {G : Context L} {C} (p : Derives .free G C) (m : Mode) :
    Derives m G C := by
  induction p with
  | id => exact .id
  | oneR => exact .oneR
  | topR => exact .topR
  | zeroL => exact .zeroL
  | exchange perm _ ih => exact .exchange perm ih
  | oneL _ ih => exact .oneL ih
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | tensorR _ _ ih jh => exact .tensorR ih jh
  | lolliL _ _ ih jh => exact .lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | plusL _ _ ih jh => exact .plusL ih jh
  | promote h _ ih => exact .promote h ih
  | cut eq => cases eq

end Lucifer.Labelled
