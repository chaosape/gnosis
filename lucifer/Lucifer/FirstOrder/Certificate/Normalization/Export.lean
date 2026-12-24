import Lucifer.FirstOrder.Certificate.Normalization.Proof
import Lucifer.FirstOrder.Certificate.Complete

namespace Lucifer.FirstOrder.Certificate.Normalization

/-- Export preserves the full typed variable scope of every rule. -/
def Proof.toTree {m H} {G : Context H} {A : Formula H} (p : Proof m G A) : Tree :=
  match p with
  | @Proof.id _ H A => .node (H := H) (.identity A) []
  | @Proof.exchange _ H G D C _ p => .node (H := H) (.exchange G D C) [p.toTree]
  | @Proof.oneR _ H  => .node (H := H) (.oneR) []
  | @Proof.oneL _ H G C p => .node (H := H) (.oneL G C) [p.toTree]
  | @Proof.tensorR _ H G D A B p q => .node (H := H) (.tensorR G D A B) [p.toTree, q.toTree]
  | @Proof.tensorL _ H G A B C p => .node (H := H) (.tensorL G A B C) [p.toTree]
  | @Proof.lolliR _ H G A B p => .node (H := H) (.lolliR G A B) [p.toTree]
  | @Proof.lolliL _ H G D A B C p q => .node (H := H) (.lolliL G D A B C) [p.toTree, q.toTree]
  | @Proof.withR _ H G A B p q => .node (H := H) (.withR G A B) [p.toTree, q.toTree]
  | @Proof.withL1 _ H G A B C p => .node (H := H) (.withL1 G A B C) [p.toTree]
  | @Proof.withL2 _ H G A B C p => .node (H := H) (.withL2 G A B C) [p.toTree]
  | @Proof.plusR1 _ H G A B p => .node (H := H) (.plusR1 G A B) [p.toTree]
  | @Proof.plusR2 _ H G A B p => .node (H := H) (.plusR2 G A B) [p.toTree]
  | @Proof.plusL _ H G A B C p q => .node (H := H) (.plusL G A B C) [p.toTree, q.toTree]
  | @Proof.topR _ H G => .node (H := H) (.topR G) []
  | @Proof.zeroL _ H G C => .node (H := H) (.zeroL G C) []
  | @Proof.promote _ H G A _ p => .node (H := H) (.promote G A) [p.toTree]
  | @Proof.derelict _ H G A C p => .node (H := H) (.derelict G A C) [p.toTree]
  | @Proof.weaken _ H G A C p => .node (H := H) (.weaken G A C) [p.toTree]
  | @Proof.contract _ H G A C p => .node (H := H) (.contract G A C) [p.toTree]
  | @Proof.allR _ H G s A p => .node (H := H) (.allR G s A) [p.toTree]
  | @Proof.allL _ H G s A t C p => .node (H := H) (.allL G s A t C) [p.toTree]
  | @Proof.exR _ H G s A t p => .node (H := H) (.exR G s A t) [p.toTree]
  | @Proof.exL _ H G s A C p => .node (H := H) (.exL G s A C) [p.toTree]
  | @Proof.cut _ H G D A C _ p q => .node (H := H) (.cut G D A C) [p.toTree, q.toTree]
termination_by structural p

theorem Proof.toTreeAccepted {m H} {G : Context H} {A : Formula H} (p : Proof m G A) :
    accepts p.toTree (.mk H G A) = true := by
  induction p with
  | @id H A => exact nodeAccepted (H := H) (.identity A) _ rfl .nil
  | @exchange H G D C h p ihp => exact nodeAccepted (H := H) (.exchange G D C) _ (decide_eq_true h) (.cons ihp .nil)
  | @oneR H => exact nodeAccepted (H := H) (.oneR) _ rfl .nil
  | @oneL H G C p ihp => exact nodeAccepted (H := H) (.oneL G C) _ rfl (.cons ihp .nil)
  | @tensorR H G D A B p q ihp ihq => exact nodeAccepted (H := H) (.tensorR G D A B) _ rfl (.cons ihp (.cons ihq .nil))
  | @tensorL H G A B C p ihp => exact nodeAccepted (H := H) (.tensorL G A B C) _ rfl (.cons ihp .nil)
  | @lolliR H G A B p ihp => exact nodeAccepted (H := H) (.lolliR G A B) _ rfl (.cons ihp .nil)
  | @lolliL H G D A B C p q ihp ihq => exact nodeAccepted (H := H) (.lolliL G D A B C) _ rfl (.cons ihp (.cons ihq .nil))
  | @withR H G A B p q ihp ihq => exact nodeAccepted (H := H) (.withR G A B) _ rfl (.cons ihp (.cons ihq .nil))
  | @withL1 H G A B C p ihp => exact nodeAccepted (H := H) (.withL1 G A B C) _ rfl (.cons ihp .nil)
  | @withL2 H G A B C p ihp => exact nodeAccepted (H := H) (.withL2 G A B C) _ rfl (.cons ihp .nil)
  | @plusR1 H G A B p ihp => exact nodeAccepted (H := H) (.plusR1 G A B) _ rfl (.cons ihp .nil)
  | @plusR2 H G A B p ihp => exact nodeAccepted (H := H) (.plusR2 G A B) _ rfl (.cons ihp .nil)
  | @plusL H G A B C p q ihp ihq => exact nodeAccepted (H := H) (.plusL G A B C) _ rfl (.cons ihp (.cons ihq .nil))
  | @topR H G => exact nodeAccepted (H := H) (.topR G) _ rfl .nil
  | @zeroL H G C => exact nodeAccepted (H := H) (.zeroL G C) _ rfl .nil
  | @promote H G A h p ihp => exact nodeAccepted (H := H) (.promote G A) _ ((reusableCheck G).mpr h) (.cons ihp .nil)
  | @derelict H G A C p ihp => exact nodeAccepted (H := H) (.derelict G A C) _ rfl (.cons ihp .nil)
  | @weaken H G A C p ihp => exact nodeAccepted (H := H) (.weaken G A C) _ rfl (.cons ihp .nil)
  | @contract H G A C p ihp => exact nodeAccepted (H := H) (.contract G A C) _ rfl (.cons ihp .nil)
  | @allR H G s A p ihp => exact nodeAccepted (H := H) (.allR G s A) _ rfl (.cons ihp .nil)
  | @allL H G s A t C p ihp => exact nodeAccepted (H := H) (.allL G s A t C) _ rfl (.cons ihp .nil)
  | @exR H G s A t p ihp => exact nodeAccepted (H := H) (.exR G s A t) _ rfl (.cons ihp .nil)
  | @exL H G s A C p ihp => exact nodeAccepted (H := H) (.exL G s A C) _ rfl (.cons ihp .nil)
  | @cut H G D A C h p q ihp ihq => exact nodeAccepted (H := H) (.cut G D A C) _ rfl (.cons ihp (.cons ihq .nil))

theorem Proof.toTreeCutFree {H} {G : Context H} {A : Formula H} (p : Free G A) :
    p.toTree.hasCut = false := by
  induction p <;> simp_all [Proof.toTree, Tree.hasCut, Rule.isCut]
  contradiction

end Lucifer.FirstOrder.Certificate.Normalization
