import Lucifer.Certificate.Normalization.Proof
import Lucifer.Certificate.Complete

namespace Lucifer.Certificate.Normalization

/-- Export retains every explicit inference and context occurrence. -/
def Proof.toTree {m G A} (p : Proof m G A) : Tree :=
  match p with
  | @Proof.id _ A => .node (.identity A) []
  | @Proof.exchange _ G D C _ p => .node (.exchange G D C) [p.toTree]
  | @Proof.oneR _  => .node (.oneR) []
  | @Proof.oneL _ G C p => .node (.oneL G C) [p.toTree]
  | @Proof.tensorR _ G D A B p q => .node (.tensorR G D A B) [p.toTree, q.toTree]
  | @Proof.tensorL _ G A B C p => .node (.tensorL G A B C) [p.toTree]
  | @Proof.lolliR _ G A B p => .node (.lolliR G A B) [p.toTree]
  | @Proof.lolliL _ G D A B C p q => .node (.lolliL G D A B C) [p.toTree, q.toTree]
  | @Proof.withR _ G A B p q => .node (.withR G A B) [p.toTree, q.toTree]
  | @Proof.withL1 _ G A B C p => .node (.withL1 G A B C) [p.toTree]
  | @Proof.withL2 _ G A B C p => .node (.withL2 G A B C) [p.toTree]
  | @Proof.plusR1 _ G A B p => .node (.plusR1 G A B) [p.toTree]
  | @Proof.plusR2 _ G A B p => .node (.plusR2 G A B) [p.toTree]
  | @Proof.plusL _ G A B C p q => .node (.plusL G A B C) [p.toTree, q.toTree]
  | @Proof.topR _ G => .node (.topR G) []
  | @Proof.zeroL _ G C => .node (.zeroL G C) []
  | @Proof.promote _ G A _ p => .node (.promote G A) [p.toTree]
  | @Proof.derelict _ G A C p => .node (.derelict G A C) [p.toTree]
  | @Proof.weaken _ G A C p => .node (.weaken G A C) [p.toTree]
  | @Proof.contract _ G A C p => .node (.contract G A C) [p.toTree]
  | @Proof.cut _ G D A C _ p q => .node (.cut G D A C) [p.toTree, q.toTree]
termination_by structural p

theorem Proof.toTreeAccepted {m G A} (p : Proof m G A) :
    accepts p.toTree (G,A) = true := by
  induction p with
  | @id A => exact nodeAccepted (.identity A) _ rfl .nil
  | @exchange G D C h p ihp => exact nodeAccepted (.exchange G D C) _ (decide_eq_true h) (.cons ihp .nil)
  | @oneR  => exact nodeAccepted (.oneR) _ rfl .nil
  | @oneL G C p ihp => exact nodeAccepted (.oneL G C) _ rfl (.cons ihp .nil)
  | @tensorR G D A B p q ihp ihq => exact nodeAccepted (.tensorR G D A B) _ rfl (.cons ihp (.cons ihq .nil))
  | @tensorL G A B C p ihp => exact nodeAccepted (.tensorL G A B C) _ rfl (.cons ihp .nil)
  | @lolliR G A B p ihp => exact nodeAccepted (.lolliR G A B) _ rfl (.cons ihp .nil)
  | @lolliL G D A B C p q ihp ihq => exact nodeAccepted (.lolliL G D A B C) _ rfl (.cons ihp (.cons ihq .nil))
  | @withR G A B p q ihp ihq => exact nodeAccepted (.withR G A B) _ rfl (.cons ihp (.cons ihq .nil))
  | @withL1 G A B C p ihp => exact nodeAccepted (.withL1 G A B C) _ rfl (.cons ihp .nil)
  | @withL2 G A B C p ihp => exact nodeAccepted (.withL2 G A B C) _ rfl (.cons ihp .nil)
  | @plusR1 G A B p ihp => exact nodeAccepted (.plusR1 G A B) _ rfl (.cons ihp .nil)
  | @plusR2 G A B p ihp => exact nodeAccepted (.plusR2 G A B) _ rfl (.cons ihp .nil)
  | @plusL G A B C p q ihp ihq => exact nodeAccepted (.plusL G A B C) _ rfl (.cons ihp (.cons ihq .nil))
  | @topR G => exact nodeAccepted (.topR G) _ rfl .nil
  | @zeroL G C => exact nodeAccepted (.zeroL G C) _ rfl .nil
  | @promote G A h p ihp => exact nodeAccepted (.promote G A) _ ((reusableCheck G).mpr h) (.cons ihp .nil)
  | @derelict G A C p ihp => exact nodeAccepted (.derelict G A C) _ rfl (.cons ihp .nil)
  | @weaken G A C p ihp => exact nodeAccepted (.weaken G A C) _ rfl (.cons ihp .nil)
  | @contract G A C p ihp => exact nodeAccepted (.contract G A C) _ rfl (.cons ihp .nil)
  | @cut G D A C h p q ihp ihq => exact nodeAccepted (.cut G D A C) _ rfl (.cons ihp (.cons ihq .nil))

/-- In free mode the exported data contain no cut node, including in subtrees. -/
theorem Proof.toTreeCutFree {G A} (p : Free G A) : p.toTree.hasCut = false := by
  induction p <;> simp_all [Proof.toTree, Tree.hasCut, Rule.isCut]
  contradiction

end Lucifer.Certificate.Normalization
