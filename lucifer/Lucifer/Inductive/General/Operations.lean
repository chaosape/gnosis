import Lucifer.Inductive.General.Interpretation

namespace Lucifer.Inductive.General.Phase

/-- Closure can be eliminated under an arbitrary linear continuation. -/
theorem appendLeft {x z : Pred} (hz : Closed z) {g d}
    (k : forall h, x h -> z (h ++ d)) (hg : close x g) : z (g ++ d) := by
  apply hz
  intro e c test
  rw [List.append_assoc]
  exact hg (d ++ e) c (fun h hh => by
    simpa only [List.append_assoc] using test _ (k h hh))

theorem appendRight {y z : Pred} (hz : Closed z) {g d}
    (k : forall h, y h -> z (g ++ h)) (hd : close y d) : z (g ++ d) :=
  closedPerm hz List.perm_append_comm
    (appendLeft hz (fun h hh => closedPerm hz List.perm_append_comm (k h hh)) hd)

theorem appendBoth {x y z : Pred} (hz : Closed z) {g d}
    (k : forall h e, x h -> y e -> z (h ++ e))
    (hg : close x g) (hd : close y d) : z (g ++ d) :=
  appendLeft hz (fun h hh => appendRight hz (fun e he => k h e hh he) hd) hg

theorem tensorIntro {x y : Pred} {g d} (hg : x g) (hd : y d) : tensor x y (g ++ d) :=
  enter (.intro g (.intro d (.intro rfl (.intro hg hd))))

theorem tensorElim {x y z : Pred} (hz : Closed z)
    (k : forall g d, x g -> y d -> z (g ++ d)) : Below (tensor x y) z :=
  closeLeast hz (fun g h => by
    let .intro d (.intro e (.intro eq (.intro hd he))) := h
    subst g
    exact k d e hd he)

theorem tensorComm (x y : Pred) : tensor x y = tensor y x := by
  apply funext
  intro g
  apply propext
  constructor
  all_goals
    apply tensorElim (closedClose _)
    intro d e hd he
    exact closedPerm (closedClose _) List.perm_append_comm (tensorIntro he hd)

theorem tensorUnit {x : Pred} (hx : Closed x) : tensor unit x = x := by
  apply funext
  intro g
  apply propext
  constructor
  . apply tensorElim hx
    intro d e hd he
    exact appendLeft hx (fun h eq => by subst h; exact he) hd
  . intro h
    exact tensorIntro (x := unit) (g := []) (enter rfl) h

theorem tensorAssoc (x y z : Pred) : tensor (tensor x y) z = tensor x (tensor y z) := by
  apply funext
  intro g
  apply propext
  constructor
  . apply tensorElim (closedClose _)
    intro d e hd he
    apply appendLeft (closedClose _) _ hd
    intro f hf
    let .intro a (.intro b (.intro eq (.intro ha hb))) := hf
    subst f
    rw [List.append_assoc]
    exact tensorIntro ha (tensorIntro hb he)
  . apply tensorElim (closedClose _)
    intro d e hd he
    apply appendRight (closedClose _) _ he
    intro f hf
    let .intro a (.intro b (.intro eq (.intro ha hb))) := hf
    subst f
    rw [<- List.append_assoc]
    exact tensorIntro (tensorIntro hd ha) hb

theorem residual {x y z : Pred} (hz : Closed z) :
    Below (tensor x y) z <-> Below y (hom x z) := by
  constructor
  . exact fun h g hg d hd => h _ (tensorIntro hd hg)
  . exact fun h => tensorElim hz (fun d g hd hg => h g hg d hd)

theorem meetGlb {x y z : Pred} : Below x (meet y z) <-> Below x y /\ Below x z :=
  .intro (fun h => .intro (fun g hg => (h g hg).left) (fun g hg => (h g hg).right))
    (fun h g hg => .intro (h.left g hg) (h.right g hg))

theorem joinLub {x y z : Pred} (hz : Closed z) :
    Below (join x y) z <-> Below x z /\ Below y z :=
  .intro (fun h => .intro (fun g hg => h g (enter (.inl hg)))
    (fun g hg => h g (enter (.inr hg))))
    (fun h => closeLeast hz (fun g hg => hg.elim (h.left g) (h.right g)))

theorem unbox {x : Pred} (hx : Closed x) : Below (box x) x :=
  closeLeast hx (fun _ h => h.right)

theorem boxDrop (x : Pred) : Below (box x) unit :=
  closeLeast (closedClose _) (fun _ h _ _ k => Derives.weakenMany h.left (k [] rfl))

theorem boxCopy (x : Pred) : Below (box x) (tensor (box x) (box x)) := by
  apply closeLeast (closedClose _)
  intro g h
  exact closedRule (closedClose _) (fun _ _ k => Derives.contractMany h.left k)
    (tensorIntro (enter h) (enter h))

theorem boxDig (x : Pred) : Below (box x) (box (box x)) :=
  closeMono (fun _ h => .intro h.left (enter h))

theorem boxUnit : Below unit (box unit) :=
  closeMono (fun g hg => by subst g; exact .intro Reusable.nil (enter rfl))

theorem boxMul (x y : Pred) : Below (tensor (box x) (box y)) (box (tensor x y)) := by
  apply tensorElim (closedClose _)
  intro g d hg hd
  exact appendBoth (closedClose _) (fun _ _ h k =>
    enter (.intro (h.left.append k.left) (tensorIntro h.right k.right))) hg hd

end Lucifer.Inductive.General.Phase
