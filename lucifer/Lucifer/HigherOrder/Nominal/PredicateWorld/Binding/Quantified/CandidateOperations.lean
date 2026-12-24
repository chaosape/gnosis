import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateConnectives

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

def tensor (x y : Predicate h) : Predicate h := close (product x y)
def bang (x : Predicate h) : Predicate h := close (reusable x)
def lolli (x y : Predicate h) : Predicate h := close (arrow x y)

theorem closedPerm {x : Predicate h} (closed : Closed x) (natural : Natural x)
    {Q H} {k : History S N Q H} {m : Action h k} {g d}
    (perm : g.Perm d) (member : x k m g) : x k m d := by
  apply closed
  intro R J l n e c test
  exact .exchange ((perm.map _).append_right e) (test.here (natural m n g member))

theorem appendLeft {x z : Predicate h} (closed : Closed z) {Q H} {k : History S N Q H} {m : Action h k} {g d}
    (continuation : forall {R J} (l : History S N R J) (n : Action k l) e,
      x l (m.compose n) e -> z l (m.compose n) (e ++ n.context d))
    (member : close x k m g) : z k m (g ++ d) := by
  apply closed
  intro R J l n e c test
  rw [Action.contextAppend, List.append_assoc]
  apply member l n (n.context d ++ e) c
  intro T L v u f hf
  have result := test v u _ (by
    rw [Action.associative] at hf |-
    exact continuation v (n.compose u) f hf)
  simpa only [Action.contextAppend, Action.contextComposition, List.append_assoc] using result

theorem appendRight {y z : Predicate h} (closed : Closed z) (natural : Natural z)
    {Q H} {k : History S N Q H} {m : Action h k} {g d}
    (continuation : forall {R J} (l : History S N R J) (n : Action k l) e,
      y l (m.compose n) e -> z l (m.compose n) (n.context g ++ e))
    (member : close y k m d) : z k m (g ++ d) := by
  apply closedPerm closed natural List.perm_append_comm
  apply appendLeft closed _ member
  intro R J l n e he
  exact closedPerm closed natural List.perm_append_comm (continuation l n e he)

theorem appendBoth {x y z : Predicate h} (closed : Closed z) (natural : Natural z)
    {Q H} {k : History S N Q H} {m : Action h k} {g d}
    (continuation : forall {R J} (l : History S N R J) (n : Action k l) e f,
      x l (m.compose n) e -> y l (m.compose n) f -> z l (m.compose n) (e ++ f))
    (nx : Natural x) (left : close x k m g) (right : close y k m d) : z k m (g ++ d) := by
  apply appendLeft closed _ left
  intro R J l n e he
  apply appendRight closed natural _ (closeNatural y m n d right)
  intro T L v u f hf
  rw [Action.associative] at hf |-
  apply continuation v (n.compose u)
  . have result := nx _ u e he
    rwa [Action.associative] at result
  . exact hf

theorem tensorIntro {x y : Predicate h} (nx : Natural x) (ny : Natural y)
    {Q H} {k : History S N Q H} {m : Action h k} {g d} (left : x k m g) (right : y k m d) :
    tensor x y k m (g ++ d) := enter (productNatural nx ny) k m _ (.intro g (.intro d (.intro rfl (.intro left right))))

theorem tensorElim {x y z : Predicate h} (closed : Closed z)
    (continuation : forall {Q H} (k : History S N Q H) m g d, x k m g -> y k m d -> z k m (g ++ d)) :
    Included (tensor x y) z := closeLeast closed (by
  intro Q H k m g member
  let .intro d (.intro e (.intro eq (.intro hd he))) := member
  subst g
  exact continuation k m d e hd he)

theorem tensorComm {x y : Predicate h} (nx : Natural x) (ny : Natural y) : @Eq (Predicate h) (tensor x y) (tensor y x) := by
  funext Q H k m g
  apply propext
  constructor
  all_goals
    apply tensorElim (closeClosed _)
    intro R J l n d e hd he
    exact closedPerm (closeClosed _) (closeNatural _) List.perm_append_comm
      (tensorIntro (by assumption) (by assumption) he hd)

theorem tensorUnit {x : Predicate h} (closed : Closed x) (natural : Natural x) : @Eq (Predicate h) (tensor unit.predicate x) x := by
  funext Q H k m g
  apply propext
  constructor
  . apply tensorElim closed
    intro R J l n d e hd he
    apply appendLeft closed _ hd
    intro T L v u f eq
    subst f
    exact natural n u e he
  . intro member
    exact tensorIntro (closeNatural _) natural (g := []) (@enter S N P G h empty emptyNatural Q H k m [] rfl) member

theorem tensorAssoc {x y z : Predicate h} (nx : Natural x) (ny : Natural y) (nz : Natural z) :
    @Eq (Predicate h) (tensor (tensor x y) z) (tensor x (tensor y z)) := by
  funext Q H k m g
  apply propext
  constructor
  . apply tensorElim (closeClosed _)
    intro R J l n d e hd he
    refine @appendLeft S N P G h (product x y) (tensor x (tensor y z)) (closeClosed _) R J l n d e ?_ hd
    intro T L v u f hf
    let .intro a (.intro b (.intro eq (.intro ha hb))) := hf
    subst f
    rw [List.append_assoc]
    exact @tensorIntro S N P G h x (tensor y z) nx (closeNatural _) T L v _ a _ ha
      (tensorIntro ny nz hb (nz n u e he))
  . apply tensorElim (closeClosed _)
    intro R J l n d e hd he
    refine @appendRight S N P G h (product y z) (tensor (tensor x y) z) (closeClosed _) (closeNatural _) R J l n d e ?_ he
    intro T L v u f hf
    let .intro a (.intro b (.intro eq (.intro ha hb))) := hf
    subst f
    rw [<- List.append_assoc]
    exact @tensorIntro S N P G h (tensor x y) z (closeNatural _) nz T L v _ _ b
      (tensorIntro nx ny (nx n u d hd) ha) hb

theorem arrowClosed {x y : Predicate h} (nx : Natural x) (ny : Natural y) (cy : Closed y) : Closed (arrow x y) := by
  intro Q H k m g member R J l n d hd
  apply appendRight cy ny _ (closeNatural _ m n g member)
  intro T L v u e he
  exact arrowHere he (nx _ u d hd)

theorem unbox {x : Predicate h} (closed : Closed x) : Included (bang x) x :=
  closeLeast closed (fun _ _ _ member => member.2)

theorem tensorMono {x y u v : Predicate h} (left : Included x u) (right : Included y v) :
    Included (tensor x y) (tensor u v) := closeMono (by
  intro Q H k m g member
  let .intro d (.intro e (.intro eq (.intro hd he))) := member
  exact .intro d (.intro e (.intro eq (.intro (left k m d hd) (right k m e he)))))

theorem bangDrop (x : Predicate h) : Included (bang x) unit.predicate := by
  apply closeLeast (closeClosed _)
  intro Q H k m g member R J l n d c test
  have result := test.here (show empty l (m.compose n) [] from rfl)
  exact Derives.weakenMany (n.reusable member.1) result

theorem bangCopy {x : Predicate h} (natural : Natural x) : Included (bang x) (tensor (bang x) (bang x)) := by
  apply closeLeast (closeClosed _)
  intro Q H k m g member R J l n d c test
  have copy : bang x l (m.compose n) (n.context g) :=
    enter (reusableNatural natural) l _ _ (reusableNatural natural m n g member)
  have both : tensor (bang x) (bang x) l (m.compose n) (n.context g ++ n.context g) :=
    tensorIntro (closeNatural _) (closeNatural _) @copy @copy
  have result := both l (Action.identity l) d c
  simp only [Action.rightIdentity, Action.contextIdentity] at result
  exact Derives.contractMany (n.reusable member.1) (result test)

theorem bangDig {x : Predicate h} (natural : Natural x) : Included (bang x) (bang (bang x)) :=
  closeMono (fun k m g member => .intro member.1 (enter (reusableNatural natural) k m g member))

theorem bangUnit : Included (h := h) unit.predicate (bang unit.predicate) :=
  closeMono (by intro Q H k m g eq; subst g; exact .intro Reusable.nil (enter emptyNatural k m [] rfl))

theorem bangMul {x y : Predicate h} (nx : Natural x) (ny : Natural y) :
    Included (tensor (bang x) (bang y)) (bang (tensor x y)) := by
  apply tensorElim (closeClosed _)
  intro Q H k m g d hg hd
  refine @appendBoth S N P G h (reusable x) (reusable y) (bang (tensor x y)) (closeClosed _) (closeNatural _) Q H k m g d ?_ (reusableNatural nx) hg hd
  intro R J l n e f he hf
  exact enter (reusableNatural (closeNatural _)) l _ _
    (.intro (he.1.append hf.1) (tensorIntro nx ny he.2 hf.2))

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
