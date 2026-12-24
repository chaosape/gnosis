import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Base
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Structural

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

/-- A linear continuation must work after every legal world extension. -/
theorem appendLeft {x z : Predicate S N K} (hz : Closed z)
    {w : World S N G} {a : Substitution S K G} {g d}
    (k : forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
      forall h, x v (composeSubstitution a sigma) h ->
        z v (composeSubstitution a sigma) (h ++ substituteContext sigma d))
    (hg : close x w a g) : z w a (g ++ d) := by
  apply hz
  intro H v sigma legal e c test
  rw [show substituteContext sigma (g ++ d) = substituteContext sigma g ++ substituteContext sigma d from List.map_append ..,
    List.append_assoc]
  apply hg v sigma legal (substituteContext sigma d ++ e) c
  intro J u tau permitted h hh
  have result := test u tau permitted _ (by
    rw [argsAssociative] at hh |-
    exact k u (composeSubstitution sigma tau) (legal.compose permitted) h hh)
  simpa only [substituteContext, List.map_append, List.map_map, List.append_assoc,
    Function.comp_def, substituteFormulaComposition] using result

theorem appendRight {y z : Predicate S N K} (hz : Closed z) (nz : Natural z)
    {w : World S N G} {a : Substitution S K G} {g d}
    (k : forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
      forall h, y v (composeSubstitution a sigma) h ->
        z v (composeSubstitution a sigma) (substituteContext sigma g ++ h))
    (hd : close y w a d) : z w a (g ++ d) := by
  apply closedPerm hz nz List.perm_append_comm
  apply appendLeft hz _ hd
  intro H v sigma legal h hh
  exact closedPerm hz nz List.perm_append_comm (k v sigma legal h hh)

theorem appendBoth {x y z : Predicate S N K} (hz : Closed z) (nz : Natural z)
    {w : World S N G} {a : Substitution S K G} {g d}
    (k : forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
      forall h e, x v (composeSubstitution a sigma) h -> y v (composeSubstitution a sigma) e ->
        z v (composeSubstitution a sigma) (h ++ e))
    (nx : Natural x) (hg : close x w a g) (hd : close y w a d) : z w a (g ++ d) := by
  apply appendLeft hz _ hg
  intro H v sigma legal h hh
  apply appendRight hz nz _ (closeNatural y a sigma legal d hd)
  intro J u tau permitted e he
  rw [argsAssociative] at he |-
  apply k u (composeSubstitution sigma tau) (legal.compose permitted)
  . have result := nx _ tau permitted h hh
    simpa only [argsAssociative] using result
  . exact he

theorem tensorIntro {x y : Predicate S N K} (nx : Natural x) (ny : Natural y)
    {w : World S N G} {a : Substitution S K G} {g d} (hg : x w a g) (hd : y w a d) :
    tensor x y w a (g ++ d) :=
  enter (productNatural nx ny) w a _ (.intro g (.intro d (.intro rfl (.intro hg hd))))

theorem tensorElim {x y z : Predicate S N K} (hz : Closed z)
    (k : forall {H} (w : World S N H) a g d, x w a g -> y w a d -> z w a (g ++ d)) :
    Included (tensor x y) z :=
  closeLeast hz (fun w a g h => by
    let .intro d (.intro e (.intro eq (.intro hd he))) := h
    subst g
    exact k w a d e hd he)

theorem tensorComm {x y : Predicate S N K} (nx : Natural x) (ny : Natural y) :
    @Eq (Predicate S N K) (tensor x y) (tensor y x) := by
  funext G w a g
  apply propext
  constructor
  all_goals
    apply tensorElim (closeClosed _)
    intro H v args d e hd he
    exact closedPerm (closeClosed _) (closeNatural _) List.perm_append_comm
      (tensorIntro (by assumption) (by assumption) he hd)

theorem tensorUnit {x : Predicate S N K} (hx : Closed x) (nx : Natural x) :
    @Eq (Predicate S N K) (tensor unit x) x := by
  funext G w a g
  apply propext
  constructor
  . apply tensorElim hx
    intro H v args d e hd he
    apply appendLeft hx _ hd
    intro J u sigma legal h eq
    subst h
    exact nx args sigma legal e he
  . intro h
    exact tensorIntro unitCandidate.natural nx (g := []) (enter emptyNatural w a [] rfl) h

theorem tensorAssoc {x y z : Predicate S N K} (nx : Natural x) (ny : Natural y) (nz : Natural z) :
    @Eq (Predicate S N K) (tensor (tensor x y) z) (tensor x (tensor y z)) := by
  funext G w args g
  apply propext
  constructor
  . apply tensorElim (closeClosed _)
    intro H v a d e hd he
    refine appendLeft (z := tensor x (tensor y z)) (closeClosed _) (d := e) ?_ hd
    intro J u sigma legal f hf
    let .intro l (.intro r (.intro eq (.intro hl hr))) := hf
    subst f
    rw [List.append_assoc]
    exact @tensorIntro S N K J x (tensor y z) nx (closeNatural _) u _ l _ hl
      (tensorIntro ny nz hr (nz a sigma legal e he))
  . apply tensorElim (closeClosed _)
    intro H v a d e hd he
    refine appendRight (z := tensor (tensor x y) z) (closeClosed _) (closeNatural _) (g := d) ?_ he
    intro J u sigma legal f hf
    let .intro l (.intro r (.intro eq (.intro hl hr))) := hf
    subst f
    rw [<- List.append_assoc]
    exact @tensorIntro S N K J (tensor x y) z (closeNatural _) nz u _ _ r
      (tensorIntro nx ny (nx a sigma legal d hd) hl) hr

/-- The universal continuation in implication is already closed. -/
theorem arrowClosed {x y : Predicate S N K} (nx : Natural x) (ny : Natural y) (hy : Closed y) :
    Closed (arrow x y) := by
  intro G w a g hg H v sigma legal d hd
  apply appendRight hy ny _ (closeNatural _ a sigma legal g hg)
  intro J u tau permitted e he
  exact arrowHere he (nx _ tau permitted d hd)

theorem lolliElim {x y : Predicate S N K} (nx : Natural x) (ny : Natural y) (hy : Closed y) :
    Included (lolli x y) (arrow x y) := arrowClosed nx ny hy

theorem unbox {x : Predicate S N K} (hx : Closed x) : Included (bang x) x :=
  closeLeast hx (fun _ _ _ h => h.right)

theorem tensorMono {x y u v : Predicate S N K} (h : Included x u) (k : Included y v) :
    Included (tensor x y) (tensor u v) := closeMono (fun w a g hg => by
  let .intro d (.intro e (.intro eq (.intro hd he))) := hg
  exact .intro d (.intro e (.intro eq (.intro (h w a d hd) (k w a e he)))))

theorem bangDrop (x : Predicate S N K) : Included (bang x) unit := by
  apply closeLeast (closeClosed _)
  intro G w a g hg H v sigma legal d c test
  have h := test.here (show empty v (composeSubstitution a sigma) [] from rfl)
  exact Derives.weakenMany (reusableSubstitute sigma hg.left) h

theorem bangCopy {x : Predicate S N K} (nx : Natural x) : Included (bang x) (tensor (bang x) (bang x)) := by
  apply closeLeast (closeClosed _)
  intro G w a g hg H v sigma legal d c test
  have copy : bang x v (composeSubstitution a sigma) (substituteContext sigma g) :=
    enter (reusableNatural nx) v _ _ (reusableNatural nx a sigma legal g hg)
  have both : tensor (bang x) (bang x) v (composeSubstitution a sigma)
      (substituteContext sigma g ++ substituteContext sigma g) := tensorIntro (closeNatural _) (closeNatural _) @copy @copy
  have result := both v (identitySubstitution H) (Admissible.identity v) d c
  simp only [argsIdentity, contextIdentity] at result
  exact Derives.contractMany (reusableSubstitute sigma hg.left) (result test)

theorem bangDig {x : Predicate S N K} (nx : Natural x) : Included (bang x) (bang (bang x)) :=
  closeMono (fun w a g h => .intro h.left (enter (reusableNatural nx) w a g h))

theorem bangUnit : Included (unit : Predicate S N K) (bang unit) :=
  closeMono (fun w a g h => by
    subst g
    exact .intro Reusable.nil (enter emptyNatural w a [] rfl))

theorem bangMul {x y : Predicate S N K} (nx : Natural x) (ny : Natural y) :
    Included (tensor (bang x) (bang y)) (bang (tensor x y)) := by
  apply tensorElim (closeClosed _)
  intro G w a g d hg hd
  refine appendBoth (z := bang (tensor x y)) (closeClosed _) (closeNatural _) ?_
    (reusableNatural nx) hg hd
  intro H v sigma legal h e hh he
  exact @enter S N K (reusable (tensor x y)) (reusableNatural (closeNatural _)) H v _ _
    (.intro (hh.left.append he.left) (tensorIntro nx ny hh.right he.right))

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
