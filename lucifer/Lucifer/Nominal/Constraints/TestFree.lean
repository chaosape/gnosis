import Lucifer.Nominal.Scoped.Embedding

namespace Lucifer.Nominal.Constraints
open FirstOrder
variable {N : List Ty}

/-- Structural absence of equality and freshness tests, including beneath
    quantifiers and exponentials. This is preserved by term substitution. -/
def TestFree {G} : Scoped.Formula N G -> Prop
  | .equal _ _ | .fresh _ _ _ _ => False
  | .atom _ _ | .one | .top | .zero => True
  | .tensor A B | .lolli A B | .conj A B | .plus A B => TestFree A /\ TestFree B
  | .bang A | .all _ A | .ex _ A | .nabla _ _ A => TestFree A

def TestFreeContext {G} : Scoped.Context N G -> Prop
  | [] => True
  | A :: Gamma => TestFree A /\ TestFreeContext Gamma

theorem testFreeSubstitution {G H} (sigma : Substitution G H) (A : Scoped.Formula N G) :
    TestFree (Scoped.substituteFormula sigma A) <-> TestFree A := by
  induction A generalizing H <;> simp_all only [TestFree, Scoped.substituteFormula]

theorem testFreeContextMap {G H} (f : Scoped.Formula N G -> Scoped.Formula N H)
    (preserves : forall A, TestFree (f A) <-> TestFree A) (Gamma : Scoped.Context N G) :
    TestFreeContext (Gamma.map f) <-> TestFreeContext Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih => simp only [List.map_cons, TestFreeContext, preserves, ih]

theorem testFreeContextWeaken {G} (s : Ty) (Gamma : Scoped.Context N G) :
    TestFreeContext (Scoped.weakenContext s Gamma) <-> TestFreeContext Gamma :=
  testFreeContextMap _ (testFreeSubstitution _) _

theorem testFreeContextNabla {G} (s : Ty) (allowed : List.Mem s N) (Gamma : Scoped.Context N (s :: G)) :
    TestFreeContext (Gamma.map (Scoped.Formula.nabla s allowed)) <-> TestFreeContext Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih => simp only [List.map_cons, TestFreeContext, TestFree, ih]

theorem testFreeContextAppend {G} (Gamma Delta : Scoped.Context N G) :
    TestFreeContext (Gamma ++ Delta) <-> TestFreeContext Gamma /\ TestFreeContext Delta := by
  induction Gamma with
  | nil => simp only [List.nil_append, TestFreeContext, true_and]
  | cons A Gamma ih => simp only [List.cons_append, TestFreeContext, ih, and_assoc]

theorem testFreeContextMembers {G} (Gamma : Scoped.Context N G) :
    TestFreeContext Gamma <-> forall A, List.Mem A Gamma -> TestFree A := by
  induction Gamma with
  | nil => exact .intro (fun _ _ no => by cases no) (fun _ => trivial)
  | cons A Gamma ih =>
    constructor
    . intro h B mem
      cases mem with
      | head => exact h.1
      | tail _ mem => exact ih.mp h.2 B mem
    . intro h
      exact .intro (h A (.head _)) (ih.mpr (fun B mem => h B (.tail _ mem)))

theorem testFreeContextPerm {G} {Gamma Delta : Scoped.Context N G} (p : Gamma.Perm Delta) :
    TestFreeContext Gamma <-> TestFreeContext Delta := by
  rw [testFreeContextMembers, testFreeContextMembers]
  exact .intro (fun h A mem => h A (p.mem_iff.mpr mem)) (fun h A mem => h A (p.mem_iff.mp mem))

theorem testFreeEmbed {G} (A : Linear.Formula N G) : TestFree (Scoped.embed A) := by
  induction A <;> simp_all only [Scoped.embed, TestFree, and_self]

theorem testFreeEmbedContext {G} (Gamma : Linear.Context N G) :
    TestFreeContext (Gamma.map Scoped.embed) := by
  rw [testFreeContextMembers]
  intro A mem
  let .intro B (.intro _ eq) := List.mem_map.mp mem
  subst A
  exact testFreeEmbed B

end Lucifer.Nominal.Constraints
