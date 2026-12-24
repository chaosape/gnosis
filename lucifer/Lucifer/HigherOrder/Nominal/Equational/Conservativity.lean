import Lucifer.HigherOrder.Nominal.Equational.Metatheory
import Lucifer.Metatheory.Distribution
import Lucifer.Metatheory.Exactness

namespace Lucifer.HigherOrder.Nominal.Equational
open Scoped
variable {S : Signature} {N : List (Ty S.arity)}

/-- Erasure keeps multiplicity and connective structure, but forgets term
    arguments and all term binders. It is used only on test-free proofs. -/
def erase {G} : Scoped.Formula S N G -> Lucifer.Formula
  | .atom p _ => .atom p.name
  | .equal _ _ | .fresh _ _ _ _ => .one
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor A B => .tensor (erase A) (erase B)
  | .lolli A B => .lolli (erase A) (erase B)
  | .conj A B => .conj (erase A) (erase B)
  | .plus A B => .plus (erase A) (erase B)
  | .bang A => .bang (erase A)
  | .all _ A | .ex _ A | .nabla _ _ A => erase A

theorem eraseSubstitution {G H} (sigma : Substitution S G H) (A : Scoped.Formula S N G) :
    erase (Scoped.substituteFormula sigma A) = erase A := by
  induction A generalizing H <;> simp_all only [Scoped.substituteFormula, erase]

theorem eraseWeakenContext {G} (s : Ty S.arity) (Gamma : Scoped.Context S N G) :
    (Scoped.weakenContext s Gamma).map erase = Gamma.map erase := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    change erase (Scoped.weakenFormula s A) :: (Scoped.weakenContext s Gamma).map erase = _
    rw [ih]
    simp only [Scoped.weakenFormula, eraseSubstitution, List.map_cons]

theorem eraseReusable {G} {Gamma : Scoped.Context S N G} (h : Scoped.Reusable Gamma) :
    Lucifer.Reusable (Gamma.map erase) := by
  intro A mem
  let .intro B (.intro hb eq) := List.mem_map.mp mem
  subst A
  let .intro C hc := h B hb
  subst B
  exact .intro (erase C) rfl

/-- Structural absence of equality and freshness tests, including beneath
    quantifiers and exponentials. This is preserved by term substitution. -/
def TestFree {G} : Scoped.Formula S N G -> Prop
  | .equal _ _ | .fresh _ _ _ _ => False
  | .atom _ _ | .one | .top | .zero => True
  | .tensor A B | .lolli A B | .conj A B | .plus A B => TestFree A /\ TestFree B
  | .bang A | .all _ A | .ex _ A | .nabla _ _ A => TestFree A

def TestFreeContext {G} : Scoped.Context S N G -> Prop
  | [] => True
  | A :: Gamma => TestFree A /\ TestFreeContext Gamma

theorem testFreeSubstitution {G H} (sigma : Substitution S G H) (A : Scoped.Formula S N G) :
    TestFree (Scoped.substituteFormula sigma A) <-> TestFree A := by
  induction A generalizing H <;> simp_all only [TestFree, Scoped.substituteFormula]

theorem testFreeContextMap {G H} (f : Scoped.Formula S N G -> Scoped.Formula S N H)
    (preserves : forall A, TestFree (f A) <-> TestFree A) (Gamma : Scoped.Context S N G) :
    TestFreeContext (Gamma.map f) <-> TestFreeContext Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih => simp only [List.map_cons, TestFreeContext, preserves, ih]

theorem testFreeContextWeaken {G} (s : Ty S.arity) (Gamma : Scoped.Context S N G) :
    TestFreeContext (Scoped.weakenContext s Gamma) <-> TestFreeContext Gamma :=
  testFreeContextMap _ (testFreeSubstitution _) _

theorem testFreeContextNabla {G} (s : Ty S.arity) (allowed : List.Mem s N) (Gamma : Scoped.Context S N (s :: G)) :
    TestFreeContext (Gamma.map (Scoped.Formula.nabla s allowed)) <-> TestFreeContext Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih => simp only [List.map_cons, TestFreeContext, TestFree, ih]

theorem testFreeContextAppend {G} (Gamma Delta : Scoped.Context S N G) :
    TestFreeContext (Gamma ++ Delta) <-> TestFreeContext Gamma /\ TestFreeContext Delta := by
  induction Gamma with
  | nil => simp only [List.nil_append, TestFreeContext, true_and]
  | cons A Gamma ih => simp only [List.cons_append, TestFreeContext, ih, and_assoc]

theorem testFreeContextMembers {G} (Gamma : Scoped.Context S N G) :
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

theorem testFreeContextPerm {G} {Gamma Delta : Scoped.Context S N G} (p : Gamma.Perm Delta) :
    TestFreeContext Gamma <-> TestFreeContext Delta := by
  rw [testFreeContextMembers, testFreeContextMembers]
  exact .intro (fun h A mem => h A (p.mem_iff.mpr mem)) (fun h A mem => h A (p.mem_iff.mp mem))

/-- Embed the propositional language by distinct nullary predicates. -/
def embedPropositional {G} : Lucifer.Formula -> Scoped.Formula S N G
  | .atom n => .atom { name := n, arity := 0, domain := Fin.elim0 } (fun i => nomatch i)
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor A B => .tensor (embedPropositional A) (embedPropositional B)
  | .lolli A B => .lolli (embedPropositional A) (embedPropositional B)
  | .conj A B => .conj (embedPropositional A) (embedPropositional B)
  | .plus A B => .plus (embedPropositional A) (embedPropositional B)
  | .bang A => .bang (embedPropositional A)

theorem eraseEmbed {G} (A : Lucifer.Formula) : erase (embedPropositional (S := S) (N := N) (G := G) A) = A := by
  induction A <;> simp_all only [embedPropositional, erase]

theorem testFreeEmbed {G} (A : Lucifer.Formula) : TestFree (embedPropositional (S := S) (N := N) (G := G) A) := by
  induction A <;> simp_all only [embedPropositional, TestFree, and_self]

/-- Cut elimination exposes the absence of test assumptions. Generic blocks
    erase to the same finite resource context, even when the block is empty. -/
theorem projectTestFree {m : Mode} {G} {w : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (proof : CutFree w Gamma C) : w.facts = [] -> TestFreeContext Gamma -> TestFree C ->
    Lucifer.Derives m (Gamma.map erase) (erase C) := by
  induction proof with
  | id => intro empty _ _; exact .id
  | exchange perm _ ih => intro empty h c; exact .exchange (perm.map erase) ((ih empty) ((testFreeContextPerm perm).mpr h) c)
  | oneR => intro empty _ _; exact .oneR
  | oneL _ ih => intro empty h c; exact .oneL ((ih empty) h.2 c)
  | tensorR _ _ ih jh =>
    intro empty h c
    have hs := (testFreeContextAppend _ _).mp h
    simpa only [List.map_append, erase] using Lucifer.Derives.tensorR ((ih empty) hs.1 c.1) ((jh empty) hs.2 c.2)
  | tensorL _ ih => intro empty h c; exact .tensorL ((ih empty) (.intro h.1.1 (.intro h.1.2 h.2)) c)
  | lolliR _ ih => intro empty h c; exact .lolliR ((ih empty) (.intro c.1 h) c.2)
  | lolliL _ _ ih jh =>
    intro empty h c
    have hs := (testFreeContextAppend _ _).mp h.2
    simpa only [List.map_cons, List.map_append, List.cons_append, erase] using
      Lucifer.Derives.lolliL ((ih empty) hs.1 h.1.1) ((jh empty) (.intro h.1.2 hs.2) c)
  | withR _ _ ih jh => intro empty h c; exact .withR ((ih empty) h c.1) ((jh empty) h c.2)
  | withL1 _ ih => intro empty h c; exact .withL1 ((ih empty) (.intro h.1.1 h.2) c)
  | withL2 _ ih => intro empty h c; exact .withL2 ((ih empty) (.intro h.1.2 h.2) c)
  | plusR1 _ ih => intro empty h c; exact .plusR1 ((ih empty) h c.1)
  | plusR2 _ ih => intro empty h c; exact .plusR2 ((ih empty) h c.2)
  | plusL _ _ ih jh => intro empty h c; exact .plusL ((ih empty) (.intro h.1.1 h.2) c) ((jh empty) (.intro h.1.2 h.2) c)
  | topR => intro empty _ _; exact .topR
  | zeroL => intro empty _ _; exact .zeroL
  | promote reusable _ ih => intro empty h c; exact .promote (eraseReusable reusable) ((ih empty) h c)
  | derelict _ ih => intro empty h c; exact .derelict ((ih empty) h c)
  | weaken _ ih => intro empty h c; exact .weaken ((ih empty) h.2 c)
  | contract _ ih => intro empty h c; exact .contract ((ih empty) (.intro h.1 h) c)
  | allR _ ih =>
    intro empty h c
    simpa only [eraseWeakenContext, erase] using
      ih (by simp only [World.ordinary, empty, List.map_nil]) ((testFreeContextWeaken _ _).mpr h) c
  | allL _ ih =>
    intro empty h c
    simpa only [List.map_cons, Scoped.instantiate, eraseSubstitution, erase] using
      ih empty (.intro ((testFreeSubstitution _ _).mpr h.1) h.2) c
  | exR _ ih =>
    intro empty h c
    simpa only [Scoped.instantiate, eraseSubstitution, erase] using ih empty h ((testFreeSubstitution _ _).mpr c)
  | @exL G w Gamma s A C _ ih =>
    intro empty h c
    have hb : TestFree (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A)) := (testFreeSubstitution _ _).mpr ((testFreeSubstitution _ _).mpr h.1)
    simpa only [List.map_cons, Scoped.instantiate, Scoped.weakenFormula, eraseSubstitution, eraseWeakenContext, erase] using
      ih (by simp only [World.ordinary, empty, List.map_nil])
        (.intro hb ((testFreeContextWeaken _ _).mpr h.2)) ((testFreeSubstitution _ _).mpr c)
  | nablaR _ ih =>
    intro empty h c
    simpa only [eraseWeakenContext, erase] using
      ih (by simp only [World.fresh, empty, List.map_nil]) ((testFreeContextWeaken _ _).mpr h) c
  | nablaL _ ih =>
    intro empty h c
    simpa only [List.map_cons, Scoped.weakenFormula, eraseSubstitution, eraseWeakenContext, erase] using
      ih (by simp only [World.fresh, empty, List.map_nil])
        (.intro h.1 ((testFreeContextWeaken _ _).mpr h.2)) ((testFreeSubstitution _ _).mpr c)
  | generic _ ih =>
    intro empty h c
    simpa only [List.map_cons, eraseWeakenContext, erase] using
      ih (by simp only [World.fresh, empty, List.map_nil]) (.intro h.1 ((testFreeContextWeaken _ _).mpr h.2)) c
  | blockR _ ih =>
    intro empty h c
    have hs := (testFreeContextAppend _ _).mp h
    have body := ih (by simp only [World.fresh, empty, List.map_nil]) ((testFreeContextAppend _ _).mpr
      (.intro ((testFreeContextNabla _ _ _).mp hs.1) ((testFreeContextWeaken _ _).mpr hs.2))) c
    simpa only [List.map_append, List.map_map, Function.comp_def, erase, eraseWeakenContext] using body
  | blockL _ ih =>
    intro empty h c
    have hs := (testFreeContextAppend _ _).mp h
    have body := ih (by simp only [World.fresh, empty, List.map_nil]) ((testFreeContextAppend _ _).mpr
      (.intro ((testFreeContextNabla _ _ _).mp hs.1) ((testFreeContextWeaken _ _).mpr hs.2)))
      ((testFreeSubstitution _ _).mpr c)
    simpa only [List.map_append, List.map_map, Function.comp_def, erase, eraseWeakenContext,
      Scoped.weakenFormula, eraseSubstitution] using body
  | freshR => intro _ _ no; exact no.elim
  | equalR => intro _ _ no; exact no.elim
  | freshL => intro _ h _; exact h.1.elim
  | equalL => intro _ h _; exact h.1.elim
  | atomEq => intro _ _ _; exact .id
  | testL f => intro _ h _; cases f <;> exact h.1.elim
  | @absurd G w Gamma C bad =>
    intro empty _ _
    have impossible : (World.base w.history).Inconsistent := by
      simpa only [World.Inconsistent, World.base, empty] using bad
    exact (baseConsistent w.history impossible).elim
  | cut eq => cases eq

theorem embedReusable {G} {Gamma : Lucifer.Context} (h : Lucifer.Reusable Gamma) :
    Scoped.Reusable (Gamma.map (embedPropositional (S := S) (N := N) (G := G))) := by
  intro A mem
  let .intro B (.intro hb eq) := List.mem_map.mp mem
  subst A
  let .intro C hc := h hb
  subst B
  exact .intro (embedPropositional C) rfl

theorem embedDerivation {G m Gamma C} (w : World S N G) (proof : Lucifer.Derives m Gamma C) :
    Derives m w (Gamma.map embedPropositional) (embedPropositional C) := by
  induction proof with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map embedPropositional) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [List.map_append, embedPropositional] using Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh =>
    simpa only [List.map_append, List.map_cons, List.cons_append, embedPropositional] using Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (embedReusable reusable) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | cut eq _ _ ih jh => simpa only [List.map_append] using Derives.cut eq ih jh

theorem propositionalConservative {G} (hist : Scoped.History S N G) (Gamma : Lucifer.Context) (C : Lucifer.Formula) :
    Provable (World.base hist) (Gamma.map embedPropositional) (embedPropositional C) <-> Lucifer.Provable Gamma C := by
  constructor
  . intro proof
    have inputs : TestFreeContext (Gamma.map (embedPropositional (S := S) (N := N) (G := G))) := by
      rw [testFreeContextMembers]
      intro A mem
      let .intro B (.intro _ eq) := List.mem_map.mp mem
      subst A
      exact testFreeEmbed B
    have projected := projectTestFree (m := .full) (cutElimination proof) rfl inputs (testFreeEmbed C)
    have retract : Function.comp (erase (S := S) (N := N) (G := G)) embedPropositional = id := funext eraseEmbed
    rw [List.map_map, retract, List.map_id, eraseEmbed] at projected
    exact projected
  . exact embedDerivation (World.base hist)

/-- Discardability of one branch of additive conjunction cannot promote
    the other branch. This regression survives the nominal extension. -/
theorem noBangFromWith {G} (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [.conj .one token] (.bang token)) := by
  intro proof
  have same : embedPropositional (S := S) (N := N) (G := G) (.atom 0) = token := by
    unfold embedPropositional token
    congr 1
    funext i
    nomatch i
  apply Lucifer.noBangFromWith 0
  apply (propositionalConservative hist [.conj .one (.atom 0)] (.bang (.atom 0))).mp
  change Provable (World.base hist) [.conj .one (embedPropositional (.atom 0))] (.bang (embedPropositional (.atom 0)))
  rw [same]
  exact proof

end Lucifer.HigherOrder.Nominal.Equational
