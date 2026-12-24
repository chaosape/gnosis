import Lucifer.HigherOrder.Nominal.Inductive.Positive.Cut

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Lucifer.HigherOrder.Quantified (liftSubstitution weakeningSubstitution instantiateSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Forget inductive calls only for comparison with the earlier core.
    Reflection below requires that the end sequent has no such calls. -/
def erase {G} (a : Formula S N G) : Scoped.Formula S N G :=
  match a with
  | .atom p args => .atom p args
  | .equal t u => .equal t u
  | .fresh s allowed n v => .fresh s allowed n v
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor a b => .tensor (erase a) (erase b)
  | .lolli a b => .lolli (erase a) (erase b)
  | .conj a b => .conj (erase a) (erase b)
  | .plus a b => .plus (erase a) (erase b)
  | .bang a => .bang (erase a)
  | .all s a => .all s (erase a)
  | .ex s a => .ex s (erase a)
  | .nabla s allowed a => .nabla s allowed (erase a)
  | .mu _ _ _ => .zero

def NoMu {G} (a : Formula S N G) : Prop :=
  match a with
  | .mu _ _ _ => False
  | .tensor a b | .lolli a b | .conj a b | .plus a b => NoMu a /\ NoMu b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => NoMu a
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero => True
termination_by structural a

def NoMuContext {G} : Context S N G -> Prop
  | [] => True
  | a :: g => NoMu a /\ NoMuContext g

def eraseContext {G} (g : Context S N G) : Scoped.Context S N G := g.map erase

theorem eraseSubstitution {G H} (a : Formula S N G) (sigma : Substitution S G H) :
    erase (substituteFormula sigma a) = Scoped.substituteFormula sigma (erase a) := by
  match a with
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero | .mu _ _ _ => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substituteFormula, erase, Scoped.substituteFormula, eraseSubstitution a sigma, eraseSubstitution b sigma]
  | .bang a => simp only [substituteFormula, erase, Scoped.substituteFormula, eraseSubstitution a sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substituteFormula, erase, Scoped.substituteFormula, eraseSubstitution a (liftSubstitution s sigma)]
termination_by structural a

theorem noMuSubstitution {G H} (a : Formula S N G) (sigma : Substitution S G H) :
    NoMu (substituteFormula sigma a) <-> NoMu a := by
  match a with
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero | .mu _ _ _ => exact Iff.rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substituteFormula, NoMu, noMuSubstitution a sigma, noMuSubstitution b sigma]
  | .bang a => exact noMuSubstitution a sigma
  | .all s a | .ex s a | .nabla s allowed a => exact noMuSubstitution a (liftSubstitution s sigma)
termination_by structural a

theorem eraseContextSubstitution {G H} (g : Context S N G) (sigma : Substitution S G H) :
    eraseContext (substituteContext sigma g) = Equational.substituteContext sigma (eraseContext g) := by
  simp only [eraseContext, substituteContext, Equational.substituteContext, List.map_map, Function.comp_def, eraseSubstitution]

theorem noMuContextSubstitution {G H} (g : Context S N G) (sigma : Substitution S G H) :
    NoMuContext (substituteContext sigma g) <-> NoMuContext g := by
  induction g with
  | nil => exact Iff.rfl
  | cons a g ih => simp only [substituteContext, List.map_cons, NoMuContext, noMuSubstitution] at ih |-; exact and_congr Iff.rfl ih

theorem noMuAppend {G} (g d : Context S N G) : NoMuContext (g ++ d) <-> NoMuContext g /\ NoMuContext d := by
  induction g with
  | nil => simp only [List.nil_append, NoMuContext, true_and]
  | cons a g ih => simp only [List.cons_append, NoMuContext, ih, and_assoc]

theorem noMuContextMember {G} {g : Context S N G} (h : NoMuContext g) {a} (mem : List.Mem a g) : NoMu a := by
  induction g with
  | nil => cases mem
  | cons b g ih =>
    cases mem with
    | head => exact h.left
    | tail _ hm => exact ih h.right hm

theorem noMuContextOfMembers {G} {g : Context S N G} (h : forall a, List.Mem a g -> NoMu a) : NoMuContext g := by
  induction g with
  | nil => trivial
  | cons a g ih => exact .intro (h a (.head _)) (ih (fun b hb => h b (.tail _ hb)))

theorem noMuPerm {G} {g d : Context S N G} (p : g.Perm d) (h : NoMuContext d) : NoMuContext g :=
  noMuContextOfMembers (fun _ hm => noMuContextMember h (p.mem_iff.mp hm))

theorem eraseReusable {G} {g : Context S N G} (h : Reusable g) : Scoped.Reusable (eraseContext g) := by
  intro a ha
  let .intro b (.intro hb eq) := List.mem_map.mp ha
  let .intro c hc := h b hb
  subst b
  subst a
  exact .intro (erase c) rfl

theorem eraseWeaken {G} (s : Ty S.arity) (a : Formula S N G) :
    erase (weakenFormula s a) = Scoped.weakenFormula s (erase a) := eraseSubstitution a _

theorem eraseWeakenContext {G} (s : Ty S.arity) (g : Context S N G) :
    eraseContext (weakenContext s g) = Scoped.weakenContext s (eraseContext g) := by
  simp only [eraseContext, weakenContext, Scoped.weakenContext, List.map_map, Function.comp_def, eraseWeaken]

theorem eraseInstantiate {G s} (a : Formula S N (s :: G)) (t : Term S G s) :
    erase (instantiate s t a) = Scoped.instantiate s t (erase a) := eraseSubstitution a _

theorem noMuNablaContext {G s} (allowed : List.Mem s N) (g : Context S N (s :: G)) :
    NoMuContext (g.map (.nabla s allowed)) <-> NoMuContext g := by
  induction g with
  | nil => exact Iff.rfl
  | cons a g ih => simp only [List.map_cons, NoMuContext, NoMu, ih]

theorem eraseNablaContext {G s} (allowed : List.Mem s N) (g : Context S N (s :: G)) :
    eraseContext (g.map (.nabla s allowed)) = (eraseContext g).map (.nabla s allowed) := by
  simp only [eraseContext, List.map_map, Function.comp_def, erase]

theorem eraseTest {G} (f : Fact S N G) : erase (testFormula f) = Equational.testFormula f := by
  cases f <;> rfl

theorem eraseContextCons {G} (a : Formula S N G) (g : Context S N G) :
    eraseContext (a :: g) = erase a :: eraseContext g := rfl

theorem eraseContextAppend {G} (g d : Context S N G) :
    eraseContext (g ++ d) = eraseContext g ++ eraseContext d := List.map_append ..

theorem eraseCutFree {G} {w : World S N G} {g c} (p : CutFree w g c) :
    NoMuContext g -> NoMu c -> Equational.CutFree w (eraseContext g) (erase c) := by
  induction p with
  | id => intros; exact .id
  | exchange perm _ ih => intro hg hc; exact .exchange (perm.map erase) (ih (noMuPerm perm hg) hc)
  | oneR => intros; exact .oneR
  | oneL _ ih => intro hg hc; exact .oneL (ih hg.right hc)
  | tensorR _ _ ih jh =>
    intro hg hc
    have split := (noMuAppend _ _).mp hg
    simpa only [eraseContextAppend, erase] using Equational.Derives.tensorR (ih split.left hc.left) (jh split.right hc.right)
  | tensorL _ ih => intro hg hc; exact .tensorL (ih (.intro hg.left.left (.intro hg.left.right hg.right)) hc)
  | lolliR _ ih => intro hg hc; exact .lolliR (ih (.intro hc.left hg) hc.right)
  | lolliL _ _ ih jh =>
    intro hg hc
    have split := (noMuAppend _ _).mp hg.right
    simpa only [eraseContext, List.map_cons, List.map_append, erase] using
      Equational.Derives.lolliL (ih split.left hg.left.left) (jh (.intro hg.left.right split.right) hc)
  | withR _ _ ih jh => intro hg hc; exact .withR (ih hg hc.left) (jh hg hc.right)
  | withL1 _ ih => intro hg hc; exact .withL1 (ih (.intro hg.left.left hg.right) hc)
  | withL2 _ ih => intro hg hc; exact .withL2 (ih (.intro hg.left.right hg.right) hc)
  | plusR1 _ ih => intro hg hc; exact .plusR1 (ih hg hc.left)
  | plusR2 _ ih => intro hg hc; exact .plusR2 (ih hg hc.right)
  | plusL _ _ ih jh => intro hg hc; exact .plusL (ih (.intro hg.left.left hg.right) hc) (jh (.intro hg.left.right hg.right) hc)
  | topR => intros; exact .topR
  | zeroL => intros; exact .zeroL
  | promote reusable _ ih => intro hg hc; exact .promote (eraseReusable reusable) (ih hg hc)
  | derelict _ ih => intro hg hc; exact .derelict (ih hg hc)
  | weaken _ ih => intro hg hc; exact .weaken (ih hg.right hc)
  | contract _ ih => intro hg hc; exact .contract (ih (.intro hg.left hg) hc)
  | allR _ ih =>
    intro hg hc
    apply Equational.Derives.allR
    rw [<- eraseWeakenContext]
    exact ih ((noMuContextSubstitution _ _).mpr hg) hc
  | allL _ ih =>
    intro hg hc
    apply Equational.Derives.allL
    simpa only [eraseContext, List.map_cons, eraseInstantiate] using
      ih (.intro ((noMuSubstitution _ _).mpr hg.left) hg.right) hc
  | exR _ ih =>
    intro hg hc
    apply Equational.Derives.exR
    simpa only [eraseInstantiate] using ih hg ((noMuSubstitution _ _).mpr hc)
  | exL _ ih =>
    intro hg hc
    apply Equational.Derives.exL
    simpa only [eraseContext, List.map_cons, eraseInstantiate, weakenContext, Scoped.weakenContext, List.map_map, Function.comp_def, eraseWeaken] using
      ih (.intro ((noMuSubstitution _ _).mpr ((noMuSubstitution _ _).mpr hg.left))
        ((noMuContextSubstitution _ _).mpr hg.right)) ((noMuSubstitution _ _).mpr hc)
  | nablaR _ ih =>
    intro hg hc
    apply Equational.Derives.nablaR
    rw [<- eraseWeakenContext]
    exact ih ((noMuContextSubstitution _ _).mpr hg) hc
  | nablaL _ ih =>
    intro hg hc
    apply Equational.Derives.nablaL
    simpa only [eraseContext, List.map_cons, weakenContext, Scoped.weakenContext, List.map_map, Function.comp_def, eraseWeaken] using
      ih (.intro hg.left ((noMuContextSubstitution _ _).mpr hg.right)) ((noMuSubstitution _ _).mpr hc)
  | generic _ ih =>
    intro hg hc
    apply Equational.Derives.generic
    simpa only [eraseContext, List.map_cons, weakenContext, Scoped.weakenContext, List.map_map, Function.comp_def, eraseWeaken] using
      ih (.intro hg.left ((noMuContextSubstitution _ _).mpr hg.right)) hc
  | blockR _ ih =>
    intro hg hc
    have split := (noMuAppend _ _).mp hg
    have old := ih ((noMuAppend _ _).mpr (.intro ((noMuNablaContext _ _).mp split.left)
      ((noMuContextSubstitution _ _).mpr split.right))) hc
    simp only [eraseContextAppend, eraseWeakenContext] at old
    simpa only [eraseContextAppend, eraseNablaContext, erase] using Equational.Derives.blockR old
  | blockL _ ih =>
    intro hg hc
    have split := (noMuAppend _ _).mp hg
    have old := ih ((noMuAppend _ _).mpr (.intro ((noMuNablaContext _ _).mp split.left)
      ((noMuContextSubstitution _ _).mpr split.right))) ((noMuSubstitution _ _).mpr hc)
    simp only [eraseContextAppend, eraseWeakenContext, eraseWeaken] at old
    simpa only [eraseContextAppend, eraseNablaContext] using Equational.Derives.blockL old
  | freshR fact _ ih => intro hg _; exact .freshR fact (ih hg True.intro)
  | equalR fact _ ih => intro hg _; exact .equalR fact (ih hg True.intro)
  | freshL _ ih => intro hg hc; exact .freshL (ih hg.right hc)
  | equalL _ ih => intro hg hc; exact .equalL (ih hg.right hc)
  | atomEq eq => intros; exact .atomEq eq
  | testL f _ ih =>
    intro hg hc
    simpa only [eraseContextCons, eraseTest] using Equational.Derives.testL f (ih hg.right hc)
  | absurd no => intros; exact .absurd no
  | muR => intro _ hc; exact hc.elim
  | muL => intro hg _; exact hg.left.elim
  | cut eq => cases eq

/-- Induction cannot create a new theorem of the previous language. -/
theorem coreReflection {G} {w : World S N G} {g c} (p : Provable w g c)
    (hg : NoMuContext g) (hc : NoMu c) : Equational.CutFree w (eraseContext g) (erase c) :=
  eraseCutFree (cutElimination p) hg hc

end Lucifer.HigherOrder.Nominal.Inductive.Positive
