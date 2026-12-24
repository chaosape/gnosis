import Lucifer.HigherOrder.Nominal.Equational.Cut
import Lucifer.HigherOrder.Nominal.Equational.LinearSoundness
import Lucifer.HigherOrder.Nominal.Equational.Congruence
import Lucifer.HigherOrder.Nominal.Scoped.NameModel

namespace Lucifer.HigherOrder.Nominal.Equational
open Scoped
variable {S : Signature} {N : List (Ty S.arity)}

def token {G} : Scoped.Formula S N G :=
  .atom { name := 0, arity := 0, domain := Fin.elim0 } (fun i => nomatch i)

theorem consistency {G} (hist : Scoped.History S N G) : Not (Provable (World.base hist) [] .zero) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  exact soundness proof (tokenModel S N) env (.intro legal (fun _ mem => nomatch mem)) (0 : Nat) rfl

theorem noSelfFresh {G s} (hist : Scoped.History S N G) (allowed : List.Mem s N) (t : Term S G s) :
    Not (Provable (World.base hist) [] (.fresh s allowed t t)) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  let .intro _ (.intro a (.intro equal fresh)) := soundness proof (tokenModel S N) env
    (.intro legal (fun _ mem => nomatch mem)) (0 : Nat) rfl
  rw [equal] at fresh
  exact ((tokenModel S N).domain s allowed).atomFresh a a |>.mp fresh rfl

theorem noDiscard {G} (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [token] .one) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (tokenModel S N) env (.intro legal (fun _ mem => nomatch mem)) (1 : Nat)
  rw [Scoped.interpContextSingleton] at valid
  exact Nat.one_ne_zero (valid rfl)

theorem noDuplication {G} (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [token] (.tensor token token)) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (tokenModel S N) env (.intro legal (fun _ mem => nomatch mem)) (1 : Nat)
  rw [Scoped.interpContextSingleton] at valid
  let .intro x (.intro y (.intro join (.intro hx hy))) := valid rfl
  change x = (1 : Nat) at hx
  change y = (1 : Nat) at hy
  change (1 : Nat) = Nat.add x y at join
  rw [hx, hy] at join
  contradiction

theorem noDiscardAtEquality {G s} (hist : Scoped.History S N G) (t : Term S G s) :
    Not (Provable (World.base hist) [token] (.equal t t)) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (tokenModel S N) env (.intro legal (fun _ mem => nomatch mem)) (1 : Nat)
  rw [Scoped.interpContextSingleton] at valid
  exact Nat.one_ne_zero (valid rfl).1

theorem equalityReflexive {G s} (w : World S N G) (t : Term S G s) :
    CutFree w [] (.equal t t) := .equalR (.refl t) .oneR

theorem equalitySymmetric {G s} (w : World S N G) (t u : Term S G s) :
    CutFree w [.equal t u] (.equal u t) :=
  .testL (.equal t u) (.equalR (.symm (.hyp (.head _))) .oneR)

theorem equalityTransitive {G s} (w : World S N G) (t u v : Term S G s) :
    CutFree w [.equal t u, .equal u v] (.equal t v) :=
  .testL (.equal t u) (.testL (.equal u v)
    (.equalR (.trans (.hyp (.tail _ (.head _))) (.hyp (.head _))) .oneR))

theorem selfFreshElimination {G s} (w : World S N G) (allowed : List.Mem s N)
    (t : Term S G s) (Gamma : Scoped.Context S N G) (C : Scoped.Formula S N G) :
    CutFree w (.fresh s allowed t t :: Gamma) C :=
  .testL (.fresh allowed t t) (.absurd (.intro s (.intro allowed (.intro t (.hyp (.head _))))))

theorem equalityFreshnessElimination {G s} (w : World S N G) (allowed : List.Mem s N)
    (n v : Term S G s) (Gamma : Scoped.Context S N G) (C : Scoped.Formula S N G) :
    CutFree w (.equal n v :: .fresh s allowed n v :: Gamma) C :=
  .testL (.equal n v) (.testL (.fresh allowed n v)
    (.absurd (equalityFreshnessConflict (.hyp (.tail _ (.head _))) (.hyp (.head _)))))

theorem freshNamesDistinct {G s} (w : World S N G) (allowed : List.Mem s N) (t : Term S G s) :
    CutFree w [] (.nabla s allowed (.lolli (.equal (freshTerm s) (weaken s t)) .zero)) :=
  .nablaR (.lolliR (.testL (.equal (freshTerm s) (weaken s t))
    (.absurd (equalityFreshnessConflict (.hyp (.head _)) (.history (.newest allowed w.history t))))))

/-- A later ordinary variable can denote an earlier generic name. -/
theorem noFreshForLater (s : Ty S.arity) (allowed : List.Mem s N) :
    Not (Provable (World.base .empty) [] (.nabla s allowed (.all s
      (.fresh s allowed (weaken s (freshTerm s)) (freshTerm s))))) := by
  intro proof
  let .intro E he := soundness proof (tokenModel S N) PUnit.unit
    (.intro True.intro (fun _ mem => nomatch mem)) (0 : Nat) rfl
  let .intro a ha := Lucifer.Nominal.existsFresh E
  let .intro _ (.intro b (.intro same fresh)) := he a ha (nameValue a s)
  have equal : a = b := nameValueInjective s a b same
  subst b
  exact ((nameDomainAt S s).atomFresh a a).mp fresh rfl

theorem noPromotion {G} (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [token] (.bang token)) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have output := soundness proof (tokenModel S N) env
    (.intro legal (fun _ mem => nomatch mem)) (1 : Nat)
  rw [Scoped.interpContextSingleton] at output
  exact Nat.one_ne_zero ((tokenModel S N).resources.bangPersistent _ |>.drop (output rfl))

theorem baseConsistent {G} (hist : Scoped.History S N G) :
    Not (World.base hist).Inconsistent := by
  intro bad
  let .intro env legal := tokenHistoryInhabited hist
  exact bad.refutes (tokenModel S N).toScopedModel env legal (fun _ mem => nomatch mem)

theorem noDuplicationWithEquality {G s} (hist : Scoped.History S N G) (t : Term S G s) :
    Not (Provable (World.base hist) [.equal t t, token] (.tensor token token)) := by
  intro proof
  exact noDuplication hist ((cutAdmissible (equalityReflexive (World.base hist) t)
    (cutElimination proof)).ofCutFree .full)

theorem applyTheorem {G} {w : World S N G} {V D : Scoped.Context S N G} {A B : Scoped.Formula S N G}
    (lemma : Provable w V (.lolli A B)) (argument : Provable w D A) : CutFree w (V ++ D) B := by
  apply cutElimination
  apply Derives.cut rfl lemma
  simpa only [List.append_nil] using Derives.lolliL (Delta := []) argument (.id (A := B))

theorem applyTheoremAt {G H} {g : World S N G} {h : World S N H} {V : Scoped.Context S N G}
    {D : Scoped.Context S N H} {A B : Scoped.Formula S N G} (lemma : Provable g V (.lolli A B))
    (map : World.Map g h) (argument : Provable h D (Scoped.substituteFormula map.terms A)) :
    CutFree h (substituteContext map.terms V ++ D) (Scoped.substituteFormula map.terms B) :=
  applyTheorem (substituteDerivation lemma map) argument

end Lucifer.HigherOrder.Nominal.Equational
