import Lucifer.Nominal.Equational.Soundness
import Lucifer.Nominal.Equational.Congruence
import Lucifer.Nominal.Equational.Embedding
import Lucifer.Nominal.Scoped.TestBoundary

namespace Lucifer.Nominal.Equational
open FirstOrder Constraints.Theory
variable {N : List Ty}

theorem consistency {G} (hist : Scoped.History N G) : Not (Provable (World.base hist) [] .zero) := by
  intro proof
  let .intro env legal := Constraints.legalEnvironment hist
  exact soundness proof Constraints.sideModel env (.intro legal (fun _ mem => by cases mem)) Bag.empty rfl

theorem noSelfFresh {G s} (hist : Scoped.History N G) (allowed : List.Mem s N) (t : Term G s) :
    Not (Provable (World.base hist) [] (.fresh s allowed t t)) := by
  intro proof
  let .intro env legal := Constraints.legalEnvironment hist
  let .intro _ (.intro a (.intro eq apart)) := soundness proof Constraints.sideModel env
    (.intro legal (fun _ mem => by cases mem)) Bag.empty rfl
  rw [eq, (Constraints.sideModel.domains s allowed).atomNames] at apart
  exact apart (.head _)

theorem noDuplication {G} (hist : Scoped.History N G) :
    Not (Provable (World.base hist) [Scoped.token] (.tensor Scoped.token Scoped.token)) := by
  intro proof
  exact Synchronized.noDuplication ((conservative hist [Linear.token] (.tensor Linear.token Linear.token)).mp proof)

theorem noDiscard {G} (hist : Scoped.History N G) :
    Not (Provable (World.base hist) [Scoped.token] .one) := by
  intro proof
  exact Synchronized.noDiscard ((conservative hist [Linear.token] .one).mp proof)

theorem noDiscardAtEquality {G s} (hist : Scoped.History N G) (t : Term G s) :
    Not (Provable (World.base hist) [Scoped.token] (.equal t t)) := by
  intro proof
  let .intro env legal := Constraints.legalEnvironment hist
  have input : Scoped.interpContext Constraints.sideModel [Scoped.token (N := N)] env (Bag.single 0) := by
    rw [Scoped.interpContextSingleton]
    rfl
  have drop := (soundness proof Constraints.sideModel env
    (.intro legal (fun _ mem => by cases mem)) (Bag.single 0) input).1
  have counts := congrArg (fun r : Bag => r.count 0) drop
  simp [Bag.model, Bag.single, Bag.empty] at counts

theorem equalityReflexive {G s} (w : World N G) (t : Term G s) :
    CutFree w [] (.equal t t) := .equalR (.refl t) .oneR

theorem equalitySymmetric {G s} (w : World N G) (t u : Term G s) :
    CutFree w [.equal t u] (.equal u t) :=
  .testL (.equal t u) (.equalR (.symm (.hyp (.head _))) .oneR)

theorem equalityTransitive {G s} (w : World N G) (t u v : Term G s) :
    CutFree w [.equal t u, .equal u v] (.equal t v) :=
  .testL (.equal t u) (.testL (.equal u v)
    (.equalR (.trans (.hyp (.tail _ (.head _))) (.hyp (.head _))) .oneR))

theorem selfFreshElimination {G s} (w : World N G) (allowed : List.Mem s N)
    (t : Term G s) (Gamma : Scoped.Context N G) (C : Scoped.Formula N G) :
    CutFree w (.fresh s allowed t t :: Gamma) C :=
  .testL (.fresh allowed t t) (.absurd (.intro s (.intro allowed (.intro t (.hyp (.head _))))))

theorem equalityFreshnessElimination {G s} (w : World N G) (allowed : List.Mem s N)
    (n v : Term G s) (Gamma : Scoped.Context N G) (C : Scoped.Formula N G) :
    CutFree w (.equal n v :: .fresh s allowed n v :: Gamma) C :=
  .testL (.equal n v) (.testL (.fresh allowed n v)
    (.absurd (equalityFreshnessConflict (.hyp (.tail _ (.head _))) (.hyp (.head _)))))

theorem freshNamesDistinct {G s} (w : World N G) (allowed : List.Mem s N) (t : Term G s) :
    CutFree w [] (.nabla s allowed (.lolli (.equal (freshTerm s) (weaken s t)) .zero)) :=
  .nablaR (.lolliR (.testL (.equal (freshTerm s) (weaken s t))
    (.absurd (equalityFreshnessConflict (.hyp (.head _)) (.history (.newest allowed w.history t))))))

theorem selfFreshStrict {G s} (hist : Scoped.History N G) (allowed : List.Mem s N) (t : Term G s) :
    CutFree (World.base hist) [.fresh s allowed t t] .zero /\
      Not (Scoped.Provable hist [.fresh s allowed t t] .zero) :=
  .intro (selfFreshElimination _ allowed t [] .zero) (Scoped.noSelfFreshElimination hist allowed t)

theorem equalityStrict (s : Ty) :
    let x : Term [s,s] s := freshTerm s
    let y : Term [s,s] s := weaken s (freshTerm s)
    let hist : Scoped.History N [s,s] := .ordinary s (.ordinary s .empty)
    CutFree (World.base hist) [.equal x y, Scoped.embed (Linear.namedToken s x)]
      (Scoped.embed (Linear.namedToken s y)) /\
    Not (Scoped.Provable hist [.equal x y, Scoped.embed (Linear.namedToken s x)]
      (Scoped.embed (Linear.namedToken s y))) := by
  intro x y hist
  refine .intro ?_ (Scoped.noEqualityTransport s)
  exact .testL (.equal x y) (.atomEq (fun _ => .hyp (.head _)))

theorem noFreshForLater (s : Ty) (allowed : List.Mem s N) :
    Not (Provable (World.base .empty) [] (.nabla s allowed (.all s
      (.fresh s allowed (weaken s (freshTerm s)) (freshTerm s))))) := by
  intro proof
  let .intro E he := soundness proof Constraints.sideModel (fun i => nomatch i)
    (.intro trivial (fun _ mem => by cases mem)) Bag.empty rfl
  let .intro a ha := existsFresh E
  let .intro _ (.intro b (.intro same apart)) := he a ha (a : Name)
  change a = b at same
  subst b
  exact apart (.head _)

theorem noDuplicationWithEquality {G s} (hist : Scoped.History N G) (t : Term G s) :
    Not (Provable (World.base hist) [.equal t t, Scoped.token] (.tensor Scoped.token Scoped.token)) := by
  intro proof
  exact noDuplication hist ((cutAdmissible (equalityReflexive (World.base hist) t)
    (cutElimination proof)).ofCutFree .full)

theorem applyTheorem {G} {w : World N G} {V D : Scoped.Context N G} {A B : Scoped.Formula N G}
    (lemma : Provable w V (.lolli A B)) (argument : Provable w D A) : CutFree w (V ++ D) B := by
  apply cutElimination
  apply Derives.cut rfl lemma
  simpa only [List.append_nil] using Derives.lolliL (Delta := []) argument (.id (A := B))

theorem applyTheoremAt {G H} {g : World N G} {h : World N H} {V : Scoped.Context N G}
    {D : Scoped.Context N H} {A B : Scoped.Formula N G} (lemma : Provable g V (.lolli A B))
    (map : World.Map g h) (argument : Provable h D (Scoped.substituteFormula map.terms A)) :
    CutFree h (substituteContext map.terms V ++ D) (Scoped.substituteFormula map.terms B) :=
  applyTheorem (substituteDerivation lemma map) argument

end Lucifer.Nominal.Equational
