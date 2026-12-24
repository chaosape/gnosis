import Lucifer.Nominal.Scoped.Soundness
import Lucifer.Nominal.Scoped.Embedding
import Lucifer.Nominal.Synchronized.Metatheory

namespace Lucifer.Nominal.Scoped
open FirstOrder
variable {N : List Ty}

def token {G : List Ty} : Formula N G :=
  .atom {arity := 0, domain := Fin.elim0} (fun i => nomatch i)

theorem History.inhabited {G} (hist : History N G) :
    Exists fun env : Environment (Linear.bagModel (N := N)).base G => Legal Linear.bagModel hist env := by
  induction hist with
  | empty => exact .intro (fun i => nomatch i) trivial
  | ordinary s hist ih =>
    let .intro env legal := ih
    exact .intro (extendEnvironment s (0 : Name) env) legal
  | fresh s allowed hist ih =>
    let .intro env legal := ih
    let .intro E he := cofiniteLegal Linear.bagModel allowed legal
    let .intro a ha := existsFresh E
    exact .intro _ (he a ha)

theorem consistency {G} (hist : History N G) : Not (Provable hist [] .zero) := by
  intro proof
  let .intro env legal := hist.inhabited
  exact soundness proof Linear.bagModel env legal Bag.empty rfl

theorem noSelfFresh {G s} (hist : History N G) (allowed : List.Mem s N) (t : Term G s) :
    Not (Provable hist [] (.fresh s allowed t t)) := by
  intro proof
  let .intro env legal := hist.inhabited
  let .intro _ (.intro a (.intro eq apart)) := soundness proof Linear.bagModel env legal Bag.empty rfl
  rw [eq, (Linear.bagModel.domains s allowed).atomNames] at apart
  exact apart (.head _)

theorem noDiscardAtEquality {G s} (hist : History N G) (t : Term G s) :
    Not (Provable hist [token] (.equal t t)) := by
  intro proof
  let .intro env legal := hist.inhabited
  have input : interpContext Linear.bagModel [token (N := N)] env (Bag.single 0) := by
    rw [interpContextSingleton]
    rfl
  have drop := (soundness proof Linear.bagModel env legal (Bag.single 0) input).1
  have counts := congrArg (fun r : Bag => r.count 0) drop
  simp [Bag.model, Bag.single, Bag.empty] at counts

theorem noDuplication {G} (hist : History N G) :
    Not (Provable hist [token] (.tensor token token)) := by
  intro proof
  exact Synchronized.noDuplication (forgetDerivation proof)

theorem noDiscard {G} (hist : History N G) : Not (Provable hist [token] .one) := by
  intro proof
  exact Synchronized.noDiscard (forgetDerivation proof)

/-- Later ordinary values are arbitrary, even when they have the name sort.
    Generic freshness cannot be moved past an ordinary universal binder. -/
theorem noFreshForLater (s : Ty) (allowed : List.Mem s N) :
    Not (Provable .empty [] (.nabla s allowed (.all s
      (.fresh s allowed (weaken s (freshTerm s)) (freshTerm s))))) := by
  intro proof
  let .intro E he := soundness proof Linear.bagModel (fun i => nomatch i) trivial Bag.empty rfl
  let .intro a ha := existsFresh E
  let .intro _ (.intro b (.intro same apart)) := he a ha (a : Name)
  change a = b at same
  subst b
  exact apart (.head _)

/-- This raw type-correct substitution is forbidden by ordered freshness. -/
theorem noEarlierCapture (s : Ty) (allowed : List.Mem s N) :
    Not (Exists fun m : History.Map (.fresh s allowed (.ordinary s (.empty : History N [])))
      (.ordinary s .empty) => m.terms = Nominal.History.assign (freshTerm s) (identitySubstitution [s])) := by
  intro witness
  let .intro m eq := witness
  let env : Environment (Linear.bagModel (N := N)).base [s] :=
    extendEnvironment s (3 : Name) (fun i => nomatch i)
  have legal := History.legalSubstitution Linear.bagModel m env trivial
  rw [eq] at legal
  let .intro _ (.intro a (.intro same (.intro _ apart))) := legal
  change 3 = a at same
  subst a
  exact apart 0 (.head _)

theorem freshForEarlier {G s t} (hist : History N G) (allowed : List.Mem s N) (value : Term G t) :
    CutFree hist [] (.nabla s allowed (.fresh s allowed (freshTerm s) (weaken s value))) :=
  .nablaR (.freshR (.newest allowed hist value) .oneR)

/-- Generic opening uses one identity throughout all predicate occurrences. -/
theorem freshAndReflexive {G s t} (hist : History N G) (allowed : List.Mem s N) (value : Term G t) :
    CutFree hist [] (.nabla s allowed (.tensor (.equal (freshTerm s) (freshTerm s))
      (.fresh s allowed (freshTerm s) (weaken s value)))) :=
  .nablaR (.tensorR (Gamma := []) (Delta := []) (.equalR _ .oneR)
    (.freshR (.newest allowed hist value) .oneR))

theorem synchronize {G s} (hist : History N G) (allowed : List.Mem s N)
    (A B : Formula N (s :: G)) :
    CutFree hist [.nabla s allowed A, .nabla s allowed B] (.nabla s allowed (.tensor A B)) :=
  .blockR (Gamma := []) (bodies := [A,B]) (.tensorR (Gamma := [A]) (Delta := [B]) .id .id)

theorem applyTheorem {G} {hist : History N G} {V D : Context N G} {A B : Formula N G}
    (lemma : Provable hist V (.lolli A B)) (argument : Provable hist D A) : CutFree hist (V ++ D) B := by
  apply cutElimination
  apply Derives.cut rfl lemma
  simpa only [List.append_nil] using Derives.lolliL (Delta := []) argument (.id (A := B))

theorem applyTheoremAt {G H} {g : History N G} {h : History N H} {V : Context N G}
    {D : Context N H} {A B : Formula N G} (lemma : Provable g V (.lolli A B))
    (map : History.Map g h) (argument : Provable h D (substituteFormula map.terms A)) :
    CutFree h (substituteContext map.terms V ++ D) (substituteFormula map.terms B) :=
  applyTheorem (substituteDerivation lemma map) argument

end Lucifer.Nominal.Scoped
