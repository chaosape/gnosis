import Lucifer.Nominal.Synchronized.Soundness
import Lucifer.Nominal.Synchronized.Embedding
import Lucifer.Nominal.Linear.Synchronization

namespace Lucifer.Nominal.Synchronized
open FirstOrder
variable {N : List Ty}

/-- Two separately owned generic resources can choose one common name. -/
theorem synchronize {G : List Ty} (s : Ty) (allowed : List.Mem s N)
    (A B : Linear.Formula N (s :: G)) :
    CutFree [.nabla s allowed A, .nabla s allowed B] (.nabla s allowed (.tensor A B)) :=
  .blockR (Gamma := []) (bodies := [A,B]) (.tensorR (Gamma := [A]) (Delta := [B]) .id .id)

def tensorContext {G : List Ty} : Linear.Context N G -> Linear.Formula N G
  | [] => .one
  | A :: Gamma => .tensor A (tensorContext Gamma)

theorem tensorContextDerivation {G : List Ty} (Gamma : Linear.Context N G) :
    CutFree Gamma (tensorContext Gamma) := by
  induction Gamma with
  | nil => exact .oneR
  | cons A Gamma ih => exact .tensorR .id ih

/-- Finite synchronization preserves every occurrence, including repetitions. -/
theorem synchronizeFinite {G : List Ty} (s : Ty) (allowed : List.Mem s N)
    (bodies : Linear.Context N (s :: G)) :
    CutFree (bodies.map (Linear.Formula.nabla s allowed)) (.nabla s allowed (tensorContext bodies)) := by
  have input : CutFree (bodies ++ Linear.weakenContext s ([] : Linear.Context N G)) (tensorContext bodies) := by
    simpa only [Linear.weakenContext, List.map_nil, List.append_nil] using tensorContextDerivation bodies
  simpa only [List.append_nil] using (Derives.blockR (allowed := allowed) input)

/-- The new rule is a strict extension of the checked single-assumption core. -/
theorem synchronizationStrict (s : Ty) (allowed : List.Mem s N) :
    let A : Linear.Formula N [s] := Linear.namedToken s (freshTerm s)
    CutFree [.nabla s allowed A, .nabla s allowed A] (.nabla s allowed (.tensor A A)) /\
      Not (Linear.Provable [.nabla s allowed A, .nabla s allowed A] (.nabla s allowed (.tensor A A))) :=
  .intro (synchronize s allowed _ _) (Linear.noSynchronization s allowed)

theorem applyTheorem {G : List Ty} {V D : Linear.Context N G} {A B : Linear.Formula N G}
    (lemma : Provable V (.lolli A B)) (argument : Provable D A) : CutFree (V ++ D) B := by
  apply cutElimination
  apply Derives.cut rfl lemma
  simpa only [List.append_nil] using Derives.lolliL (Delta := []) argument (.id (A := B))

theorem applyTheoremAt {G H : List Ty} {V : Linear.Context N G} {D : Linear.Context N H}
    {A B : Linear.Formula N G} (lemma : Provable V (.lolli A B)) (sigma : Substitution G H)
    (argument : Provable D (Linear.substituteFormula sigma A)) :
    CutFree (substituteContext sigma V ++ D) (Linear.substituteFormula sigma B) :=
  applyTheorem (substituteDerivation lemma sigma) argument

theorem consistency {G : List Ty} : Not (Provable (N := N) (G := G) [] .zero) := by
  intro proof
  let env : Environment (Linear.bagModel (N := N)).base G := fun _ => (0 : Name)
  exact soundness proof Linear.bagModel env Bag.empty rfl

theorem noDiscard {G : List Ty} : Not (Provable (N := N) [Linear.token (G := G)] .one) := by
  intro proof
  let env : Environment (Linear.bagModel (N := N)).base G := fun _ => (0 : Name)
  have input : Linear.interpContext Linear.bagModel [Linear.token (N := N)] env (Bag.single 0) := by
    rw [Linear.interpContextSingleton]
    rfl
  have output := soundness proof Linear.bagModel env (Bag.single 0) input
  have counts := congrArg (fun r : Bag => r.count 0) output
  simp [Bag.model, Bag.single, Bag.empty] at counts

theorem noDuplication {G : List Ty} :
    Not (Provable (N := N) [Linear.token (G := G)] (.tensor Linear.token Linear.token)) := by
  intro proof
  let env : Environment (Linear.bagModel (N := N)).base G := fun _ => (0 : Name)
  have input : Linear.interpContext Linear.bagModel [Linear.token (N := N)] env (Bag.single 0) := by
    rw [Linear.interpContextSingleton]
    rfl
  have output := soundness proof Linear.bagModel env (Bag.single 0) input
  let .intro x (.intro y (.intro join (.intro hx hy))) := output
  change x = Bag.single 0 at hx
  change y = Bag.single 0 at hy
  subst x
  subst y
  have counts := congrArg (fun r : Bag => r.count 0) join
  simp [Bag.add, Bag.single] at counts

theorem noTensorDistribution (s : Ty) (allowed : List.Mem s N) :
    let A : Linear.Formula N [s] := Linear.namedToken s (freshTerm s)
    Not (Provable [.nabla s allowed (.tensor A A)]
      (.tensor (.nabla s allowed A) (.nabla s allowed A))) := by
  intro A proof
  have witness := Linear.tensorDistributionCountermodel s allowed
  apply witness.2
  apply soundness proof Linear.cancellationModel (fun i => nomatch i) Bag.empty
  rw [Linear.interpContextSingleton]
  exact witness.1

/-- A resource carrying one particular name need not satisfy its generic
    closure. Fresh choices must not be limited to names absent from syntax. -/
theorem noArbitraryGeneralization (s : Ty) (allowed : List.Mem s N) :
    Not (Provable (G := []) [Linear.namedToken (N := N) (G := []) s (Linear.defaultTerm s)]
      (.nabla s allowed (Linear.namedToken s (freshTerm s)))) := by
  intro proof
  have input : Linear.interpContext Linear.bagModel [Linear.namedToken (N := N) (G := []) s (Linear.defaultTerm s)]
      (fun i => nomatch i) (Bag.single 0) := by rw [Linear.interpContextSingleton]; rfl
  let .intro E he := soundness proof Linear.bagModel (fun i => nomatch i) (Bag.single 0) input
  let .intro a ha := existsFresh (0 :: E)
  have ne : Not (a = 0) := by intro same; subst a; exact ha (.head _)
  have eq : Bag.single 0 = Bag.single a := he a (fun mem => ha (.tail _ mem))
  have counts := congrArg (fun r : Bag => r.count a) eq
  simp [Bag.single, ne] at counts

end Lucifer.Nominal.Synchronized
