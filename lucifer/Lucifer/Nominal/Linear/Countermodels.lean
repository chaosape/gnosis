import Lucifer.Nominal.Linear.Soundness
import Lucifer.Nominal.Linear.Embedding
import Lucifer.Nominal.NameModel
import Lucifer.Nominal.Cancellation

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

/-- One concrete inhabitant for every choice of designated nominal sorts. -/
def bagModel : Model N where
  toFOModel := NameModel.model
  domains := fun s _ => NameModel.domain s

/-- Cancellation is allowed: two identical name resources can compose to the
    unit. Cofinite choice cannot in general be moved across this split. -/
def cancellationModel : Model N where
  resources := Cancellation.model.asResource
  base := NameModel.model.base
  predicate := fun p args r => r = Bag.single (NameModel.first p.arity args)
  predicateStable := by
    intro p args x y r j hx hy
    change x = Cancellation.model.unit at hx
    subst x
    exact ((Cancellation.model.leftId _ _).mp j).trans hy
  domains := fun s _ => NameModel.domain s

def token {G : List Ty} : Formula N G :=
  .atom {arity := 0, domain := Fin.elim0} (fun i => nomatch i)

def namedToken {G : List Ty} (s : Ty) (t : Term G s) : Formula N G :=
  .atom {arity := 1, domain := fun _ => s} (fun _ => t)

theorem consistency {G : List Ty} : Not (Provable (N := N) (G := G) [] .zero) := by
  intro proof
  let env : Environment (bagModel (N := N)).base G := fun _ => (0 : Name)
  exact soundness proof bagModel env Bag.empty rfl

theorem noDiscard {G : List Ty} : Not (Provable (N := N) [token (G := G)] .one) := by
  intro proof
  let env : Environment (bagModel (N := N)).base G := fun _ => (0 : Name)
  have input : interpContext bagModel [token (N := N)] env (Bag.single 0) := by
    rw [interpContextSingleton]
    rfl
  have output := soundness proof bagModel env (Bag.single 0) input
  have counts := congrArg (fun r : Bag => r.count 0) output
  simp [Bag.model, Bag.single, Bag.empty] at counts

theorem noDuplication {G : List Ty} :
    Not (Provable (N := N) [token (G := G)] (.tensor token token)) := by
  intro proof
  let env : Environment (bagModel (N := N)).base G := fun _ => (0 : Name)
  have input : interpContext bagModel [token (N := N)] env (Bag.single 0) := by
    rw [interpContextSingleton]
    rfl
  have output := soundness proof bagModel env (Bag.single 0) input
  let .intro x (.intro y (.intro join (.intro hx hy))) := output
  change x = Bag.single 0 at hx
  change y = Bag.single 0 at hy
  subst x
  subst y
  have counts := congrArg (fun r : Bag => r.count 0) join
  simp [Bag.add, Bag.single] at counts

/-- This is a formula-level countermodel, including arbitrary surrounding
    connectives. Both bound occurrences denote the very same name. -/
theorem tensorDistributionCountermodel (s : Ty) (allowed : List.Mem s N) :
    let A : Formula N [s] := namedToken s (freshTerm s)
    interp cancellationModel (.nabla s allowed (.tensor A A)) (fun i => nomatch i) Bag.empty /\
      Not (interp cancellationModel (.tensor (.nabla s allowed A) (.nabla s allowed A))
        (fun i => nomatch i) Bag.empty) := by
  exact Cancellation.hiddenSplit

theorem noTensorDistribution (s : Ty) (allowed : List.Mem s N) :
    let A : Formula N [s] := namedToken s (freshTerm s)
    Not (Provable [.nabla s allowed (.tensor A A)]
      (.tensor (.nabla s allowed A) (.nabla s allowed A))) := by
  intro A proof
  have witness := tensorDistributionCountermodel s allowed
  apply witness.2
  apply soundness proof cancellationModel (fun i => nomatch i) Bag.empty
  rw [interpContextSingleton]
  exact witness.1

/-- A resource carrying one particular name need not satisfy its generic
    closure. Fresh choices must not be limited to names absent from syntax. -/
theorem noArbitraryGeneralization (s : Ty) (allowed : List.Mem s N) :
    Not (Provable (G := []) [namedToken (N := N) (G := []) s (defaultTerm s)]
      (.nabla s allowed (namedToken s (freshTerm s)))) := by
  intro proof
  have input : interpContext bagModel [namedToken (N := N) (G := []) s (defaultTerm s)]
      (fun i => nomatch i) (Bag.single 0) := by rw [interpContextSingleton]; rfl
  let .intro E he := soundness proof bagModel (fun i => nomatch i) (Bag.single 0) input
  let .intro a ha := existsFresh (0 :: E)
  have ne : Not (a = 0) := by intro same; subst a; exact ha (.head _)
  have eq : Bag.single 0 = Bag.single a := he a (fun mem => ha (.tail _ mem))
  have counts := congrArg (fun r : Bag => r.count a) eq
  simp [Bag.single, ne] at counts

end Lucifer.Nominal.Linear
