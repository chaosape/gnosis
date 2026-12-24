import Lucifer.Nominal.Constraints.Theory
import Lucifer.Nominal.Constraints.Conflict
import Lucifer.Nominal.Scoped.Semantics

namespace Lucifer.Nominal.Constraints.Theory
open FirstOrder
variable {N : List Ty}

def Holds {G} (M : Scoped.Model N) (env : Environment M.base G) : Fact N G -> Prop
  | .equal t u => evaluate t env = evaluate u env
  | .fresh (s := s) allowed n v => Exists fun a =>
      evaluate n env = (M.domains s allowed).atom a /\
        Outside a ((M.domains s allowed).names _ (evaluate v env))

def Satisfies {G} (M : Scoped.Model N) (env : Environment M.base G) (E : List (Fact N G)) : Prop :=
  forall f, List.Mem f E -> Holds M env f

theorem Entails.sound {G} {hist : Scoped.History N G} {E : List (Fact N G)} {f : Fact N G}
    (p : Entails hist E f) (M : Scoped.Model N) (env : Environment M.base G)
    (legal : Scoped.History.Legal M hist env) (hyps : Satisfies M env E) : Holds M env f := by
  induction p with
  | hyp mem => exact hyps _ mem
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | congr f _ ih => exact congrArg (M.base.function f) (funext ih)
  | history p => exact p.sound M env legal
  | freshCongr _ _ _ ih jh kh =>
    let .intro a (.intro same apart) := kh
    refine .intro a (.intro (ih.symm.trans same) ?_)
    rw [<- jh]
    exact apart

theorem holdsSubstitution {G H} (M : Scoped.Model N) (env : Environment M.base H)
    (sigma : Substitution G H) (f : Fact N G) :
    Holds M env (f.substitute sigma) <-> Holds M (substituteEnvironment sigma env) f := by
  cases f <;> simp only [Fact.substitute, Holds, evaluateSubstitution]

theorem inconsistentUnsatisfiable {G} {hist : Scoped.History N G} {E : List (Fact N G)}
    (p : Inconsistent hist E) (M : Scoped.Model N) (env : Environment M.base G)
    (legal : Scoped.History.Legal M hist env) : Not (Satisfies M env E) := by
  intro hyps
  let .intro s (.intro allowed (.intro t proof)) := p
  let .intro a (.intro eq apart) := proof.sound M env legal hyps
  rw [eq, (M.domains s allowed).atomNames] at apart
  exact apart (.head _)

theorem emptyConsistent {G} (hist : Scoped.History N G) : Not (Inconsistent hist []) := by
  intro p
  let .intro env legal := legalEnvironment hist
  exact inconsistentUnsatisfiable p sideModel env legal (fun _ mem => by cases mem)

/-- Every formula template respects equality proved by the reusable theory,
    including under linear, ordinary and generic binders. -/
theorem equalityTransport {G s} {hist : Scoped.History N G} {E : List (Fact N G)} {t u : Term G s}
    (proof : Entails hist E (.equal t u)) (A : Scoped.Formula N (s :: G))
    (M : Scoped.Model N) (env : Environment M.base G) (legal : Scoped.History.Legal M hist env)
    (hyps : Satisfies M env E) :
    Scoped.interp M (Scoped.instantiate s t A) env = Scoped.interp M (Scoped.instantiate s u A) env := by
  rw [Scoped.interpInstantiate, Scoped.interpInstantiate, proof.sound M env legal hyps]

end Lucifer.Nominal.Constraints.Theory
