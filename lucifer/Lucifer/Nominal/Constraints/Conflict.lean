import Lucifer.Nominal.Scoped.Syntax
import Lucifer.Nominal.Scoped.Environment
import Lucifer.Nominal.NameModel

namespace Lucifer.Nominal.Constraints
open FirstOrder Scoped
variable {N : List Ty}

/-- A concrete interpretation of the side judgment only. No derivability
    or formula-validity theorem is used to establish its consistency. -/
def sideModel : Linear.Model N where
  toFOModel := NameModel.model
  domains := fun s _ => NameModel.domain s

theorem legalEnvironment {G} (hist : Scoped.History N G) :
    Exists fun env : Environment (sideModel (N := N)).base G => Scoped.History.Legal sideModel hist env := by
  induction hist with
  | empty => exact .intro (fun i => nomatch i) trivial
  | ordinary s hist ih =>
    let .intro env legal := ih
    exact .intro (extendEnvironment s (0 : Name) env) legal
  | fresh s allowed hist ih =>
    let .intro env legal := ih
    let .intro E he := Scoped.History.cofiniteLegal sideModel allowed legal
    let .intro a ha := existsFresh E
    exact .intro _ (he a ha)

theorem apartIrreflexive {G s} {hist : Scoped.History N G} {allowed : List.Mem s N} (t : Term G s) :
    Not (Scoped.Apart hist allowed t t) := by
  intro proof
  let .intro env legal := legalEnvironment hist
  let .intro a (.intro eq apart) := proof.sound sideModel env legal
  rw [eq, (sideModel.domains s allowed).atomNames] at apart
  exact apart (.head _)

/-- Explicit syntactic contradictions. The side condition in equalApart
    comes from the ordered history, not from semantic validity. -/
inductive Conflict {G} (hist : Scoped.History N G) : Scoped.Formula N G -> Prop where
  | selfFresh {s} (allowed : List.Mem s N) (t : Term G s) :
      Conflict hist (.fresh s allowed t t)
  | equalApart {s} {allowed : List.Mem s N} {t u : Term G s} :
      Scoped.Apart hist allowed t u -> Conflict hist (.equal t u)
  | equalApartRev {s} {allowed : List.Mem s N} {t u : Term G s} :
      Scoped.Apart hist allowed t u -> Conflict hist (.equal u t)

theorem Conflict.substitute {G H} {g : Scoped.History N G} {h : Scoped.History N H} {A : Scoped.Formula N G}
    (p : Conflict g A) (map : Scoped.History.Map g h) : Conflict h (Scoped.substituteFormula map.terms A) := by
  cases p with
  | selfFresh allowed t => exact .selfFresh allowed _
  | equalApart p => exact .equalApart (.transport map p)
  | equalApartRev p => exact .equalApartRev (.transport map p)

theorem Conflict.notBang {G} {hist : Scoped.History N G} {A : Scoped.Formula N G}
    (p : Conflict hist A) (B : Scoped.Formula N G) : Not (A = .bang B) := by
  cases p <;> intro eq <;> cases eq

theorem noConflictEqual {G s} {hist : Scoped.History N G} (t : Term G s) :
    Not (Conflict hist (.equal t t)) := by
  intro c
  cases c with
  | equalApart p => exact apartIrreflexive t p
  | equalApartRev p => exact apartIrreflexive t p

theorem noConflictFresh {G s t} {hist : Scoped.History N G} {allowed : List.Mem s N}
    {n : Term G s} {v : Term G t} (p : Scoped.Apart hist allowed n v) :
    Not (Conflict hist (.fresh s allowed n v)) := by
  intro c
  cases c
  exact apartIrreflexive n p

/-- Canonical evidence exposed by right introduction of a test. -/
inductive TestTruth {G} (hist : Scoped.History N G) : Scoped.Formula N G -> Prop where
  | equal {s} (t : Term G s) : TestTruth hist (.equal t t)
  | fresh {s t} {allowed : List.Mem s N} {n : Term G s} {v : Term G t} :
      Scoped.Apart hist allowed n v -> TestTruth hist (.fresh s allowed n v)

theorem Conflict.refutes {G} {hist : Scoped.History N G} {A : Scoped.Formula N G}
    (p : Conflict hist A) : Not (TestTruth hist A) := by
  intro truth
  cases truth with
  | equal t => exact noConflictEqual t p
  | fresh apart => exact noConflictFresh apart p

end Lucifer.Nominal.Constraints
