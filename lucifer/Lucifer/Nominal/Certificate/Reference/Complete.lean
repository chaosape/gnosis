import Lucifer.Nominal.Certificate.Reference.Export
import Lucifer.Nominal.Certificate.Reference.Linearize

namespace Lucifer.Nominal.Prefix.Certificate.Reference
open FirstOrder

/-- Cut-free derivability, independently of certificate data and flags. -/
def Judgment.CutFree : Judgment -> Prop
  | .fo s => FirstOrder.CutFree s.assumptions s.conclusion
  | .fresh g c => c.Provable g
  | .goal g c => Derivation .free g c.1 c.2
  | .use g c => Entails .free g c.1 c.2.1 c.2.2

theorem Judgment.cutElimination {j : Judgment} (h : j.Provable) : j.CutFree := by
  cases j with
  | fo s => exact FirstOrder.cutElimination h
  | fresh g c => exact h
  | goal g c => exact Prefix.cutElimination h
  | use g c => exact Entails.cutElimination h

theorem referencesCutFree {es j} (h : checkReferences es j = true) : j.CutFree :=
  Judgment.cutElimination (referencesSound h)

/-- Every provable judgment has finite reference data, including its full
    scope and history. Existing tree completeness supplies the finite proofs. -/
theorem referencesComplete {j : Judgment} (p : j.Provable) :
    Exists fun es => checkReferences es j = true := by
  cases j with
  | fo s =>
    let .intro t h := FirstOrder.Certificate.complete p
    exact .intro (exportFirstOrder t).entries (linearizeAccepted (firstOrderAccepted h))
  | fresh g c =>
    let .intro t h := freshComplete p
    exact .intro (exportFresh t).entries (linearizeAccepted (freshAccepted h))
  | goal g c =>
    let .intro t h := Certificate.complete p
    exact .intro (exportGoal t).entries (linearizeAccepted (goalAccepted h))
  | use g c =>
    let .intro t h := useComplete p
    exact .intro (exportUse t).entries (linearizeAccepted (useAccepted h))

theorem existsReferences_iff {j : Judgment} :
    (Exists fun es => checkReferences es j = true) <-> j.Provable :=
  .intro (fun h => h.elim (fun _ yes => referencesSound yes)) referencesComplete

/-- This proves existence of finite data with no cut or application entries.
    It does not implement normalization of an arbitrary accepted certificate. -/
theorem existsCutFreeReferences {j : Judgment} (p : j.Provable) :
    Exists fun es => checkReferences es j = true /\ es.any (fun e => e.rule.isCut) = false := by
  cases j with
  | fo s =>
    let .intro t h := FirstOrder.Certificate.existsCutFreeCertificate p
    exact .intro (exportFirstOrder t).entries (.intro (linearizeAccepted (firstOrderAccepted h.1))
      ((exportFirstOrder t).entriesHasCut.trans ((firstOrderHasCut t).trans h.2)))
  | fresh g c =>
    let .intro t h := freshComplete p
    exact .intro (exportFresh t).entries (.intro (linearizeAccepted (freshAccepted h))
      ((exportFresh t).entriesHasCut.trans (freshHasCut t)))
  | goal g c =>
    let .intro t h := existsCutFreeCertificate p
    exact .intro (exportGoal t).entries (.intro (linearizeAccepted (goalAccepted h.1))
      ((exportGoal t).entriesHasCut.trans ((goalHasCut t).trans h.2)))
  | use g c =>
    let .intro t h := existsCutFreeUseCertificate p
    exact .intro (exportUse t).entries (.intro (linearizeAccepted (useAccepted h.1))
      ((exportUse t).entriesHasCut.trans ((useHasCut t).trans h.2)))

theorem planReferences {k G} {g : History k G} {p : Plan g} {c}
    (h : p.accepts c = true) : checkReferences (exportPlan p).entries (.goal g c) = true :=
  linearizeAccepted (planAccepted h)

theorem goalReferences {k G} {g : History k G} {p : Certificate.Tree g} {c}
    (h : Certificate.accepts p c = true) : checkReferences (exportGoal p).entries (.goal g c) = true :=
  linearizeAccepted (goalAccepted h)

theorem useReferences {k G} {g : History k G} {p : UseTree g} {c}
    (h : p.accepts c = true) : checkReferences (exportUse p).entries (.use g c) = true :=
  linearizeAccepted (useAccepted h)

end Lucifer.Nominal.Prefix.Certificate.Reference
