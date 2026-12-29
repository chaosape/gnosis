import Language.ProgramMachine

namespace Gnosis.Language.ProgramMachine

open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic

/-- Both terminal and running configurations carry the API state at
the same position. The projection proof below requires no hypothesis
about well-formed code or about intermediate configurations. -/
def apiPart : Data -> Data
  | .fork _ (.fork _ (.fork state _)) => state
  | _ => .leaf

def Projects : Data -> Prop
  | .fork before (.fork label after) =>
    (label = noEvent /\ apiPart after = apiPart before) \/
    Not (label = noEvent) /\ Api.Holds Services.program Services.stepSlot
      (Services.triple (apiPart before) label (apiPart after))
  | _ => False

theorem initial_iff (d : Data) :
    Api.Holds ProgramMachine.program baseControlSlot d <->
      Api.Holds ProgramLogic.program controlSlot d := by
  rw [<- Api.adequate, <- Api.adequate]
  exact Api.transport preservesInitial controlSlot d

theorem service_iff (d : Data) :
    Api.Holds ProgramMachine.program baseServiceStepSlot d <->
      Api.Holds Services.program Services.stepSlot d := by
  rw [<- Api.adequate, <- Api.adequate]
  exact (Api.transport preservesInitial serviceStepSlot d).trans
    (Api.transport preservesServices Services.stepSlot d)

private theorem baseProjects {d : Data} (h : Api.Holds ProgramLogic.program controlSlot d) :
    Projects d := by
  unfold Api.Holds at h
  rw [program_control] at h
  simp only [localNullBody, rngOpenBody, ProgramLogic.exists4, ProgramLogic.exists6,
    Run.existsValue, Run.test, Run.choice, Run.pair, Run.invoke] at h
  rcases h with h | h | h
  . let .intro _ (.intro _ (.intro _ (.intro _ eq))) := h
    change d = _ at eq
    rw [eq]
    exact .inl (.intro rfl rfl)
  all_goals
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro eq call))))))
      := h
    change d = _ at eq
    rw [eq]
    exact .inr (.intro (fun eq => nomatch eq) (serviceStep_lower call))

set_option maxHeartbeats 1200000 in
theorem projects {d : Data} (h : Api.Holds ProgramMachine.program execSlot d) :
    Projects d := by
  unfold Api.Holds at h
  rw [program_execSlot] at h
  simp only [execBody, bindRequest, effectRequest, exists9, exists10, exists2, exists4, exists5, exists6, exists7, exists8,
    Run.existsValue, Run.test, Run.choice, Run.pair, Run.invoke] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  . exact baseProjects ((initial_iff d).mp h)
  all_goals
    repeat (apply Exists.elim h; clear h; intro a h)
    first
      | (have eq : d = _ := h; rw [eq]; exact .inl (.intro rfl rfl))
      | (have eq : d = _ := h.1; rw [eq]; exact .inl (.intro rfl rfl))
      | (have eq : d = _ := h.1; rw [eq]
         exact .inr (.intro (fun eq => nomatch eq) ((service_iff _).mp h.2.2)))

end Gnosis.Language.ProgramMachine
