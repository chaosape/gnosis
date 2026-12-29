import Language.ProgramContext

namespace Gnosis.Language.ProgramMachine.Linear

open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic
open ApiCorrespondence


inductive Edit : Context -> Context -> Prop where
  | unchanged : Edit [] []
  | declare (n k v) : Edit [] [slot n k v]
  | leave (n k v) : Edit [slot n k v] []
  | assign (n k old v) : Edit [slot n k old] [slot n k v]

def LocalChange (before after : Data) :=
  exists u v, Edit u v /\ Replace u v (locals before) (locals after)

private theorem unchanged (env : Data) : LocalChange env env :=
  .intro [] (.intro [] (.intro .unchanged (.idle _)))

private theorem push (name v env : Data) : LocalChange env (envBind name v env) :=
  .intro _ (.intro _ (.intro (.declare (locals env).length name v)
    (.intro (locals env) (.intro .rfl .rfl))))

private theorem pop (name v env : Data) : LocalChange (envBind name v env) env :=
  .intro _ (.intro _ (.intro (.leave (locals env).length name v)
    (.intro (locals env) (.intro .rfl .rfl))))

theorem assignment {env i v out : Data}
    (h : Api.Holds ProgramMachine.program envUpdateSlot (pack4Data env i v out)) :
    (locals env).length = (locals out).length /\
    exists n k old, Replace [slot n k old] [slot n k v] (locals env) (locals out) := by
  induction i generalizing env out with
  | leaf =>
    let .intro k (.intro old (.intro tail (.intro _ (.intro pre post)))) :=
      ((update_rule ..).mp h).resolve_right (by
        intro bad
        let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ rest)))) := bad
        cases rest.1)
    subst env out
    exact .intro rfl (.intro (locals tail).length (.intro k (.intro old
      (.intro (locals tail) (.intro .rfl .rfl)))))
  | fork a i _ ih =>
    let .intro j (.intro k (.intro b (.intro tail (.intro ys
      (.intro eq (.intro pre (.intro post sub))))))) :=
      ((update_rule ..).mp h).resolve_left (by
        intro bad
        let .intro _ (.intro _ (.intro _ rest)) := bad
        cases rest.1)
    cases eq
    subst env out
    let .intro len (.intro n (.intro name (.intro old changed))) := ih sub
    simp only [envBind, locals, List.length_cons, len]
    exact .intro trivial (.intro n (.intro name (.intro old
      (changed.left [slot (locals ys).length k b]))))

private theorem write {env i v out : Data}
    (h : Api.Holds ProgramMachine.program envUpdateSlot (pack4Data env i v out)) :
    LocalChange env out := by
  let .intro n (.intro k (.intro old changed)) := (assignment h).2
  exact .intro _ (.intro _ (.intro (.assign n k old v) changed))

private def Changes : Data -> Prop
  | .fork a (.fork _ b) => LocalChange (envPart a) (envPart b)
  | _ => False

private theorem legacy {d : Data} (h : Api.Holds ProgramLogic.program controlSlot d) :
    Changes d := by
  unfold Api.Holds at h
  rw [program_control] at h
  simp only [localNullBody, rngOpenBody, ProgramLogic.exists4, ProgramLogic.exists6,
    Run.existsValue, Run.test, Run.choice, Run.pair, Run.invoke] at h
  rcases h with h | h | h
  all_goals
    repeat (apply Exists.elim h; clear h; intro a h)
    first | (have eq : d = _ := h; rw [eq]; exact push _ _ _)
          | (have eq : d = _ := h.1; rw [eq]; exact push _ _ _)

set_option maxHeartbeats 1600000 in
private theorem edits {d : Data} (h : Api.Holds ProgramMachine.program execSlot d) :
    Changes d := by
  unfold Api.Holds at h
  rw [program_execSlot] at h
  simp only [execBody, bindRequest, effectRequest, exists9, exists10, exists2, exists4,
    exists5, exists6, exists7, exists8, Run.existsValue, Run.test, Run.choice, Run.pair,
    Run.invoke] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  . exact legacy ((initial_iff d).mp h)
  all_goals
    repeat (apply Exists.elim h; clear h; intro a h)
    first | (have eq : d = _ := h; rw [eq])
          | (have eq : d = _ := h.1; rw [eq])
    first | exact unchanged _ | exact push _ _ _ | exact pop _ _ _ | exact write h.2.2

theorem localChange {a label b : Data} (step : Step a label b) :
    LocalChange (envPart a) (envPart b) := edits step

end Gnosis.Language.ProgramMachine.Linear
