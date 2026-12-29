import Language.ProgramProjection
import Language.ApiResources

namespace Gnosis.Language.ProgramMachine

open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic

open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1 v2 v3 v4 v5 v6)

/-- The step count includes silent control steps. The trace holds only
external events. This count is independent of the interpreter depth bound. -/
def runSlots := ProgramMachine.relations ++ [[U]]

def runSlot : Slot runSlots [U] := Slots.right ProgramMachine.relations .here
def oneSlot : Slot runSlots [U] := Slots.left [[U]] execSlot

def runBody : Body runSlots [U] :=
  let silent : Body runSlots [U,U,U,U,U,U] := Body.both
    (.equal v5 (Services.pack4 (Services.some v4) v3 v2 v1))
    (.both (.call oneSlot (Services.pack3 v3 Services.leaf v0))
      (.call runSlot (Services.pack4 v4 v0 v2 v1)))
  let emit : Body runSlots [U,U,U,U,U,U,U] := Body.both
    (.equal v6 (Services.pack4 (Services.some v5) v4 (Services.cons v3 v2) v1))
    (.both (.call oneSlot (Services.pack3 v4 v3 v0))
      (.call runSlot (Services.pack4 v5 v0 v2 v1)))
  .either (.someValue (.equal v1 (Services.pack4 Services.leaf v0 Services.leaf v0)))
    (.either (.someValue (.someValue (.someValue (.someValue (.someValue silent))))) (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue emit)))))))

private def runEquation : {G : Scope} -> Slot [[U]] G -> Body runSlots G
  | _, .here => runBody
  | _, .there i => nomatch i

def runs : Api.Program runSlots where
  body := Slots.join
    (fun i => (ProgramMachine.program.body i).map (Slots.left [[U]])) runEquation

theorem preservesMachine :
    Preserves ProgramMachine.program runs (Slots.left [[U]]) := by
  intro G i
  exact Slots.joinLeft (X := Body runSlots)
    (fun j => (ProgramMachine.program.body j).map (Slots.left [[U]])) runEquation i

theorem one_iff (d : Data) :
    Api.Holds runs oneSlot d <-> Api.Holds ProgramMachine.program execSlot d := by
  rw [<- Api.adequate, <- Api.adequate]
  exact Api.transport preservesMachine execSlot d

private theorem runEquation_eq : runs.body runSlot = runBody :=
  Slots.joinRight (X := Body runSlots)
    (fun j => (ProgramMachine.program.body j).map (Slots.left [[U]])) runEquation .here

def Step (a label b : Data) :=
  Api.Holds ProgramMachine.program execSlot (transitionCode a label b)

def RawRun (n a es b : Data) :=
  Api.Holds runs runSlot (pack4Data n a es b)

theorem run_unfold (n a es b : Data) : RawRun n a es b <->
    (n = .leaf /\ es = .leaf /\ b = a) \/
    (exists k mid, n = .fork .leaf k /\ Step a noEvent mid /\ RawRun k mid es b) \/
    (exists k e tail mid, n = .fork .leaf k /\ es = .fork e tail /\
      Step a e mid /\ RawRun k mid tail b) := by
  unfold RawRun
  conv => lhs; unfold Api.Holds
  rw [runEquation_eq]
  simp [runBody, Run.choice, Run.existsValue, Run.test,
    Run.invoke, Run.pair, Api.Expr.get, Services.pack3, Services.pack4, Services.pair,
    Services.fork, Services.leaf, Services.some, Services.cons, v0, v1, v2, v3, v4, v5, v6,
    Api.single, Api.bind, pack4Data, one_iff, Step, transitionCode, noEvent, and_assoc]

inductive Execution : Nat -> Data -> List Event -> Data -> Prop where
  | stop (a) : Execution 0 a [] a
  | silent {n a mid es b} (step : Step a noEvent mid) (rest : Execution n mid es b) :
      Execution (n + 1) a es b
  | emit {n a e mid es b} (step : Step a (eventCode e) mid) (rest : Execution n mid es b) :
      Execution (n + 1) a (e :: es) b

def RunQuery (n : Nat) (a : Data) (es : List Event) (b : Data) :=
  Api.Provable runs runSlot (pack4Data (natCode n) a (ApiCode.list eventCode es) b)

theorem run_iff (n : Nat) (a : Data) (es : List Event) (b : Data) :
    RunQuery n a es b <-> Execution n a es b := by
  unfold RunQuery
  rw [Api.adequate]
  change RawRun _ _ _ _ <-> _
  induction n generalizing a es with
  | zero =>
    rw [run_unfold]
    cases es <;> simp [natCode, ApiCode.list]
    . exact Iff.intro (fun h => by subst b; exact .stop _) (fun h => by cases h; rfl)
    . intro h; cases h
  | succ n ih =>
    rw [run_unfold]
    cases es with
    | nil =>
      simp [natCode, ApiCode.list]
      constructor
      . intro h
        let .intro mid (.intro first tail) := h
        exact .silent first ((ih mid []).mp tail)
      . intro h
        cases h with
        | silent step rest => exact .intro _ (.intro step ((ih _ []).mpr rest))
    | cons e es =>
      simp [natCode, ApiCode.list, and_assoc]
      constructor
      . intro h
        cases h with
        | inl quiet =>
          let .intro mid (.intro first tail) := quiet
          exact .silent first ((ih mid (e :: es)).mp tail)
        | inr loud =>
          let .intro mid (.intro first tail) := loud
          exact .emit first ((ih mid es).mp tail)
      . intro h
        cases h with
        | silent step rest => exact .inl (.intro _ (.intro step ((ih _ (e :: es)).mpr rest)))
        | emit step rest => exact .inr (.intro _ (.intro step ((ih _ es).mpr rest)))

theorem Execution.append {n m a mid b es fs}
    (first : Execution n a es mid) (tail : Execution m mid fs b) :
    Execution (n + m) a (es ++ fs) b := by
  induction first with
  | stop => simpa using tail
  | silent step _ ih => rw [Nat.succ_add]; exact .silent step (ih tail)
  | emit step _ ih => rw [Nat.succ_add]; exact .emit step (ih tail)

theorem Step.silent {a b} (h : Step a noEvent b) : apiPart b = apiPart a := by
  have k := projects h
  change (noEvent = noEvent /\ apiPart b = apiPart a) \/
    (Not (noEvent = noEvent) /\ _) at k
  exact (k.resolve_right (fun bad => bad.1 rfl)).2

open ApiCorrespondence

theorem Execution.apiTrace {n a es b s} (execution : Execution n a es b)
    (good : Good s) (start : apiPart a = ApiCode.state s) :
    exists t, apiPart b = ApiCode.state t /\ Good t /\ ApiTrace s es t := by
  induction execution generalizing s with
  | stop => exact .intro s (.intro start (.intro good (.nil _)))
  | silent h _ ih => exact ih good (h.silent.trans start)
  | @emit n a e mid es b h _ ih =>
    have k := projects h
    change (eventCode e = noEvent /\ _) \/
      Not (eventCode e = noEvent) /\ Api.Holds Services.program Services.stepSlot
        (Services.triple (apiPart a) (ApiCode.event e) (apiPart mid)) at k
    have ext := (k.resolve_left (fun h => eventCode_ne_noEvent e h.1)).2
    rw [start] at ext
    let .intro x (.intro first atMid) := (recoverStep _ _ _ good).mp ext
    let .intro t (.intro final (.intro inv tail)) := ih (preserves first good) atMid
    exact .intro t (.intro final (.intro inv (.cons first tail)))

/-- Extract the complete typed history from a cut-free SL execution.
Only the starting API state is assumed well formed. -/
theorem traceOfRun {n a es b s} (proof : RunQuery n a es b)
    (good : Good s) (start : apiPart a = ApiCode.state s) :
    exists t, apiPart b = ApiCode.state t /\ Good t /\ TraceQuery s es t := by
  let .intro t (.intro eq (.intro inv tr)) :=
    ((run_iff ..).mp proof).apiTrace good start
  exact .intro t (.intro eq (.intro inv ((trace_iff _ _ _ good).mpr tr)))

theorem frameOfRun {n a es b s} (proof : RunQuery n a es b)
    (good : Good s) (start : apiPart a = ApiCode.state s)
    (f : ApiResources.Store) (fits : ApiResources.Fits s f) :
    exists t, apiPart b = ApiCode.state t /\ Good t /\
      Api.Path (ApiResources.Permitted f) s es t := by
  let .intro t (.intro eq (.intro inv tr)) := traceOfRun proof good start
  exact .intro t (.intro eq (.intro inv ((ApiResources.frameTrace _ _ _ _ good fits).mpr tr)))

end Gnosis.Language.ProgramMachine
