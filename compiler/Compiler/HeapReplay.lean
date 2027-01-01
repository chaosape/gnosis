import Compiler.HeapMachine

/-! Replay the actual decoded machine, with a unique ABI transcript.
The verifier supplies stream replies. The machine computes the other
replies without consulting either the source program or its log. -/
namespace Gnosis.Compiler.HeapIR
open Machine Gnosis.Language Gnosis.Libraries.Memory

inductive Drives : State -> Trace Word -> List Machine.Event -> List Effects.Event ->
    State -> Word -> Prop where
  | done {s x} : Drives s (.done x) [] [] s x
  | ask {s t sym args k r tape log x} : respond s sym args = some r ->
      Drives r.state (k r.value) tape log t x ->
      Drives s (.ask sym args k) (.mk sym args r.value :: tape) (r.log.toList ++ log) t x

variable {s t u : State} {tr tr' : Trace Word} {tape tape' : List Machine.Event}
    {log log' : List Effects.Event} {x y : Word}

theorem Drives.follows (d : Drives s tr tape log t x) : tr.follow tape = some (.done x) := by
  induction d with
  | done => rfl
  | ask _ _ ih => simp [Trace.follow,ih]

theorem Drives.later (d : Drives s tr tape log t x) (more : IR.Extends tr tr') :
    Drives s tr' tape log t x := by
  induction d generalizing tr' with
  | done => cases more; exact .done
  | ask h _ ih =>
    cases more with
    | ask next => exact .ask h (ih (next _))

theorem Drives.unique (d : Drives s tr tape log t x) (e : Drives s tr tape' log' u y) :
    tape = tape' /\ log = log' /\ t = u /\ x = y := by
  induction d generalizing tape' log' u y with
  | done => cases e; simp
  | ask h _ ih =>
    cases e with
    | ask h' tail =>
      cases Option.some.inj (h.symm.trans h')
      let .intro a (.intro b c) := ih tail
      exact .intro (by rw [a]) (.intro (by rw [b]) c)

structure Replay (s : State) (tr : Trace Word) where
  tape : List Machine.Event
  log : List Effects.Event
  last : State
  result : Word
  run : Drives s tr tape log last result

def play (fuel : Nat) (s : State) (tr : Trace Word) : Except String (Replay s tr) :=
  match tr with
  | .done w => .ok <| .mk [] [] s w .done
  | .timeout => throw "IR execution fuel exhausted"
  | .fault => throw "IR execution fault"
  | .ask sym args k =>
    match fuel with
    | 0 => throw "ABI replay fuel exhausted"
    | n+1 =>
      match step : respond s sym args with
      | none => throw s!"invalid heap operation or unmatched service {sym}"
      | some r => do
        let out <- play n r.state (k r.value)
        return .mk (.mk sym args r.value :: out.tape) (r.log.toList ++ out.log)
          out.last out.result (.ask step out.run)

def start (limit : Nat) (calls : List StreamCall) : State := {limit, pending := calls}

def Runs (m : IR.Module) (limit : Nat) (input : Int64) (calls : List StreamCall)
    (n : Nat) := Drives (start limit calls) (IR.execute m entry [.w64 input.toBitVec] n)

def Executes (m : IR.Module) (limit : Nat) (input : Int64) (calls : List StreamCall)
    (es : List Effects.Event) (heap : Heap) (result : Int64) :=
  exists n tape last, Runs m limit input calls n tape es last (.w64 result.toBitVec) /\
    last.phase = .closed /\ last.pending = [] /\ last.heap = heap /\ last.blobs = #[]

variable {m : IR.Module} {limit i j : Nat} {input result : Int64} {calls : List StreamCall}
    {heap : Heap}

theorem Runs.unique (d : Runs m limit input calls i tape log t x)
    (e : Runs m limit input calls j tape' log' u y) :
    tape = tape' /\ log = log' /\ t = u /\ x = y := by
  cases Nat.le_total i j with
  | inl h => exact (Drives.later d (IR.executeLater _ _ _ h)).unique e
  | inr h => exact Drives.unique d (Drives.later e (IR.executeLater _ _ _ h))

theorem Executes.stable (d : Executes m limit input calls log heap result) :
    exists n tape, forall j, n <= j ->
      (IR.execute m entry [.w64 input.toBitVec] j).follow tape =
        some (.done (.w64 result.toBitVec)) := by
  let .intro n (.intro events (.intro last (.intro ok _))) := d
  exact .intro n (.intro events (fun _ h => (Drives.later ok (IR.executeLater _ _ _ h)).follows))

theorem Executes.all (d : Executes m limit input calls log heap result)
    (e : Runs m limit input calls j tape' log' u y) :
    log' = log /\ y = .w64 result.toBitVec /\ u.phase = .closed /\
    u.pending = [] /\ u.heap = heap /\ u.blobs = #[] := by
  let .intro n (.intro events (.intro last (.intro ok final))) := d
  let .intro _ (.intro logs (.intro same value)) := e.unique ok
  exact .intro logs (.intro value (by rw [same]; exact final))

def validate (m : IR.Module) (fuel limit : Nat) (input : Int64) (calls : List StreamCall)
    (es : List Effects.Event) (heap : Heap) (result : Int64) :
    Except String (PLift (Executes m limit input calls es heap result)) := do
  let out <- play fuel (start limit calls) (IR.execute m entry [.w64 input.toBitVec] fuel)
  if ok : out.log = es /\ out.result = .w64 result.toBitVec /\ out.last.phase = .closed /\
      out.last.pending = [] /\ out.last.heap = heap /\ out.last.blobs = #[] then
    return .up (.intro fuel (.intro out.tape (.intro out.last (.intro
      (by rw [<- ok.1,<- ok.2.1]; exact out.run) ok.2.2))))
  throw "heap IR effects, result or final state disagree with source"

end Gnosis.Compiler.HeapIR
