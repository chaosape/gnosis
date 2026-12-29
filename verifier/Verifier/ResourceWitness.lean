import Verifier.PathWitness
import Verifier.StreamMemory
import Verifier.StreamWindow

/-! One R path joins local resource proofs. Each step consumes one
call and advances both the byte heap and the latest-read window.
A final marker requires an exhausted schedule and a released heap. -/
namespace Gnosis.Verifier.Stream.Copy.Resource
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory (Heap)
open Logic.Reasoning.Higher

inductive Cursor where
  | live (w : Window) (cs : Calls) (h : Heap) (received accepted : Data)
  | done (received accepted : Data)

inductive Tick (cap : Nat) (q : Check) : Unit -> Cursor -> Cursor -> Prop where
  | access {op cs h a b t c d w v} :
      Access cap q (op :: cs) h a b cs t c d -> Allowed cap w op v ->
      Tick cap q () (.live w (op :: cs) h a b) (.live v cs t c d)
  | close {w h a b} : (h = [] \/ h = [none]) ->
      Tick cap q () (.live w [] h a b) (.done a b)

def script : Control.Script Unit := .loop (.atom ())

variable {cap : Nat} {q : Check} {cs tail : Calls} {h t : Heap} {a b c d : Data} {w : Window}

abbrev Travel (cap : Nat) (q : Check) := Flow.Run (Tick cap q) script

private theorem append {x y z} (f : Travel cap q x y) (g : Travel cap q y z) :
    Travel cap q x z :=
  Flow.loopInduction (s := .atom ()) (fun i j => Travel cap q j z -> Travel cap q i z)
    (fun _ r => r) (fun _ _ _ first more rest => Flow.more first (more rest)) f g

private theorem cons {x y z} (f : Tick cap q () x y) (g : Travel cap q y z) :
    Travel cap q x z := Flow.more (Flow.atom.mpr f) g

private theorem traverse (p : Path cap q cs h a b tail t c d) (ok : Safe cap w cs) :
    exists v, Safe cap v tail /\ Travel cap q (.live w cs h a b) (.live v tail t c d) := by
  induction p generalizing w with
  | nil => exact .intro w (.intro ok Flow.done)
  | seq _ _ left right =>
    let .intro v (.intro next l) := left ok
    let .intro u (.intro last r) := right next
    exact .intro u (.intro last (append l r))
  | @one cs _ _ _ tail _ _ _ step =>
    have shape : exists op, cs = op :: tail := by cases step <;> exact .intro _ rfl
    let .intro op eq := shape
    subst cs
    let .intro v (.intro move rest) := ok
    exact .intro v (.intro rest (cons (.access step move) Flow.done))

private def Remaining (cap : Nat) (q : Check) (a b : Data) : Cursor -> Prop
  | .done c d => c = a /\ d = b
  | .live w cs h u v => Safe cap w cs /\
      exists t, (t = [] \/ t = [none]) /\ Path cap q cs h u v [] t a b

private theorem prepend {x y} (f : Tick cap q () x y) (rest : Remaining cap q a b y) :
    Remaining cap q a b x := by
  cases f with
  | access step move =>
    let .intro ok (.intro heap (.intro last path)) := rest
    exact .intro (.intro _ (.intro move ok)) (.intro heap (.intro last (.seq (.one step) path)))
  | close last =>
    let .intro eq same := rest
    subst a b
    exact .intro trivial (.intro _ (.intro last .nil))

theorem travel_iff :
    Travel cap q (.live .empty cs [] [] []) (.done a b) <->
      Safe cap .empty cs /\ MemorySteps cap cs a b q := by
  constructor
  . intro run
    refine Flow.loopInduction (s := .atom ())
      (fun x y => y = .done a b -> Remaining cap q a b x) ?_ ?_ run rfl
    . intro x eq; subst x; exact .intro rfl rfl
    . intro x y z first later eq
      exact prepend (Flow.atom.mp first) (later eq)
  . intro h
    let .intro ok (.intro heap (.intro last path)) := h
    let .intro v (.intro _ run) := traverse path ok
    exact append run (cons (.close last) Flow.done)

def windowCode : Window -> Object.Data
  | .empty => .leaf
  | .live n k => .fork (.fork (Object.natCode n) (Object.natCode k)) .leaf
  | .stopped => .fork .leaf .leaf

def bytes := ApiCode.list ApiCode.byte

def point : Cursor -> Object.Data
  | .done a b => .fork .leaf (.fork (bytes a) (bytes b))
  | .live w cs h a b => .fork (.fork (windowCode w) (Embedded.calls cs))
      (.fork (Memory.Allocator.heap h) (.fork (bytes a) (bytes b)))

private theorem windowEq (x y : Window) : windowCode x = windowCode y <-> x = y := by
  cases x <;> cases y <;> simp [windowCode, ProgramMachine.numEq]

private theorem callsEq (x y : Calls) : Embedded.calls x = Embedded.calls y <-> x = y :=
  .intro (ApiCode.list_injective Primitive.call_injective) (congrArg _)

private theorem heapEq (x y : Heap) : Memory.Allocator.heap x = Memory.Allocator.heap y <-> x = y :=
  .intro Memory.Allocator.heap_inj (congrArg _)

private theorem bytesEq (x y : Data) : bytes x = bytes y <-> x = y :=
  .intro (ApiCode.list_injective ApiCode.byte_injective) (congrArg _)

theorem point_injective : _root_.Function.Injective point := by
  intro x y eq
  cases x <;> cases y <;> simp [point, windowEq, callsEq, heapEq, bytesEq] at eq <;> simp [eq]

def label (_ : Unit) : Object.Data := .leaf

private theorem separates : Execution.Separates label script := fun _ _ => rfl

def Local (cap : Nat) (q : Check) (t : Execution.Evidence.Table) :=
  Execution.Evidence.Valid (Tick cap q) label point t

def goal (t : Execution.Evidence.Table) (cs : Calls) (a b : Data) : Formula [] :=
  Flow.PathWitness.goal t (script.code label) (point (.live .empty cs [] [] [])) (point (.done a b))

theorem introduce (safe : Safe cap .empty cs) (mem : MemorySteps cap cs a b q) :
    exists t, Local cap q t /\ Derives .free [] (goal t cs a b) :=
  Flow.PathWitness.ofRun label point (travel_iff.mpr (.intro safe mem))

theorem reflect {t : Execution.Evidence.Table} {M : Model []} {u : World M}
    (valid : Local cap q t) (h : Forces M u Subst.empty (goal t cs a b)) :
    Safe cap .empty cs /\ MemorySteps cap cs a b q :=
  travel_iff.mp (Flow.PathWitness.toRun point_injective separates valid h)

theorem exact :
    (exists t, Local cap q t /\ Derives .free [] (goal t cs a b)) <->
      Safe cap .empty cs /\ MemorySteps cap cs a b q :=
  (Flow.PathWitness.exact (Tick cap q) point_injective separates _ _).trans travel_iff

end Gnosis.Verifier.Stream.Copy.Resource
