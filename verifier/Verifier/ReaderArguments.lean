import Verifier.ReaderPaths

/-! Argument reads before allocation and probes in the driver use the
same immutable byte view. The decoded program chooses the coordinates.
Every answer is determined by the view, including out-of-range reads. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli.OptionCode.Paths (Valid parameterAt)
open Scan (Spec Input Reads)
open Statement

structure Command where
  view : View
  result : Gnosis.Verifier.Cli.Result
  probes : Calls
  checked : Argv.Checks view probes

def Command.params (a : Command) := parameterAt a.view a.result

def collect (v : View) : Nat -> Trace Word ->
    Except String {cs : Calls // Argv.Checks v cs}
  | 0,_ => .error "argument probe limit exceeded"
  | n+1,.ask sym [.w32 idx,.w64 off] next => do
    if sym != Gnosis.Language.StreamOp.argByte.signature.symbol then
      return .mk [] (fun _ mem => nomatch mem)
    let c := Argv.read v (.ofBitVec idx) (.ofBitVec off)
    let .mk rest ok <- collect v n (next (event c).answer)
    return .mk (c :: rest) (by
      intro e mem
      cases mem with
      | head => exact .intro _ (.intro _ rfl)
      | tail _ h => exact ok _ h)
  | _,_ => .ok (.mk [] (fun _ mem => nomatch mem))

def accurate (a : Command) : Symbolic.Event -> Bool
  | .call .argByte [.param key lo shift, .lit (.i64 k)] (.lit (.i64 b)) =>
    Argv.value a.view (Symbolic.parameter (a.params key) lo - shift) k == b
  | e => noProbes e

theorem accurateCalls {i : Input} {cs : Calls} {xs : List UInt8} {err : Bool}
    (path : Reads i cs xs err) (s : Spec) (a : Command)
    {t : Symbolic.Trace} (ok : t.all (accurate a)) :
    Valid a.view (Symbolic.calls (world s xs cs a.params) t) := by
  induction t with
  | nil => exact fun _ h => nomatch h
  | cons e t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    intro c mem kind
    have first := ok.1
    cases e with
    | part | reuse | suffix => contradiction
    | block =>
      rcases List.mem_append.mp mem with h | later
      . rw [<- (path.preserve []).1] at h
        have isMemory := (List.mem_filter.mp h).2
        simp [Symbolic.Resource.memory,kind] at isMemory
      . exact ih ok.2 _ later kind
    | call op args v =>
      cases mem with
      | tail _ h => exact ih ok.2 _ h kind
      | head =>
        change op = .argByte at kind
        subst op
        unfold accurate at first
        split at first
        . rename_i same
          cases same
          exact Argv.valid.mpr (Eq.symm (beq_iff_eq.mp first))
        . contradiction

/-- All requests preceding a reader block must be independent of the
bytes and counters of that block. -/
def constant : Symbolic.Term -> Bool
  | .lit _ | .param .. => true
  | _ => false

def before : Symbolic.Event -> Bool
  | .call _ ts v => ts.all constant && constant v
  | _ => false

variable {s : Spec} {i : Input} {cs : Calls} {xs : List UInt8} {a : Command}

theorem constantValue (t : Symbolic.Term) (ok : constant t) :
    t.val (world s xs cs a.params) = t.val (world s [] [] a.params) := by
  cases t <;> first | rfl | contradiction

def lead (s : Spec) (a : Command) (t : Symbolic.Trace) :=
  Symbolic.calls (world s [] [] a.params) t

theorem splice {pre : Symbolic.Trace} (ok : pre.all before) (tail : Symbolic.Trace) :
    Symbolic.calls (world s xs cs a.params) (pre ++ .block :: tail) =
      lead s a pre ++ cs ++ Symbolic.calls (world s xs cs a.params) tail := by
  induction pre with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have .intro first more := ok
    cases e with
    | block | part | reuse | suffix => contradiction
    | call op ts v =>
      simp only [before,Bool.and_eq_true] at first
      have .intro args ret := first
      have same : ts.map (Symbolic.Term.val (world s xs cs a.params)) =
          ts.map (Symbolic.Term.val (world s [] [] a.params)) :=
        List.map_congr_left fun t h => constantValue t (List.all_eq_true.mp args t h)
      have step := ih more
      unfold lead at *
      simp only [List.cons_append,Symbolic.calls,step,same,constantValue v ret]

end Gnosis.Verifier.FileProof.Reader
