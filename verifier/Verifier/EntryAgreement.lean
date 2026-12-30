import Verifier.StatementShape
import Verifier.CopyExecution

/-! The converse for the stream entry convention. The lookup and
fragment hypotheses are explicit. No session or copy theorem is required. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

variable {p : Program} {body : Stmt} {count : Nat} {cs : Calls} {code : Int32}

def parametersEnv (params : List (Prod String Ty)) (args : List Value) : EvalEnv :=
  .mk ((params.zip args).map (fun e => (e.1.1, e.2)))

theorem application_iff {params : List (Prod String Ty)} {vs : List Value}
    (entry : lookupFunction p p.entry = some (.mk p.entry params .i32 body))
    (arity : params.length = vs.length) (fuel : Nat) (value : Value) (final : RuntimeState) :
    executeWithFuel p vs {} fuel cs = (.returned value, final) <->
    Primitive.Success (evalStmt {} p .i32 (parametersEnv params vs) fuel body)
      {remainingCalls := cs} (.returned value) final := by
  unfold executeWithFuel Primitive.Success parametersEnv
  simp only [entry, arity, bne_self_eq_false, Bool.false_eq_true, ite_false, runBind]
  generalize (evalStmt {} p .i32 {locals := (params.zip vs).map (fun e => (e.1.1, e.2))} fuel body).run
    {remainingCalls := cs} = res
  cases res with
  | mk a s =>
    cases a with
    | error msg => constructor <;> intro eq <;> cases eq
    | ok r =>
      cases r with
      | continued => constructor <;> intro eq <;> cases eq
      | returned v =>
        simp [runPure]
        constructor
        . intro h; rw [h.1, h.2]
        . intro h; cases h; exact .intro rfl rfl

theorem entrySuccess (entry : lookupFunction p p.entry =
    some (.mk p.entry [("count", .i32)] .i32 body)) (fuel : Nat) (value : Value) (final : RuntimeState) :
    executeWithFuel p [.i32 (Int32.ofNat count)] {} fuel cs = (.returned value, final) <->
    Primitive.Success (evalStmt {} p .i32 (initial count) fuel body)
      {remainingCalls := cs} (.returned value) final :=
  application_iff (vs := [.i32 (Int32.ofNat count)]) entry rfl fuel value final

theorem EntryPath.exact (entry : lookupFunction p p.entry =
    some (.mk p.entry [("count", .i32)] .i32 body)) (scope : Fragment true body) :
    EntryPath p count cs code <-> Executes p count cs code := by
  constructor
  . exact EntryPath.sound
  . intro h
    let .intro n ok := h
    refine .intro body (.intro entry ?_)
    apply (Runs.bounded scope ..).mpr
    exact .intro n ((entrySuccess entry n (.i32 code) {}).mp (ok n (Nat.le_refl _)))

theorem fragmentWith {block : Stmt} (cap : Nat) (h : Fragment false block) :
    Fragment true (mainWith block cap) := by
  simp [mainUsing, filesUsing, handleUsing, mainWith, acquire, finish, failInput, readWith, h,
    fileCond, writeCond, hasPath, loop, Fragment, StreamOnly, StreamArgs]

theorem writeFragment : Fragment false writeBody := by
  simp [writeBody, Fragment, StreamOnly, StreamArgs]

theorem mainFragment (cap : Nat) : Fragment true (mainBody cap) := by
  unfold mainBody
  exact fragmentWith cap writeFragment

def SupportedEntry (p : Program) :=
  exists body, lookupFunction p p.entry =
    some (.mk p.entry [("count", .i32)] .i32 body) /\ Fragment true body

theorem SupportedEntry.ofControl {cap : Nat} (entry : lookupFunction p p.entry =
    some (.mk p.entry [("count", .i32)] .i32 body)) (control : SameControl (mainBody cap) body) :
    SupportedEntry p :=
  .intro body (.intro entry ((mainFragment cap).transport control))

theorem SupportedEntry.exact (supported : SupportedEntry p) (count : Nat) (cs : Calls) (code : Int32) :
    EntryPath p count cs code <-> Executes p count cs code := by
  let .intro b (.intro hit scope) := supported
  exact EntryPath.exact hit scope

/-- Any return, even before the sufficient fuel bound, must match the
proved path. In particular, it consumes the entire supplied schedule
and leaves every other component of the interpreter state unchanged. -/
theorem EntryPath.allReturns (path : EntryPath p count cs code) (supported : SupportedEntry p)
    (fuel : Nat) (v : Value) (t : RuntimeState)
    (run : executeWithFuel p [.i32 (Int32.ofNat count)] {} fuel cs = (.returned v, t)) :
    v = .i32 code /\ t = {} := by
  let .intro b (.intro hit scope) := supported
  let .intro body (.intro entry checked) := path
  rw [hit] at entry
  have same : b = body := (Function.mk.inj (Option.some.inj entry)).2.2.2
  subst body
  have actual := Fragment.complete scope ((entrySuccess hit fuel v t).mp run)
  have eq := actual.1.unique checked
  refine .intro (EvalResult.returned.inj eq.1) ?_
  have frame := actual.2.2.frame
  rw [show t.remainingCalls = [] from eq.2] at frame
  exact frame

theorem program_exact (cap count : Nat) (cs : Calls) (code : Int32) :
    EntryPath (program cap) count cs code <-> Executes (program cap) count cs code :=
  EntryPath.exact rfl (mainFragment cap)

end Gnosis.Verifier.Stream.Copy
