import Verifier.InputEffects
import Verifier.StatementCoverage
import Verifier.Scripted
import Verifier.StreamExecution

/-! The selector, the change of argument view and the bound stream
function now run in a single source execution. The ABI supplies the
reply to selectInputs. The selector may consume only its own prefix. -/
namespace Gnosis.Verifier.Cli.Driver
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)

structure Names where
  argc : String
  first : String
  count : String
  status : String
  selectorArg : String
  streamArg : String

def body (d : Names) (entry : String) (selector stream : Stmt) :=
  Stmt.invoke (.mk "gnosis_inputs" d.selectorArg none) (.var d.argc) .unit d.first selector
    (.ite (.unary .i32EqZero (.binary .i32Sub (.var d.first) (.i32Lit (-1))))
      (.return (.i32Lit 0))
      (.bind d.count (.stream .selectInputs [.var d.first])
        (.ite (.unary .i32LtZero (.var d.count)) (.return (.i32Lit 1))
          (.invoke (.mk entry d.streamArg none) (.var d.count) .unit d.status stream
            (.return (.var d.status))))))

def main (p : Program) : Program := {p with entry := "gnosis_main"}
def selector (p : Program) : Program := {p with entry := "gnosis_inputs"}

structure Linked (p : Program) where
  names : Names
  pick : Stmt
  copy : Stmt
  selection : lookupFunction p "gnosis_inputs" =
    some (.mk "gnosis_inputs" [(names.selectorArg,.i32)] .i32 pick)
  stream : lookupFunction p p.entry = some (.mk p.entry [(names.streamArg,.i32)] .i32 copy)
  driver : lookupFunction p "gnosis_main" = some (.mk "gnosis_main" [(names.argc,.i32)] .i32
    (body names p.entry pick copy))

/-- Read local names from the actual AST. Require both resolved callees,
the return branches and the arguments to agree with the checked route. -/
def check (p : Program) : Except String (Linked p) := do
  let bad := "impl: expected gnosis_main to call gnosis_inputs, selectInputs and the bound stream function"
  let some { params := [(a,_)], body := .invoke _ _ _ i _ (.ite _ _ (.bind n _
      (.ite _ _ (.invoke _ _ _ r _ _)))), .. } := lookupFunction p "gnosis_main"
    | throw bad
  let some { params := [(x,_)], body := pick, .. } := lookupFunction p "gnosis_inputs"
    | throw bad
  let some { params := [(y,_)], body := copy, .. } := lookupFunction p p.entry
    | throw bad
  let names : Names := .mk a i n r x y
  if sel : lookupFunction p "gnosis_inputs" = some (.mk "gnosis_inputs" [(x,.i32)] .i32 pick) then
    if core : lookupFunction p p.entry = some (.mk p.entry [(y,.i32)] .i32 copy) then
      if route : lookupFunction p "gnosis_main" = some (.mk "gnosis_main" [(a,.i32)] .i32
          (body names p.entry pick copy)) then
        return .mk names pick copy sel core route
  throw bad

variable {p : Program} {reads cs : Calls} {first count status : Int32}

private theorem unitArg (p : Program) (env : EvalEnv) (cs : Calls) :
    Eventually p .unit env cs .unit cs := by
  refine .intro 1 ?_
  rintro (_|k) h
  . omega
  . rfl

private theorem top (p : Program) (env : EvalEnv) (x : String) (i : Int32) (cs : Calls) :
    Eventually p (.var x) (env.bind x (.i32 i)) cs (.i32 i) cs := by
  refine .intro 1 ?_
  rintro (_|k) h
  . omega
  . simp [evalExpr, EvalEnv.bind, EvalEnv.lookup?, runPure]
    <;> rfl

private theorem help (p : Program) (env : EvalEnv) (x : String) (i : Int32) (cs : Calls) :
    Eventually p (.unary .i32EqZero (.binary .i32Sub (.var x) (.i32Lit (-1))))
      (env.bind x (.i32 i)) cs (.bool (i - (-1) == 0)) cs := by
  refine .intro 3 ?_
  rintro (_|_|_|k) h <;> try omega
  simp [evalExpr, EvalEnv.bind, EvalEnv.lookup?, evalBinary, evalUnary, runPure]
  <;> rfl

private theorem request (p : Program) (env : EvalEnv) (x : String) (i n : Int32) (cs : Calls) :
    Eventually p (.stream .selectInputs [.var x]) (env.bind x (.i32 i))
      (shift i n :: cs) (.i32 n) cs := by
  refine .intro 3 ?_
  rintro (_|_|_|k) h <;> try omega
  simp [evalExpr, evalExprList, EvalEnv.bind, EvalEnv.lookup?]
  exact (Primitive.receive_iff ..).mpr (.intro rfl
    (.intro cs (.intro ((Primitive.take_iff ..).mpr rfl) rfl)))

private theorem failed (p : Program) (env : EvalEnv) (x : String) (n : Int32) (cs : Calls) :
    Eventually p (.unary .i32LtZero (.var x)) (env.bind x (.i32 n))
      cs (.bool (decide (n < 0))) cs := by
  refine .intro 2 ?_
  rintro (_|_|k) h <;> try omega
  simp [evalExpr, EvalEnv.bind, EvalEnv.lookup?, evalUnary, runPure]
  <;> rfl

private theorem unitStatus (p : Program) (env : EvalEnv) (code : Int32) :
    Evaluates p (.return (.i32Lit code)) env [] (.returned (.i32 code)) [] := by
  apply Evaluates.ret
  refine .intro 1 ?_
  rintro (_|k) h
  . omega
  . rfl

private theorem framed {a : Stmt} {env : EvalEnv} {i : Int32}
    (ok : Statement.Supported a)
    (run : Statement.Finishes .i32 a env reads (.returned (.i32 i)) [])
    (p : Program) (tail : Calls) :
    Evaluates p a env (reads ++ tail) (.returned (.i32 i)) tail := by
  let .intro k h := (Statement.eventual ok p).mp run
  refine .intro k ?_
  intro n le
  let .intro used (.intro split replay) :=
    (Scripted.statements p n a env ok).replay (h n le)
  change reads = used ++ [] at split
  rw [List.append_nil] at split
  rw [split]
  exact replay tail

/-- A terminal display does not touch the view. Rejection changes no
state. On success the next call installs exactly the modeled suffix. -/
inductive Continuation (p : Program) (argv : View) (first : Int32) : Calls -> Int32 -> Prop where
  | display (h : first = -1) : Continuation p argv first [] 0
  | reject (h : launch argv first = .exit 1) :
      Continuation p argv first [shift first (-1)] 1
  | start {view count cs status} (h : launch argv first = .start view count)
      (copy : Statement.Returns p [.i32 count] cs (.i32 status) []) :
      Continuation p argv first (shift first count :: cs) status

private theorem noHelp (h : Not (first = -1)) : (first - (-1) == 0) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro eq
  apply h
  calc
    first = first - (-1) + (-1) := (Int32.sub_add_cancel ..).symm
    _ = -1 := by rw [eq]; rfl

theorem Linked.execution (route : Linked p) (covered : Statement.covers p = true)
    {argv : View} (size : fits argv)
    (selected : Statement.Returns (selector p) [.i32 (Int32.ofNat argv.words.length)]
      reads (.i32 first) [])
    (next : Continuation p argv first cs status) :
    Statement.Returns (main p) [.i32 (Int32.ofNat argv.words.length)]
      (reads ++ cs) (.i32 status) [] := by
  let .intro f (.intro hit (.intro _ run)) := selected
  change lookupFunction p "gnosis_inputs" = some f at hit
  rw [route.selection] at hit
  cases hit
  have scope := (Statement.covers_iff p).mp covered
  have pick := scope _ (List.mem_of_find?_eq_some route.selection)
  have driver := scope _ (List.mem_of_find?_eq_some route.driver)
  refine .intro _ (.intro route.driver (.intro rfl ?_))
  apply (Statement.eventual driver p).mpr
  let d := route.names
  let env := EvalEnv.bind (.mk []) d.argc (.i32 (Int32.ofNat argv.words.length))
  change Evaluates p (body d p.entry route.pick route.copy) env (reads ++ cs)
    (.returned (.i32 status)) []
  unfold body
  refine Evaluates.invoke (r := .returned (.i32 status))
    (top p (.mk []) d.argc _ _) (unitArg ..) (framed pick run p cs) ?_
  apply Evaluates.branch (help p env d.first first cs)
  cases next with
  | display h =>
    subst first
    exact unitStatus ..
  | reject h =>
    have skip := noHelp (first := first) (by intro eq; subst first; simp [launch] at h)
    rw [skip]
    exact Evaluates.bind _ (r := .returned (.i32 1)) (request _ _ _ _ (-1) [])
      (Evaluates.branch (failed ..) (unitStatus ..))
  | @start view n calls code h copy =>
    have skip := noHelp (first := first) (by intro eq; subst first; simp [launch] at h)
    have valid : decide (n < 0) = false := by
      let .intro off (.intro _ (.intro _ (.intro _ same))) := (launch_iff size).mp h
      unfold fits at size
      rw [same, decide_eq_false_iff_not, Int32.lt_iff_toInt_lt,
        Int32.toInt_ofNat_of_lt (by omega), show (0 : Int32).toInt = 0 from rfl]
      omega
    let .intro g (.intro found (.intro _ copied)) := copy
    rw [route.stream] at found
    cases found
    have admitted := scope _ (List.mem_of_find?_eq_some route.stream)
    rw [skip]
    refine Evaluates.bind _ (r := .returned (.i32 status)) (request _ _ _ _ n calls) ?_
    apply Evaluates.branch (failed ..)
    rw [valid]
    exact Evaluates.invoke (r := .returned (.i32 status)) (top ..) (unitArg ..)
      ((Statement.eventual admitted p).mp copied) (Evaluates.ret (top ..))

end Gnosis.Verifier.Cli.Driver
