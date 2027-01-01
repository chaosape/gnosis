import Verifier.Selector

/-! A successful leaf invocation beginning with "--" can certify an
entire class of inputs. This requires a checked absence of probes into
the operand suffix. A selector is free to inspect it in general. -/
namespace Gnosis.Verifier.Cli.Selector
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)
open Gnosis.Language.Cli (Command Inputs)

def terminated (xs : View) : View where
  words := [45,45] :: xs.words
  clean := by
    intro w h
    cases h with
    | head =>
      intro bad
      have eq := List.mem_cons.mp bad
      rcases eq with eq | rest
      . contradiction
      . have := List.mem_singleton.mp rest
        contradiction
    | tail _ mem => exact xs.clean w mem

def stop (xs : View) : Result := .mk [] xs.words

theorem afterStop {cmd : Command} (leaf : cmd.children.isEmpty = true)
    (xs : View) (arity : cmd.accepts xs.words.length = true) :
    Invocation cmd (terminated xs).words ([],stop xs) := by
  simp only [Command.accepts, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at arity
  exact .leaf (List.isEmpty_iff.mp leaf) (.load .stop) rfl arity.1 arity.2

theorem stopIndex (xs : View) : firstOperand (terminated xs) (stop xs) = 2 := by
  simp [firstOperand, terminated, stop]

def firstOnly (e : StreamCall) :=
  match position e with
  | some (i,_) => i == 1
  | none => false

variable {inputs : Inputs} {p : Program} {argv : View} {cs : Calls} {x : Int32}

theorem sameReads (before : Statement.Argv.Checks argv cs)
    (head : argv.words.head? = some [45,45])
    (scope : cs.all firstOnly = true) (xs : View) :
    Statement.Argv.Checks (terminated xs) cs := by
  intro e mem
  have ok := List.all_eq_true.mp scope e mem
  let .intro i (.intro k eq) := before _ mem
  subst e
  simp [firstOnly, position, Statement.Argv.read, Statement.Argv.call] at ok
  subst i
  refine .intro 1 (.intro k ?_)
  suffices h : Statement.Argv.value argv 1 k = Statement.Argv.value (terminated xs) 1 k by
    rw [Statement.Argv.read, Statement.Argv.read, h]
  have word : argv.words[0]? = (terminated xs).words[0]? := by
    rw [<- List.head?_eq_getElem?, head]
    rfl
  simp only [Statement.Argv.value, Libraries.Arguments.result, Libraries.Arguments.get,
    show ((1 : Int32).toInt.toNat - 1) = 0 by rfl, word]

theorem SourceRun.changeArguments {other : View} (run : SourceRun p argv cs x)
    (count : other.words.length = argv.words.length) (ok : Statement.Argv.Checks other cs) :
    SourceRun p other cs x := by
  let .intro fn (.intro hit (.intro args (.intro ret (.intro scope path)))) := run.executed
  refine .mk (.intro fn (.intro hit (.intro args (.intro ret (.intro scope ?_)))))
  rw [show arguments other = arguments argv by simp [arguments, count]]
  exact Statement.Argv.exact.mpr (.intro (Statement.Argv.exact.mp path).1
    (.intro cs (.intro (List.append_nil _).symm ok)))

/-- Conditions checked once on the original run. They make no reference
to the bytes in any replacement operand. -/
structure Uniform (e : Evidence inputs p argv) : Prop where
  leaf : e.cmd.children.isEmpty = true
  head : argv.words.head? = some [45,45]
  scope : e.calls.all firstOnly = true
  arity : e.cmd.accepts e.result.operands.length = true
  count : argv.words.length = e.result.operands.length + 1

instance (e : Evidence inputs p argv) : Decidable (Uniform e) :=
  decidable_of_iff (e.cmd.children.isEmpty = true /\ argv.words.head? = some [45,45] /\
      e.calls.all firstOnly = true /\ e.cmd.accepts e.result.operands.length = true /\
      argv.words.length = e.result.operands.length + 1)
    (.intro (fun h => .mk h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      (fun h => .intro h.leaf (.intro h.head (.intro h.scope (.intro h.arity h.count)))))

def replace (e : Evidence inputs p argv) (h : Uniform e) (xs : View)
    (len : xs.words.length = e.result.operands.length) : Evidence inputs p (terminated xs) :=
  let count : (terminated xs).words.length = argv.words.length := by
    rw [h.count, <- len]
    rfl
  let index : firstOperand (terminated xs) (stop xs) = firstOperand argv e.result := by
    simp [firstOperand, h.count, count, stop, len]
  { cmd := e.cmd
    declared := e.declared
    path := []
    result := stop xs
    calls := e.calls
    size := by unfold fits; rw [count]; exact e.size
    policy := afterStop h.leaf xs (by rw [len]; exact h.arity)
    source := by
      rw [index]
      exact e.source.changeArguments count (sameReads e.checked h.head h.scope xs)
    target := by rw [index, count]; exact e.target }

end Gnosis.Verifier.Cli.Selector

namespace Gnosis.Verifier.CliCopy
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)
open Cli.Selector (Uniform terminated stop)

variable {li ls lb lp impl spec mapping proof : String}
    {v : Cli.Verified li ls lb lp} {deps : List String}
    {c : Checked v impl spec mapping proof deps} {words : List Cli.Arg}

def Invocation.replace (inv : Invocation c words) (uniform : Uniform inv.selected)
    (xs : View) (len : xs.words.length = inv.selected.result.operands.length) :
    Invocation c (terminated xs).words where
  argv := terminated xs
  input := rfl
  selected := Cli.Selector.replace inv.selected uniform xs len
  emitted := inv.emitted
  range := fun s hit => by
    change xs.words.length < s.limit
    rw [len]
    exact inv.range s hit

/-- The same program, IR and selector script work for all filenames of
this arity. Each session uses the new names in the new order. -/
def AllOperands (c : Checked v impl spec mapping proof deps)
    (cmd : Gnosis.Language.Cli.Command) (ir : String) (reads : Calls) (n : Nat) :=
  c.inputs.command = some cmd /\ Compiler.compileProgram c.application = .ok ir /\
  forall xs : View, xs.words.length = n ->
    (Cli.Invocation cmd (terminated xs).words ([],stop xs) /\
      Cli.Grammar.Admits spec (terminated xs).words ([],stop xs)) /\
    Cli.Selector.SourceRun c.program (terminated xs) reads 2 /\
    Cli.launch (terminated xs) 2 = .start xs (Int32.ofNat n) /\
    Cli.Driver.Selection (terminated xs) xs 2 (Int32.ofNat n) /\
    exists s, List.Mem s c.core.contracts /\ n < s.limit /\
      forall cs r, Copy.Session s.capacity n cs r ->
        (r.stopped = true -> Copy.Buffer.Canonical cs) ->
        Copy.Buffer.Guarantee c.program s.capacity n cs r /\
        MainRun c.application (terminated xs) reads 2 n cs r /\
        exists k, k <= n /\ Copy.openedWords xs cs = (xs.words.take k).map some /\
          (r.failed = false -> k = n)

theorem Invocation.allOperands (inv : Invocation c words) (uniform : Uniform inv.selected) :
    AllOperands c inv.selected.cmd inv.emitted.ir inv.selected.calls
      inv.selected.result.operands.length := by
  refine .intro inv.selected.declared (.intro (c.operands inv).2.2.2.1 ?_)
  intro xs len
  let other := inv.replace uniform xs len
  let .intro _ (.intro _ (.intro policy (.intro _ (.intro run
    (.intro s (.intro mem (.intro view (.intro handoff (.intro bound (.intro picked guarantee)))))))))) :=
    c.operands other
  have same : view = xs := by
    have eq : view.words = xs.words := handoff.selected
    cases view
    cases xs
    congr
  subst view
  have start : Cli.launch (terminated xs) (Cli.firstOperand (terminated xs) (stop xs)) =
      .start xs (Int32.ofNat xs.words.length) := handoff.start
  change Cli.Selector.SourceRun c.program (terminated xs) inv.selected.calls
    (Cli.firstOperand (terminated xs) (stop xs)) at run
  change Cli.Driver.Selection (terminated xs) xs (Cli.firstOperand (terminated xs) (stop xs))
    (Int32.ofNat xs.words.length) at picked
  rw [Cli.Selector.stopIndex] at start run picked
  refine .intro policy (.intro run ?_)
  rw [<- len]
  refine .intro start (.intro picked (.intro s (.intro mem (.intro bound ?_))))
  intro cs r sess errors
  let .intro g (.intro main rest) := guarantee cs r sess errors
  refine .intro g (.intro ?_ rest)
  change MainRun c.application (terminated xs) inv.selected.calls
    (Cli.firstOperand (terminated xs) (stop xs)) xs.words.length cs r at main
  rwa [Cli.Selector.stopIndex] at main

def Invocation.generalize (inv : Invocation c words) :
    Option (PLift (AllOperands c inv.selected.cmd inv.emitted.ir inv.selected.calls
      inv.selected.result.operands.length)) :=
  if ok : Uniform inv.selected then some (.up (inv.allOperands ok)) else none

end Gnosis.Verifier.CliCopy
