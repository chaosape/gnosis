import Verifier.ReaderInvocation
import Verifier.FileReader

/-! The specification selects the reference option grammar. Check every
combination of switches in every operand domain, or check a particular
argument vector against every applicable domain. Each such invocation
still ranges over all input bytes, partitions and declared replies. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream
open Gnosis.Verifier.Cli (Arg Options Grammar policy)
open Gnosis.Verifier.Cli.OptionCode (Sized)
open Gnosis.Verifier.Cli.OptionCode.Paths (Matches keys flags)
open Gnosis.Libraries.Arguments (View)
open Symbolic (Family Domain Every)
open Scan.Paths (Plan)

structure Leaf where
  opts : Options
  lower : Nat
  upper : Option Nat
  deriving DecidableEq

def Leaf.grammar (l : Leaf) := Grammar.leaf l.opts l.lower l.upper

inductive Query where
  | combinations
  | input (words : List Arg)

def Match (l : Leaf) (args : List Arg) (a : Command) :=
  a.view.words = args /\ Sized a.view /\ Grammar.run policy l.grammar args = some ([],a.result)

def resolve (m : IR.Module) (gas : Nat) (l : Leaf) (args : List Arg) :
    Except String {a : Command // Match l args a} := do
  if args.length > gas then throw "argument count limit exceeded"
  if clean : args.all (fun w => !w.contains 0) then
    let v := View.mk args (by intro w h; have val := List.all_eq_true.mp clean w h; simp at val; exact val)
    if size : args.length + 1 < 2^31 /\ args.all (fun w => decide (w.length + 2 < 2^63)) then
      match parsedAt : Grammar.run policy l.grammar args with
      | some ([],r) =>
        let .mk probes valid <- collect v gas (IR.execute m entry [.w32 (Int32.ofNat args.length).toBitVec] gas)
        return .mk (.mk v r probes valid) (.intro rfl (.intro
          (.intro size.1 (fun w h => of_decide_eq_true (List.all_eq_true.mp size.2 w h))) parsedAt))
      | _ => throw "argument vector not admitted by the reference CLI"
    throw "argument view outside signed bounds"
  throw "NUL in argument"

def applies (d : Domain) (r : Gnosis.Verifier.Cli.Result) :=
  (d.count.isNone || d.count == some r.operands.length) &&
    (d.first.isNone || r.operands.head? == d.first)

theorem applies_iff (d : Domain) (r : Gnosis.Verifier.Cli.Result) :
    applies d r = true <-> Matches d r := by
  simp only [applies,Bool.and_eq_true,Bool.or_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,
    Matches,Gnosis.Verifier.Cli.OptionCode.Paths.Covers]
  constructor
  . intro h
    let .intro count first := h
    refine .intro count ?_
    intro word eq
    rw [eq] at first
    exact first.resolve_left (fun e => nomatch e)
  . intro h
    let .intro count first := h
    refine .intro count ?_
    cases h : d.first with
    | none => exact .inl rfl
    | some w => exact .inr (first w h)

def usesBlock (p : Plan) (f : Family) (d : Domain) (active : List String) :=
  forall (choose : String -> Bool) err,
    (choice p f d active (f.choices.filter choose) err).trace.contains .block = true

/-- Carry forward the nonvacuity requirement on the selected reader
premise. A refused allocation cannot witness a successful read. -/
def CoversCase (ir : String) (s : Scan.Spec) (p : Plan) (f : Family) (d : Domain)
    (active : List String) (a : Command) :=
  Matches d a.result /\ Satisfies ir s p f d active a /\
    ((jobs p f).all (fun j => j.trace.contains .block) -> usesBlock p f d active)

variable {site : Site} {s : Scan.Spec} {ir : String}

def caseCheck (gas : Nat) (dec : IR.decode ir = some site.g.program) (ok : Correct site s)
    (p : Plan) (f : Family) (d : Domain) (active : List String) (a : Command) :
    Except String (PLift (CoversCase ir s p f d active a)) := do
  if hit : applies d a.result then
    if live : ((jobs p f).all (fun j => j.trace.contains .block) = true ->
        (outcomes p f d active).all (fun j => j.trace.contains .block) = true) then
      let .up run <- replayAt gas dec ok p f d active a
      return .up (.intro ((applies_iff ..).mp hit) (.intro run
        (fun reads choose err => List.all_eq_true.mp (live reads) _ (selectedOutcome p f d active choose err))))
    throw "declared reader can skip its scan on this invocation"
  throw "operand domain mismatch"

/-- Exercise the declared long spellings with a terminator, separate
short options in reverse order, and a cluster when all are flags. The
reference grammar checks the result of each construction. -/
def examples (l : Leaf) (d : Domain) (active : List String) : List (List Arg) :=
  let operands := List.replicate (d.count.getD l.lower) (d.first.getD [])
  let opts := l.opts.filter (fun o => active.contains o.long)
  let key := fun (o : Gnosis.Language.Cli.OptionDecl) => (o.short.getD ' ').toUInt8
  let form := fun (long : Bool) (o : Gnosis.Language.Cli.OptionDecl) =>
    let w := if long then ("--" ++ o.long).toUTF8.data.toList else [45,key o]
    if o.required then [w,[120]] else [w]
  let long := opts.flatMap (form true) ++ [[45,45]] ++ operands
  let rest := match d.first with
    | some (45 :: _ :: _) => [([45,45] : Arg)] ++ operands
    | _ => operands
  let short := opts.reverse.flatMap (form false) ++ rest
  let group := if opts.length < 2 || opts.any (fun o => o.required) then []
    else [(45 :: opts.map key) :: rest]
  (long :: short :: group).eraseDups

def Example (ir : String) (s : Scan.Spec) (p : Plan) (l : Leaf) (f : Family)
    (d : Domain) (active : List String) (args : List Arg) :=
  exists a, Match l args a /\ flags l.opts a.result = active /\
    CoversCase ir s p f d active a

def Represented (ir : String) (s : Scan.Spec) (p : Plan) (l : Leaf) (f : Family)
    (d : Domain) (active : List String) :=
  (examples l d active).isEmpty = false /\
  Every (examples l d active) (Example ir s p l f d active)

def checkExamples (gas : Nat) (dec : IR.decode ir = some site.g.program) (ok : Correct site s)
    (p : Plan) (l : Leaf) (f : Family) (d : Domain) (active : List String) :
    Except String (PLift (Represented ir s p l f d active)) := do
  if populated : (examples l d active).isEmpty = false then
    let .up all <- Symbolic.checkAll (q := Example ir s p l f d active) (fun args => do
      let .mk a found <- resolve site.g.program gas l args
      if same : flags l.opts a.result = active then
        let .up run <- (caseCheck gas dec ok p f d active a).mapError
          (fun msg => s!"flags {active}, operand count {a.result.operands.length}: {msg}")
        return .up (.intro a (.intro found (.intro same run)))
      throw "reference parser disagrees with selected flags") (examples l d active)
    return .up (.intro populated all)
  throw "no argument vectors for the selected flags"

def Coverage (ir : String) (s : Scan.Spec) (p : Plan) (l : Leaf) (f : Family) : Query -> Prop
  | .combinations =>
    f.domains.isEmpty = false /\ Every f.domains fun d =>
      Every (Symbolic.subsets p.switches) (Represented ir s p l f d)
  | .input args =>
    exists a, Match l args a /\ (exists d, List.Mem d f.domains /\ Matches d a.result) /\
      Every f.domains fun d => Matches d a.result ->
        CoversCase ir s p f d (flags l.opts a.result) a

def checkCoverage (gas : Nat) (dec : IR.decode ir = some site.g.program) (ok : Correct site s)
    (p : Plan) (l : Leaf) (f : Family) (q : Query) :
    Except String (PLift (Coverage ir s p l f q)) := do
  if f.choices.length > 10 then throw "reader choice limit exceeded"
  match which : q with
  | .combinations =>
    if p.switches.length + f.choices.length > 14 then throw "combined scan choice limit exceeded"
    if nonempty : f.domains.isEmpty = false then
      let .up all <- Symbolic.checkAll (fun d => do
        if d.count.getD l.lower > gas then throw "operand count limit exceeded"
        Symbolic.checkAll (checkExamples gas dec ok p l f d) (Symbolic.subsets p.switches)) f.domains
      return .up (by rw [which]; exact And.intro nonempty all)
    throw "empty scan domain"
  | .input args =>
    let .mk a found <- resolve site.g.program gas l args
    if someCase : f.domains.any (fun d => applies d a.result) then
      let .up all <- Symbolic.checkAll (q := fun d => Matches d a.result ->
          CoversCase ir s p f d (flags l.opts a.result) a) (fun d => do
        if same : applies d a.result then
          let .up run <- caseCheck gas dec ok p f d (flags l.opts a.result) a
          return .up (fun _ => run)
        else return .up (fun h => False.elim (same ((applies_iff ..).mpr h)))) f.domains
      return .up (by
        let .intro d (.intro hit yes) := List.any_eq_true.mp someCase
        rw [which]
        exact Exists.intro a (.intro found (.intro (.intro d (.intro hit ((applies_iff ..).mp yes))) all)))
    throw "argument vector outside selected operand domains"

end Gnosis.Verifier.FileProof.Reader
