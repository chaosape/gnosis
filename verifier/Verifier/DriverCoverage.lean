import Prover.RequiredFacts
import Verifier.ServiceInclusion
import Verifier.ReaderServices

/-! Join three independently proved R conclusions. The execution
predicate is a parameter. Dispatch depends on the actual reference
parse of an arbitrary immutable argument vector. -/
namespace Gnosis.Verifier.Stream.Scan.Driver
open Gnosis.Prover.Reasoning
open Gnosis.Language.Cli (Command)
open Gnosis.Verifier.Cli (Result Grammar)
open Gnosis.Verifier.Cli.OptionCode (Sized options)
open Gnosis.Verifier.Cli.OptionCode.Paths (keys flags Matches)
open Gnosis.Libraries.Arguments (View)

def requestsInput (cmd : Command) (p : Paths.Plan) (f : Symbolic.Family)
    (d : Symbolic.Domain) :=
  d.count == some 0 && d.first.isNone &&
    (Symbolic.subsets (keys (options cmd))).all fun active =>
      (Symbolic.subsets f.choices).all fun extra =>
        [false,true].all fun err =>
          (f.trace (Paths.conditions p active (d.tags ++ extra) err)).contains .block

structure Selection (cmd : Command) (c : Contract) where
  paths : Paths.Plan
  fold : Fold.Contract
  exits : Exits.Contract
  hasPaths : c.paths = some paths
  hasFold : c.fold = some fold
  hasExits : c.exits = some exits
  reader : Ground.Required paths.theory
  files : Ground.Required fold.theory
  early : Ground.Required exits
  domain : Symbolic.Domain
  member : List.Mem domain reader.item.domains
  live : requestsInput cmd paths reader.item domain

def select (cmd : Command) (c : Contract) : Except String (Selection cmd c) := do
  match hp : c.paths, hf : c.fold, he : c.exits with
  | none, _, _ => throw "driver needs paths"
  | _, none, _ => throw "driver needs a nonempty operand fold"
  | _, _, none => throw "driver needs CLI exits"
  | some p, some f, some e =>
    let .mk reader _ <- (Ground.requireFact p.theory fun a =>
      a.domains.any (requestsInput cmd p a)).mapError (fun msg => "stdin reader: " ++ msg)
    let .mk files _ <- (Ground.requireFact f.theory (fun _ => true)).mapError
      (fun msg => "operand fold: " ++ msg)
    let .mk early _ <- (Ground.requireFact e (fun _ => true)).mapError
      (fun msg => "CLI exits: " ++ msg)
    for mem : d in reader.item.domains do
      if h : requestsInput cmd p reader.item d then
        return .mk p f e hp hf he reader files early d mem h
    throw "no live stdin reader"

variable {cmd : Command} {c : Contract} {spec : String} {run : EntryCase -> Prop}
  {li ls lb lp : String} {lib : Gnosis.Verifier.Cli.Verified li ls lb lp}

structure Claims (x : Selection cmd c) (run : EntryCase -> Prop) (spec : String)
    (lib : Gnosis.Verifier.Cli.Verified li ls lb lp) : Prop where
  paths : forall f : Ground.Required x.paths.theory,
    Paths.HoldsUsing run c.spec x.paths spec lib.lib cmd f.item
  files : Fold.HoldsUsing run c.spec spec lib.lib cmd x.files.item
  early : Exits.HoldsUsing run spec lib.lib cmd x.early.item

variable {x : Selection cmd c}

theorem Selection.matchesEmpty (x : Selection cmd c) {r : Result} (noneLeft : r.operands = []) :
    Matches x.domain r := by
  have h := x.live
  simp only [requestsInput,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
  exact .intro (.inr (by rw [noneLeft]; exact h.1.1))
    (fun _ eq => by rw [h.1.2] at eq; contradiction)

theorem Selection.reads (x : Selection cmd c) (r : Result) (choose : String -> Bool) (err : Bool) :
    (x.reader.item.trace (Paths.conditions x.paths (flags (options cmd) r)
      (x.domain.tags ++ x.reader.item.choices.filter choose) err)).contains .block = true := by
  have h := (Bool.and_eq_true_iff.mp x.live).2
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _
    (Symbolic.exhaustive _ _)) _ (Symbolic.exhaustive _ _)) err (by cases err <;> simp)

theorem Claims.stdin (h : Claims x run spec lib) {argv : View} {r : Result} (size : Sized argv)
    (admitted : Grammar.Admits spec argv.words ([],r)) (empty : r.operands = [])
    (choose : String -> Bool) err xs cs (path : Reads x.paths.channel.input cs xs err)
    (small : xs.length < 2^63) :
    let active := flags (options cmd) r
    let extra := x.domain.tags ++ x.reader.item.choices.filter choose
    let row := Paths.row x.paths c.spec x.reader.item argv r active extra err xs cs
    let trace := x.reader.item.trace (Paths.conditions x.paths active extra err)
    trace.contains .block = true /\ run row /\
      FileProof.Reader.Effects x.paths.channel.input cs err row.calls
        (Symbolic.Resource.data xs trace) argv := by
  have w := (h.paths x.reader).2 _ _ _ _ lib rfl argv [] r size admitted x.domain x.member
    (x.matchesEmpty empty) choose err xs cs path small
  refine .intro (x.reads ..) (.intro w.1 (.intro w.2.1 (.intro w.2.2.1 ?_)))
  intro limit room canonical
  have safe := w.2.2.2 limit room canonical
  exact .intro safe.1 (.intro safe.1.framed safe.2)

open Symbolic (Every Replies)

theorem attemptedCanonical {k : Fold.Policy} (active : List String) {vs : List (Fold.Visit k)}
    (ok : Every vs Fold.canonical) : Every (Fold.attempted active vs) Fold.canonical := by
  induction vs with
  | nil => intro _ hit; cases hit
  | cons v vs ih =>
    intro a hit
    rw [Fold.attempted] at hit
    cases hit with
    | head => exact ok v (.head _)
    | tail _ m =>
      split at m
      . cases m
      exact ih (fun u mem => ok u (.tail _ mem)) a m

/-- The same frame survives the entire ordered fold, including the
prefix actually attempted if the policy stops on an earlier error. -/
theorem Claims.operands (h : Claims x run spec lib) {argv : View} {r : Result} (size : Sized argv)
    (admitted : Grammar.Admits spec argv.words ([],r)) (many : 0 < r.operands.length)
    (fin : Replies) (vs : List (Fold.Visit x.files.item)) (args : Fold.matchesArgs vs r.operands) :
    let k := x.files.item
    let active := flags (options cmd) r
    let visited := Fold.attempted active vs
    let row := Fold.expected c.spec k cmd argv r fin vs
    run row /\ Fold.Services argv k row.calls visited /\
    Fold.Accounting c.spec active (decide (1 < r.operands.length)) fin vs
      (Fold.schedule c.spec k cmd argv r fin vs).2 /\
    forall limit, k.channel.capacity <= limit -> Every visited Fold.canonical ->
      Symbolic.Resource.WithFrame limit row.calls (Fold.inputBytes visited) := by
  have w := (h.files.2 _ _ _ _ lib rfl argv [] r size admitted many).2.2 fin vs args
  exact .intro w.1 (.intro w.2.1 (.intro w.2.2 (fun limit room codes =>
    (w.2.1.2.1.2 limit room codes).framed)))

def Served (run : EntryCase -> Prop) (argv : View) (limit : Nat) :=
  exists row : EntryCase, row.argv = argv /\ run row /\
    exists input, ServiceTrace.Complete argv limit row.calls input \/
      ServiceTrace.CompleteBy Fold.Protocol argv limit row.calls input

/-- Every argument vector has a complete modeled interaction. The
universal claims above constrain the other permitted schedules. -/
theorem Claims.total (h : Claims x run spec lib) (argv : View) (size : Sized argv)
    (limit : Nat) (room : x.paths.channel.capacity <= limit)
    (space : x.files.item.channel.capacity <= limit) : Served run argv limit := by
  rcases (h.early _ _ _ _ lib rfl).2 argv size with normal | early
  . let .intro r admitted := normal
    cases split : r.operands with
    | nil =>
      have input := h.stdin size admitted split (fun _ => false) false [] _ .eof (by decide)
      have complete := (input.2.2.2.2 limit room (fun e => nomatch e)).2.2
      exact .intro _ (.intro rfl (.intro input.2.1 (.intro _ (.inl complete))))
    | cons a rest =>
      have many : 0 < r.operands.length := by simp [split]
      have fold := h.files.2 _ _ _ _ lib rfl argv [] r size admitted many
      let .intro vs args := fold.1
      have labels : (vs.map Fold.response).map Fold.Response.arg = r.operands := by
        rw [List.map_map]; exact args.1
      have legal : Every (vs.map Fold.response) Fold.Response.allowed := by
        intro resp mem
        let .intro v (.intro hit eq) := List.mem_map.mp mem
        rw [<- eq]
        exact .intro (args.2 v hit) (.intro v.allowed (.intro v.owned v.small))
      let .intro visits (.intro _ (.intro matchesArgs codes)) := fold.2.1 _ labels legal
      have w := h.operands size admitted many (fun _ => false) visits matchesArgs
      have complete := w.2.1.1 limit space (attemptedCanonical _ codes)
      exact .intro _ (.intro rfl (.intro w.1 (.intro _ (.inr complete))))
  let .intro cursor (.intro reason exits) := early
  have w := exits (fun _ => false) (fun _ => false)
  exact .intro _ (.intro rfl (.intro w.1 (.intro [] (.inl (w.2 limit)))))

end Gnosis.Verifier.Stream.Scan.Driver
