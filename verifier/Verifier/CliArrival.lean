import Verifier.CliProjection
import Verifier.ArgumentMatch

/-! A successful nested parse locates an actual continuation inside the
linked code. Plugging a different continuation into that same position
reuses the dispatch and parser prefix, even if the real tail diverges. -/
namespace Gnosis.Verifier.Cli.OptionCode.Tree
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (Command)
open Gnosis.Libraries.Arguments (View)
open Statement.Argv (Checks)

inductive Route : Command -> List String -> Command -> Prop where
  | here {c} : c.children = [] -> Route c [] c
  | next {c d w names leaf} : c.children.find? (named w) = some d ->
      Route d names leaf -> Route c (d.name :: names) leaf

inductive Branch where
  | compare (key : String) (index : Int32) (label : List Char)
  | test (e : Expr)

def Branch.wrap (b : Branch) (yes no : Stmt) : Stmt :=
  match b with
  | .compare key i label => ML.matchArg key (.i32Lit i) label yes no
  | .test e => .ite e yes no

/-- A single hole in a branch, ending at the tail of a real option loop. -/
inductive Spine where
  | parse (depth off : Nat) (name : String) (controller : Stmt)
  | branch (b : Branch) (flag : Bool) (yes no : Stmt) (inner : Spine)

def Spine.plug (opts : Options) (tail : Stmt) : Spine -> Stmt
  | .parse depth off name ctl => bodyAt depth off opts name ctl tail
  | .branch b flag yes no inner => b.wrap
      (if flag then inner.plug opts tail else yes)
      (if flag then no else inner.plug opts tail)

structure Located (p : Program) (s : Stmt) (g : EvalEnv) (argv : View) (out : Selection)
    (leaf : Command) (sp : Spine) (tail : Stmt) (env : EvalEnv) (reads : Calls) : Prop where
  actual : sp.plug (options leaf) tail = s
  probes : Checks argv reads
  first : env.lookup? "cli_index" = some (.i32 (firstOperand argv out.2))
  count : env.lookup? "cli_left" = some (.i32 (Int32.ofNat out.2.operands.length))
  values : exists ws, Tracks argv blank out.2.hits ws /\
    forall d, List.Mem d (options leaf) -> env.lookup? d.slot = some (.i32 (ws d.long))
  slices : Projection.Projected p leaf argv out.2 tail env
  resume : forall body cs result rest, Runs p body env cs (.returned result) rest ->
    Runs p (sp.plug (options leaf) body) g (reads ++ cs) (.returned result) rest

def Arrived (p : Program) (s : Stmt) (g : EvalEnv) (argv : View) (c : Command) (out : Selection) :=
  exists leaf sp tail env reads, Route c out.1 leaf /\ Located p s g argv out leaf sp tail env reads

def EntryAt (p : Program) (argv : View) (c : Command) (out : Selection) :=
  exists name s, lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 s) /\
    Arrived p s (arguments name argv.words.length) argv c out

variable {p : Program} {g : EvalEnv} {c d : Command} {argv : View} {out : Selection}
  {s : Stmt} {sp : Spine} {env : EvalEnv} {reads : Calls} {tail : Stmt}

/-- In particular the prefix can return either cursor projection without
assuming an execution of the rest of the program. -/
theorem Located.probe (h : Located p s g argv out c sp tail env reads)
    {x : String} {n : Int32} (hit : env.lookup? x = some (.i32 n)) (rest : Calls) :
    Runs p (sp.plug (options c) (.return (.var x))) g (reads ++ rest) (.returned (.i32 n)) rest :=
  h.resume _ _ _ _ (.ret (.var hit))

theorem Located.continue (h : Located p s g argv out c sp tail env reads)
    {cs rest : Calls} {v : Value} (run : Runs p tail env cs (.returned v) rest) :
    Runs p s g (reads ++ cs) (.returned v) rest := by
  rw [<- h.actual]
  exact h.resume _ _ _ _ run

/-- Probe any named slice or compose a client execution at the very
same position in the original linked entry. -/
theorem Located.operands (h : Located p s g argv out c sp tail env reads) :
    exists a body inner,
      sp.plug (options c) (Symbolic.Silent.Pad.plug body a) = s /\
      Projection.Slots c argv out.2 inner /\
      forall b cs v rest, Runs p b inner cs (.returned v) rest ->
        Runs p (sp.plug (options c) (a.plug b)) g (reads ++ cs) (.returned v) rest := by
  let .intro a (.intro body (.intro inner (.intro eq (.intro slots run)))) := h.slices
  refine .intro a (.intro body (.intro inner (.intro ?_ (.intro slots ?_))))
  . rw [eq,h.actual]
  exact fun b cs v rest next => h.resume _ _ _ _ (run b cs v rest next)

theorem Arrived.next {word : Arg} {path : List String} {r : Result}
    (h : Arrived p s g argv d (path,r)) (pick : c.children.find? (named word) = some d) :
    Arrived p s g argv c (d.name :: path,r) := by
  let .intro leaf (.intro t (.intro k (.intro f (.intro cs (.intro route ok))))) := h
  exact .intro leaf (.intro t (.intro k (.intro f (.intro cs
    (.intro (.next pick route) (.mk ok.actual ok.probes ok.first ok.count ok.values ok.slices ok.resume))))))

theorem Arrived.wrap {flag : Bool} {yes no : Stmt} {next : EvalEnv} (b : Branch)
    (h : Arrived p (if flag then yes else no) next argv c out) (valid : Checks argv reads)
    (step : forall y n cs v rest,
      Runs p (if flag then y else n) next cs (.returned v) rest ->
      Runs p (b.wrap y n) g (reads ++ cs) (.returned v) rest) :
    Arrived p (b.wrap yes no) g argv c out := by
  let .intro leaf (.intro t (.intro k (.intro f (.intro cs (.intro route ok))))) := h
  refine .intro leaf (.intro (.branch b flag yes no t) (.intro k (.intro f
    (.intro (reads ++ cs) (.intro route (.mk ?_ (appendChecks valid ok.probes)
      ok.first ok.count ok.values ok.slices ?_))))))
  . simp only [Spine.plug, ok.actual]
    cases flag <;> rfl
  . intro body more v rest run
    rw [List.append_assoc, Spine.plug]
    apply step
    have r := ok.resume body more v rest run
    cases flag <;> exact r

end Gnosis.Verifier.Cli.OptionCode.Tree
