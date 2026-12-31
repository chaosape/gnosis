import Verifier.Cli

/-! A byte-oriented reference semantics. Classification depends only on
the current argument. A required value bypasses classification entirely.
The result records occurrences in order, before the last-value projection. -/
namespace Gnosis.Verifier.Cli
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (OptionDecl)

abbrev Arg := List UInt8
abbrev Options := List OptionDecl
abbrev Symbol := Prod Event String
abbrev Hit := Prod String (Option Arg)

structure Result where
  hits : List Hit
  operands : List Arg
  deriving Repr, DecidableEq

def Result.push (k : String) (v : Option Arg) (r : Result) : Result :=
  { r with hits := (k,v) :: r.hits }

def symbol : Option OptionDecl -> Symbol
  | none => (.unknown, "")
  | some d => (if d.required then .value else .flag, d.long)

def classify (opts : Options) : Arg -> List Symbol
  | [45,45] => [(.terminator, "")]
  | 45 :: 45 :: name =>
    [symbol (opts.find? (fun d => d.long.toUTF8.data.toList == name))]
  | 45 :: c :: cs =>
    (c :: cs).map fun b => symbol (opts.find? (fun d => d.short.any (fun ch => ch.toNat == b.toNat)))
  | _ => [(.operand, "")]

theorem classify_nonempty (opts : Options) (x : Arg) :
    (classify opts x).isEmpty = false := by
  unfold classify
  split <;> simp

/-- Empty pending input means load the next whole argument. A group of
short options shares the same head of argv until its final character. -/
inductive Parsed (opts : Options) : List Arg -> List Symbol -> Result -> Prop where
  | empty : Parsed opts [] [] (.mk [] [])
  | load {x xs r} : Parsed opts (x :: xs) (classify opts x) r -> Parsed opts (x :: xs) [] r
  | leave {x xs} : Parsed opts (x :: xs) [(.operand, "")] (.mk [] (x :: xs))
  | stop {x xs} : Parsed opts (x :: xs) [(.terminator, "")] (.mk [] xs)
  | flag {x xs k r} : Parsed opts xs [] r ->
      Parsed opts (x :: xs) [(.flag, k)] (r.push k none)
  | cluster {x xs k y ys r} : Parsed opts (x :: xs) (y :: ys) r ->
      Parsed opts (x :: xs) ((.flag, k) :: y :: ys) (r.push k none)
  | value {x v xs k r} : Parsed opts xs [] r ->
      Parsed opts (x :: v :: xs) [(.value, k)] (r.push k (some v))

def look (more : List Symbol) (xs : List Arg) : Ahead :=
  if more.isEmpty then if xs.isEmpty then .last else .nextArg else .nextChar

abbrev Controller := Event -> Ahead -> Action

/-- A terminating driver over byte strings. Recursion reduces the number
of arguments, loads the current argument once, or shortens its cluster. -/
def walk (choose : Controller) (opts : Options) (argv : List Arg) (pending : List Symbol) :
    Option Result :=
  match argv, pending with
  | [], [] => some (.mk [] [])
  | [], _ :: _ => none
  | x :: xs, [] => walk choose opts (x :: xs) (classify opts x)
  | x :: xs, (e,k) :: more =>
    match choose e (look more xs), more, xs with
    | .leave, [], _ => if k == "" then some (.mk [] (x :: xs)) else none
    | .stop, [], _ => if k == "" then some (.mk [] xs) else none
    | .takeOne, [], rest => (walk choose opts rest []).map (Result.push k none)
    | .takeTwo, [], v :: rest => (walk choose opts rest []).map (Result.push k (some v))
    | .continueCluster, y :: ys, rest =>
      (walk choose opts (x :: rest) (y :: ys)).map (Result.push k none)
    | _, _, _ => none
termination_by (argv.length, if pending.isEmpty then 1 else 0, pending.length)
decreasing_by
  all_goals simp [classify_nonempty, Prod.lex_def] <;> omega

variable {opts : Options} {argv : List Arg} {pending : List Symbol} {r : Result}

theorem Parsed.complete (h : Parsed opts argv pending r) :
    walk policy opts argv pending = some r := by
  induction h with
  | empty | leave | stop => rw [walk.eq_def] <;> rfl
  | load _ ih => rw [walk.eq_def]; exact ih
  | @flag x xs k r _ ih =>
    rw [walk.eq_def]
    cases xs <;> simp [look, policy, ih]
  | cluster _ ih => rw [walk.eq_def]; simp [look, policy, ih]
  | value _ ih => rw [walk.eq_def]; simp [look, policy, ih]

theorem sound {argv : List Arg} {pending : List Symbol} {r : Result}
    (h : walk policy opts argv pending = some r) :
    Parsed opts argv pending r := by
  cases argv with
  | nil =>
    cases pending with
    | nil => rw [walk.eq_def] at h; cases h; exact .empty
    | cons => rw [walk.eq_def] at h; contradiction
  | cons x xs =>
    cases pending with
    | nil =>
      rw [walk.eq_def] at h
      exact .load (sound h)
    | cons hd more =>
      cases hd with | mk e k =>
      rw [walk.eq_def] at h
      cases e with
      | operand | terminator =>
        cases more <;> simp [policy] at h
        all_goals
          let .intro key eq := h
          subst k
          cases eq
          first | exact .leave | exact .stop
      | unknown => simp [policy] at h
      | flag =>
        cases more with
        | nil =>
          have action : policy .flag (look [] xs) = .takeOne := by cases xs <;> rfl
          simp [action] at h
          let .intro out (.intro sub eq) := h
          subst r
          exact .flag (sound sub)
        | cons =>
          simp [policy, look] at h
          let .intro out (.intro sub eq) := h
          subst r
          exact .cluster (sound sub)
      | value =>
        cases more <;> cases xs <;> simp [policy, look] at h
        let .intro out (.intro sub eq) := h
        subst r
        exact .value (sound sub)
termination_by (argv.length, if pending.isEmpty then 1 else 0, pending.length)
decreasing_by
  all_goals simp_all [classify_nonempty, Prod.lex_def] <;> omega

/-- Each value in the result is a distinct position of the consumed
prefix, in order, even when several arguments are byte-for-byte equal. -/
theorem Parsed.accounting (h : Parsed opts argv pending r) :
    exists consumed, argv = consumed ++ r.operands /\
      List.Sublist (r.hits.filterMap Prod.snd) consumed := by
  induction h with
  | empty | leave => exact .intro [] (.intro rfl .slnil)
  | stop => exact .intro [_] (.intro rfl (.cons _ .slnil))
  | load _ ih => exact ih
  | flag _ ih =>
    let .intro taken (.intro eq sub) := ih
    exact .intro (_ :: taken) (.intro (congrArg (List.cons _) eq) (.cons _ sub))
  | cluster _ ih => exact ih
  | value _ ih =>
    let .intro taken (.intro eq sub) := ih
    exact .intro (_ :: _ :: taken)
      (.intro (congrArg (List.cons _) (congrArg (List.cons _) eq)) (.cons _ (.cons_cons _ sub)))

def Known (opts : Options) (s : Symbol) : Prop :=
  s.1 = .flag \/ s.1 = .value ->
    exists d, List.Mem d opts /\ d.long = s.2 /\ d.required = (s.1 == .value)

private theorem known_lookup (f : OptionDecl -> Bool) : Known opts (symbol (opts.find? f)) := by
  cases eq : opts.find? f with
  | none => simp [Known, symbol]
  | some d =>
    intro _
    refine .intro d (.intro (List.mem_of_find?_eq_some eq) (.intro rfl ?_))
    cases h : d.required <;> simp [symbol, h]

theorem known_classification (x : Arg) (s : Symbol) (h : List.Mem s (classify opts x)) :
    Known opts s := by
  unfold classify at h
  split at h
  . cases h with
    | head => simp [Known]
    | tail _ no => cases no
  . cases h with
    | head => exact known_lookup _
    | tail _ no => cases no
  . let .intro b (.intro _ eq) := List.mem_map.mp h
    subst s
    exact known_lookup _
  . cases h with
    | head => simp [Known]
    | tail _ no => cases no

def Declared (opts : Options) (hit : Hit) : Prop :=
  exists d, List.Mem d opts /\ d.long = hit.1 /\ d.required = hit.2.isSome

theorem Parsed.declared (h : Parsed opts argv pending r)
    (known : forall s, List.Mem s pending -> Known opts s) :
    forall hit, List.Mem hit r.hits -> Declared opts hit := by
  induction h with
  | empty | leave | stop => intro hit no; cases no
  | load _ ih => exact ih (known_classification _)
  | flag _ ih | cluster _ ih | value _ ih =>
    intro hit mem
    cases mem with
    | head =>
      have ok := known _ (.head _)
      apply ok
      first | exact .inl rfl | exact .inr rfl
    | tail _ mem =>
      apply ih _ _ mem
      intro s hs
      exact known s (.tail _ hs)

variable {impl spec binding proof : String}

/-- The action selected by the audited table. Coverage makes the
fallback unreachable, and the ML proof fixes its execution. -/
def Verified.select (v : Verified impl spec binding proof) : Controller :=
  fun e a => (v.contract.lookup (e,a)).getD .reject

theorem Verified.policy_eq (v : Verified impl spec binding proof) : v.select = policy := by
  funext e a
  unfold select
  rw [(v.case_ok e a).1]
  rfl

theorem Verified.parse_iff (v : Verified impl spec binding proof) :
    walk v.select opts argv [] = some r <-> Parsed opts argv [] r := by
  rw [v.policy_eq]
  exact .intro sound Parsed.complete

theorem Verified.accounting (v : Verified impl spec binding proof)
    (ok : walk v.select opts argv [] = some r) :
    (exists consumed, argv = consumed ++ r.operands /\
      List.Sublist (r.hits.filterMap Prod.snd) consumed) /\
    forall hit, List.Mem hit r.hits -> Declared opts hit := by
  have h := v.parse_iff.mp ok
  exact .intro h.accounting (h.declared (by intro _ no; cases no))

open Gnosis.Language.Cli (Command Switch)

abbrev Selection := Prod (List String) Result

def named (word : Arg) (child : Command) := child.name.toUTF8.data.toList == word

/-- Successful calls to the application only. Help and errors are terminal
outcomes. A group consumes exactly one word before entering a child. -/
inductive Invocation : Command -> List Arg -> Selection -> Prop where
  | leaf {c : Command} {args r}
      (terminal : c.children = [])
      (parsed : Parsed (c.switches.map Switch.option) args [] r)
      (run : r.hits.any (fun h => Command.isDisplay h.1) = false)
      (lower : c.minimum <= r.operands.length)
      (upper : c.unlimited = true \/ r.operands.length <= c.operands.length) :
      Invocation c args ([],r)
  | child {c d : Command} {word args path r}
      (pick : c.children.find? (named word) = some d)
      (next : Invocation d args (path,r)) :
      Invocation c (word :: args) (d.name :: path,r)

/-- Reference dispatch uses the same declaration as help generation and
specialization. The recursion is on unconsumed argv, even for nested groups. -/
def invoke (choose : Controller) (c : Command) (args : List Arg) : Option Selection :=
  if c.children.isEmpty then
    ((walk choose (c.switches.map Switch.option) args []).filter (fun r =>
      !(r.hits.any (fun h => Command.isDisplay h.1)) && c.accepts r.operands.length)).map
      (fun r => ([],r))
  else match args with
    | [] => none
    | word :: rest => do
      let d <- c.children.find? (named word)
      let (path,r) <- invoke choose d rest
      return (d.name :: path,r)

variable {c : Command} {out : Selection}

private theorem run_leaf (v : Verified impl spec binding proof) (terminal : c.children = []) :
    invoke v.select c argv = some out <->
    exists r, Parsed (c.switches.map Switch.option) argv [] r /\
      r.hits.any (fun h => Command.isDisplay h.1) = false /\
      c.minimum <= r.operands.length /\
      (c.unlimited = true \/ r.operands.length <= c.operands.length) /\ ([],r) = out := by
  rw [invoke.eq_def]
  simp [terminal, Option.filter_eq_some_iff, v.parse_iff, Command.accepts, and_assoc]

theorem Verified.invoke_iff (v : Verified impl spec binding proof) :
    invoke v.select c argv = some out <-> Invocation c argv out := by
  constructor
  . induction argv generalizing c out with
    | nil =>
      intro h
      by_cases e : c.children = []
      . let .intro r (.intro hp (.intro hr (.intro hl (.intro hu eq)))) := (run_leaf v e).mp h
        subst out
        exact .leaf e hp hr hl hu
      . simp [invoke, e] at h
    | cons word args ih =>
      intro h
      by_cases e : c.children = []
      . let .intro r (.intro hp (.intro hr (.intro hl (.intro hu eq)))) := (run_leaf v e).mp h
        subst out
        exact .leaf e hp hr hl hu
      . rw [invoke] at h
        cases pick : c.children.find? (named word) with
        | none => simp [e, pick] at h
        | some d =>
          cases sub : invoke v.select d args with
          | none => simp [e, pick, sub] at h
          | some pair =>
            let .mk path r := pair
            simp [e, pick, sub] at h
            subst out
            exact .child pick (ih sub)
  . intro h
    induction h with
    | leaf e hp hr hl hu =>
      exact (run_leaf v e).mpr (.intro _ (.intro hp (.intro hr (.intro hl (.intro hu rfl)))))
    | @child c d word args path r pick _ ih =>
      have ne : Not (c.children = []) := by
        intro eq
        simp [eq] at pick
      rw [invoke]
      simp [ne, pick, ih]

/-- Follow declared names from the root. A path can only end at a leaf. -/
def resolves (c : Command) : List String -> Option Command
  | [] => if c.children.isEmpty then some c else none
  | name :: rest => do
    let next <- c.children.find? (named name.toUTF8.data.toList)
    resolves next rest

/-- The selected words really are the initial argv prefix. All values
come from the following option segment, before the untouched operands.
Each hit has the kind declared by the selected leaf. -/
theorem Invocation.accounting {path : List String} (h : Invocation c argv (path,r)) :
    exists (leaf : Command) (taken : List Arg),
      resolves c path = some leaf /\
      argv = path.map (fun name => name.toUTF8.data.toList) ++ taken ++ r.operands /\
      List.Sublist (r.hits.filterMap Prod.snd) taken /\
      (forall hit, List.Mem hit r.hits -> Declared (leaf.switches.map Switch.option) hit) /\
      leaf.accepts r.operands.length = true := by
  generalize he : (path,r) = pair at h
  induction h generalizing path r with
  | @leaf c args a terminal parsed _ lower upper =>
    cases he
    let .intro taken (.intro split sub) := parsed.accounting
    refine .intro c (.intro taken (.intro (by simp [resolves, terminal])
      (.intro split (.intro sub (.intro (parsed.declared (by intro _ no; cases no)) ?_)))))
    simp [Command.accepts, lower, upper]
  | @child c d word args p a pick _ ih =>
    cases he
    let .intro selected (.intro taken (.intro entry (.intro split rest))) := ih rfl
    have same := List.find?_some pick
    have eq : d.name.toUTF8.data.toList = word := eq_of_beq same
    subst word
    exact .intro selected (.intro taken (.intro (by rw [resolves, pick]; exact entry)
      (.intro (congrArg (List.cons _) split) rest)))

theorem Verified.linked (v : Verified impl spec binding proof) {text : String} {p : Program}
    (ok : Gnosis.Language.Cli.link v.lib text = .ok p) :
    Gnosis.Language.Cli.Installed v.lib p /\
    forall (e : Event) (a : Ahead) (cs : Calls),
      Runs p v.lib.body (frame e a) cs (.returned (.i32 (v.select e a).code)) cs /\
      Evaluates p v.lib.body (frame e a) cs (.returned (.i32 (v.select e a).code)) cs := by
  rw [v.policy_eq]
  exact .intro (Gnosis.Language.Cli.installed ok) (fun e a cs => (v.guarantee e a p cs).2)

end Gnosis.Verifier.Cli
