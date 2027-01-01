import Verifier.CliExitSoundness
import Verifier.SymbolicPrefix

/-! The named operands of a command are one-based slices of the original
argument vector. Replay the actual code between the parser and the client
once for each possible pattern of present operands. -/
namespace Gnosis.Verifier.Cli.OptionCode.Projection
open Gnosis.Language Gnosis.Verifier.Stream Symbolic
open Gnosis.Language.Cli (Command Operand operandSlot)
open Gnosis.Libraries.Arguments (View)

def start (argv : View) (r : Result) (i : Nat) :=
  if i < r.operands.length then argv.words.length - r.operands.length + 1 + i else 0

def width (r : Result) (d : Operand) (i : Nat) :=
  if i < r.operands.length then if d.arity.variadic then r.operands.length - i else 1 else 0

def Slots (c : Command) (argv : View) (r : Result) (env : EvalEnv) :=
  forall d i, List.Mem (d,i) c.operands.zipIdx ->
    env.lookup? (operandSlot i true) = some (.i32 (Int32.ofNat (start argv r i))) /\
    env.lookup? (operandSlot i false) = some (.i32 (Int32.ofNat (width r d i)))

def Projected (p : Program) (c : Command) (argv : View) (r : Result) (s : Stmt) (env : EvalEnv) :=
  exists a body inner, Silent.Pad.plug body a = s /\ Slots c argv r inner /\
    forall b cs v rest, Runs p b inner cs (.returned v) rest ->
      Runs p (a.plug b) env cs (.returned v) rest

-- A single symbolic case covers every length above the declared arity.
def lengths (c : Command) : List (Option Nat) :=
  ((List.range (c.operands.length+1)).filter (fun n => c.minimum <= n)).map some ++
  (if c.unlimited then [none] else [])

def Represents (c : Command) (n : Nat) : Option Nat -> Prop
  | some m => m = n
  | none => c.operands.length < n

variable {p : Program} {c : Command} {argv : View} {r : Result}
  {k : Option Nat} {env : EvalEnv} {s : Stmt} {a : Silent.Pad}

theorem total {n : Nat} (lo : c.minimum <= n)
    (hi : c.unlimited = true \/ n <= c.operands.length) :
    exists k, Membership.mem (lengths c) k /\ Represents c n k := by
  by_cases h : n <= c.operands.length
  . exact .intro (some n) (.intro (by simp [lengths,lo,Nat.lt_succ_of_le h]) rfl)
  exact .intro none (.intro (by simp [lengths,hi.resolve_right h]) (Nat.lt_of_not_le h))

def lengthTerm (c : Command) : Option Nat -> Term
  | some m => .lit (.i32 (Int32.ofNat m))
  | none => .param "n" (Int32.ofNat (c.operands.length+1)) 0

def base (c : Command) (k : Option Nat) : Cells :=
  ("cli_index", .param "cursor" 1 0) :: ("cli_left",lengthTerm c k) ::
  ("cli_invalid",.lit (.bool false)) ::
  ((options c).filter (fun d => Command.isDisplay d.long)).map (fun d => (d.slot,.lit (.i32 0)))

def world (argv : View) (r : Result) (env : EvalEnv) : World :=
  {base := env, ints := fun _ => 0, longs := fun _ => 0, bits := fun _ => false, segment := [],
   params := fun x => if x = "n" then Int32.ofNat r.operands.length else firstOperand argv r}

theorem lower (ok : Represents c r.operands.length none) (small : r.operands.length < 2^31) :
    Int32.ofNat (c.operands.length+1) <= Int32.ofNat r.operands.length := by
  unfold Represents at ok
  rw [Int32.le_iff_toInt_le, Int32.toInt_ofNat_of_lt (by omega), Int32.toInt_ofNat_of_lt small]
  omega

theorem cursor (size : fits argv) (r : Result) : 1 <= firstOperand argv r := by
  unfold fits at size
  rw [Int32.le_iff_toInt_le,firstOperand,Int32.toInt_ofNat_of_lt (by omega)]
  change (1 : Int) <= _
  omega

theorem assume (size : fits argv) (small : r.operands.length < 2^31)
    (f : Frame (options c) (firstOperand argv r) (Int32.ofNat r.operands.length) env)
    (ok : Represents c r.operands.length k) : Assumes (base c k) (world argv r env) := by
  intro row hit
  cases hit with
  | head => simpa [Term.val,world,parameter,cursor size] using f.index
  | tail _ more =>
    cases more with
    | head =>
      cases k with
      | some n => cases (show n = _ from ok); exact f.left
      | none => simpa [-Int32.ofNat_add,lengthTerm,Term.val,world,parameter,lower ok small] using f.left
    | tail _ rest =>
      cases rest with
      | head => exact f.invalid
      | tail _ displays =>
        let .intro d (.intro h eq) := List.mem_map.mp displays
        subst row
        have active := List.mem_filter.mp h
        exact f.display _ active.1 active.2

def offset (k : Option Nat) (i : Nat) : Term :=
  if i < k.getD (i+1) then .param "cursor" 1 (0 - Int32.ofNat i) else .lit (.i32 0)

def span (c : Command) (k : Option Nat) (d : Operand) (i : Nat) : Term :=
  if i < k.getD (i+1) then
    if d.arity.variadic then
      match k with
      | some m => .lit (.i32 (Int32.ofNat m - Int32.ofNat i))
      | none => .param "n" (Int32.ofNat (c.operands.length+1)) (Int32.ofNat i)
    else .lit (.i32 1)
  else .lit (.i32 0)

theorem values (size : fits argv) (small : r.operands.length < 2^31)
    (ok : Represents c r.operands.length k) (d : Operand) (i : Nat) (pos : i < c.operands.length) :
    (offset k i).val (world argv r env) = .i32 (Int32.ofNat (start argv r i)) /\
    (span c k d i).val (world argv r env) = .i32 (Int32.ofNat (width r d i)) := by
  have iff : i < k.getD (i+1) <-> i < r.operands.length := by
    cases k with
    | none => simp [Nat.lt_trans pos (show c.operands.length < _ from ok)]
    | some n => simp [show n = r.operands.length from ok]
  unfold offset span start width
  simp only [iff]
  split
  . rename_i h
    constructor
    . simp [Term.val,world,parameter,cursor size,Int32.sub_neg]
      simp [firstOperand]
    split
    . have sub : Int32.ofNat r.operands.length - Int32.ofNat i =
          Int32.ofNat (r.operands.length - i) := by
        have eq := Int32.ofNat_add (r.operands.length - i) i
        rw [Nat.sub_add_cancel (Nat.le_of_lt h)] at eq
        rw [eq,Int32.add_sub_cancel]
      cases k with
      | none => simp [-Int32.ofNat_add,Term.val,world,parameter,lower ok small,sub]
      | some n => simp [Term.val,show n = r.operands.length from ok,sub]
    rfl
  exact .intro rfl rfl

def Matched (c : Command) (k : Option Nat) (g : Cells) (row : Prod Operand Nat) :=
  get g (operandSlot row.2 true) = some (offset k row.2) /\
  get g (operandSlot row.2 false) = some (span c k row.1 row.2)

def matchSlot (c : Command) (k : Option Nat) (g : Cells) (row : Prod Operand Nat) :
    Except String (PLift (Matched c k g row)) := do
  if ok : get g (operandSlot row.2 true) = some (offset k row.2) /\
      get g (operandSlot row.2 false) = some (span c k row.1 row.2) then return .up ok
  throw s!"wrong slice for operand '{row.1.name}'"

def Branch (p : Program) (c : Command) (a : Silent.Pad) (k : Option Nat) :=
  forall argv r env, fits argv -> r.operands.length < 2^31 ->
    Frame (options c) (firstOperand argv r) (Int32.ofNat r.operands.length) env ->
    Represents c r.operands.length k ->
    exists inner, Slots c argv r inner /\ forall b cs v rest,
      Runs p b inner cs (.returned v) rest -> Runs p (a.plug b) env cs (.returned v) rest

def branch (p : Program) (c : Command) (a : Silent.Pad) (k : Option Nat) :
    Except String (PLift (Branch p c a k)) := do
  let replay <- Silent.replay p (base c k) [] a
  let .up all <- checkAll (matchSlot c k replay.out) c.operands.zipIdx
  return .up (by
    intro argv r env size small f ok
    let w := world argv r env
    refine .intro (Symbolic.frame w replay.out) (.intro ?_ ?_)
    . intro d i hit
      have found := all _ hit
      have eq := values (env := env) size small ok d i (List.mem_zipIdx' hit).1
      rw [get_eq,get_eq,found.1,found.2]
      simp only [Option.map_some,Option.or, w,eq.1,eq.2]
      exact .intro trivial trivial
    intro b cs v rest run
    exact replay.continue w (assume size small f ok) run)

def Ready (p : Program) (c : Command) (s : Stmt) :=
  forall argv r env, fits argv -> r.operands.length < 2^31 ->
    Frame (options c) (firstOperand argv r) (Int32.ofNat r.operands.length) env ->
    c.minimum <= r.operands.length ->
    (c.unlimited = true \/ r.operands.length <= c.operands.length) ->
    Projected p c argv r s env

def depth (c : Command) :=
  ((options c).filter (fun d => Command.isDisplay d.long)).length + 1 +
  (if c.minimum = 0 then 0 else 1) + (if c.unlimited then 0 else 1) + 3*c.operands.length

def check (p : Program) (c : Command) (s : Stmt) : Except String (PLift (Ready p c s)) := do
  let some (a,body) := Silent.take (depth c) s | throw "missing operand initialization"
  if eq : a.plug body = s then
    let .up branches <- checkAll (branch p c a) (lengths c)
    return .up (by
      intro argv r env size small f lo hi
      let .intro k (.intro hit ok) := total lo hi
      let .intro inner h := branches k hit argv r env size small f ok
      exact .intro a (.intro body (.intro inner (.intro eq h))))
  throw "incorrect operand continuation"

theorem reached {args : List Arg} {off : Nat} {ws : Values} {pos : Int64}
    (ok : Ready p c s) (l : Layout (options c)) (size : Sized argv)
    (start : Remaining argv off args) (parse : Parsed (options c) args [] r)
    (track : Tracks argv blank r.hits ws) (terminal : c.children = [])
    (done : Exit.finish c r = none) (caller : EvalEnv) :
    Projected p c argv r s (state (options c) caller
      (finished (argv.words.length - r.operands.length) r.operands.length pos) ws) := by
  have bound := size.1
  unfold fits at bound
  let .intro taken (.intro eq _) := parse.accounting
  have count := start.count
  have len := congrArg List.length eq
  rw [List.length_append] at len
  cases Exit.accepted terminal parse done with
  | leaf _ _ ordinary lo hi =>
    exact ok argv r _ size.1 (by omega) (frameFrom l track ordinary caller pos) lo hi

/-- An in-slice offset identifies the same word in the original argv
and the selected suffix. Both the one-based index and span fit signed i32. -/
theorem Slots.read {cmd : Command} {path : List String} {d : Operand} {i j : Nat}
    (h : Slots c argv r env) (size : fits argv)
    (inv : Invocation cmd argv.words (path,r)) (decl : List.Mem (d,i) c.operands.zipIdx)
    (offset : j < width r d i) :
    exists x n word, env.lookup? (operandSlot i true) = some (.i32 x) /\
      env.lookup? (operandSlot i false) = some (.i32 n) /\
      x.toInt = (start argv r i : Int) /\ n.toInt = (width r d i : Int) /\
      1 <= x.toInt /\ x.toInt.toNat + j <= argv.words.length /\
      argv.words[x.toInt.toNat - 1 + j]? = some word /\ r.operands[i+j]? = some word := by
  let .intro _ (.intro taken (.intro _ (.intro split _))) := inv.accounting
  let used := path.map (fun name => name.toUTF8.data.toList) ++ taken
  change argv.words = used ++ r.operands at split
  have len := congrArg List.length split
  rw [List.length_append] at len
  have bound : i + j < r.operands.length /\ width r d i <= r.operands.length := by
    by_cases h : i < r.operands.length
    . cases v : d.arity.variadic <;> simp [width,h,v] at offset |- <;> omega
    simp [width,h] at offset
  have eq : start argv r i = used.length + 1 + i := by
    rw [start, ite_eq_left (by omega)]
    omega
  unfold fits at size
  have vals := h _ _ decl
  refine .intro _ (.intro _ (.intro r.operands[i+j] (.intro vals.1 (.intro vals.2 ?_))))
  rw [Int32.toInt_ofNat_of_lt (by omega),Int32.toInt_ofNat_of_lt (by omega),
    Int.toNat_natCast,eq]
  refine .intro rfl (.intro rfl (.intro (by omega) (.intro (by omega) (.intro ?_ ?_))))
  . rw [split,List.getElem?_append_right (by omega),
      show used.length+1+i-1+j-used.length = i+j by omega, List.getElem?_eq_getElem bound.1]
  exact List.getElem?_eq_getElem bound.1

end Gnosis.Verifier.Cli.OptionCode.Projection
