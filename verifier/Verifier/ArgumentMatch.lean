import Language.ML
import Verifier.ArgumentEffects
import Verifier.EntryAgreement

/-! Correctness of the actual ML argEquals expansion. The index is a
literal or a variable unaffected by the temporary comparison flag. -/
namespace Gnosis.Verifier.Stream.Statement.Argv
open Gnosis.Language
open Gnosis.Libraries.Arguments (View entry)
open Gnosis.Language.ML (argAt argTest argTests matchArg)

def contents (argv : View) (i : Int32) := (entry argv i.toInt).map UInt8.toNat

def probes (argv : View) (i : Int32) (off : Nat) : Nat -> Calls
  | 0 => [read argv i (Int64.ofNat off)]
  | n+1 => read argv i (Int64.ofNat off) :: probes argv i (off+1) n

theorem probes_checked (argv : View) (i : Int32) (off n : Nat) :
    Checks argv (probes argv i off n) := by
  induction n generalizing off with
  | zero =>
    intro e hit
    exact .intro _ (.intro _ (List.mem_singleton.mp hit))
  | succ n ih =>
    intro e hit
    cases hit with
    | head => exact .intro _ (.intro _ rfl)
    | tail _ h => exact ih (off+1) e h

variable {argv : View} {i : Int32} {off : Nat} {env : EvalEnv} {key : String}
  {index : Expr} {p : Program} {cs rest : Calls}

theorem observed (argv : View) (i : Int32) (small : off < 2^63) :
    (value argv i (Int64.ofNat off)).toInt =
      match (contents argv i).drop off with
      | [] => -1
      | x :: _ => (x : Int) := by
  rw [value_int, Int64.toInt_ofNat_of_lt small]
  have lookup : Libraries.Arguments.get argv i.toInt off = (entry argv i.toInt)[off]? := by
    by_cases low : i.toInt < 1
    . simp [Libraries.Arguments.get, entry, low]
    have pos : Not ((off : Int) < 0) := by omega
    simp only [Libraries.Arguments.get, entry, low, pos, decide_false, Bool.or_self,
      Bool.false_eq_true, ite_false, Int.toNat_natCast]
    cases argv.words[i.toInt.toNat - 1]? <;> rfl
  unfold Libraries.Arguments.result contents
  rw [lookup, <- List.head?_drop, <- List.map_drop]
  cases (entry argv i.toInt).drop off <;> rfl

def Index (env : EvalEnv) (key : String) (e : Expr) (i : Int32) :=
  StreamOnly e /\ forall b cs, Calculates e (env.bind key (.bool b)) cs (.i32 i) cs

theorem literal : Index env key (.i32Lit i) i :=
  .intro trivial (fun _ _ => .i32)

theorem variableIndex {name : String} (fresh : Not (name = key))
    (hit : env.lookup? name = some (.i32 i)) : Index env key (.var name) i := by
  refine .intro trivial (fun _ _ => .var ?_)
  simpa [EvalEnv.lookup?, EvalEnv.bind, Ne.symm fresh] using hit

private theorem arg (idx : Index env key index i) (b : Bool) (argv : View) (off : Nat) :
    Calculates (argAt index off) (env.bind key (.bool b))
      (read argv i (Int64.ofNat off) :: cs) (.i64 (value argv i (Int64.ofNat off))) cs :=
  .call (.cons (idx.2 b _) (.cons .i64 .nil)) rfl

private theorem test {e : Expr} {b ok : Bool}
    (expr : Calculates e (env.bind key (.bool b)) cs (.bool ok) rest) :
    Stream.Runs p (argTest key e) (env.bind key (.bool b)) cs
      (.continued (env.bind key (.bool (b && ok)))) rest := by
  apply Stream.Runs.branch expr
  cases ok
  . simp only [Bool.and_false, Bool.false_eq_true, ite_false]
    exact .assign .bool (by simp [EvalEnv.assign, EvalEnv.bind, EvalEnv.assign.go])
  . simp only [Bool.and_true, ite_true]
    exact .discard .unit

private theorem cons (c : Char) (chars : List Char) (start : Nat) :
    argTests key index (c :: chars) start =
      .seq (argTest key (.binary .i64Eq (argAt index start) (.i64Lit (Int64.ofNat c.toNat))))
        (argTests key index chars (start+1)) := by
  simp only [argTests, List.zipIdx_cons, List.foldr_cons, List.length_cons,
    show start + (chars.length + 1) = start + 1 + chars.length by omega]

private theorem ending (argv : View) (i : Int32) (small : off < 2^63) :
    decide (value argv i (Int64.ofNat off) < 0) =
      decide ((contents argv i).drop off = []) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero, observed argv i small]
  cases (contents argv i).drop off <;> simp

private theorem nextByte (argv : View) (i : Int32) (c : Char) (chars : List Char)
    (small : off < 2^63) :
    ((value argv i (Int64.ofNat off) == Int64.ofNat c.toNat) &&
      decide ((contents argv i).drop (off+1) = chars.map Char.toNat)) =
      decide ((contents argv i).drop off = (c :: chars).map Char.toNat) := by
  have lt : c.toNat < 2^63 := by
    have : c.toNat < 2^32 := c.val.toNat_lt
    omega
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, beq_iff_eq, <- Int64.toInt_inj, Int64.toInt_ofNat_of_lt lt,
    observed argv i small, decide_eq_true_eq, decide_eq_true_eq, <- List.drop_drop]
  cases (contents argv i).drop off <;> simp
  intro _
  omega

private theorem tests (idx : Index env key index i) (argv : View) (chars : List Char)
    (b : Bool) (small : off + chars.length < 2^63) :
    Stream.Runs p (argTests key index chars off) (env.bind key (.bool b))
      (probes argv i off chars.length ++ rest)
      (.continued (env.bind key (.bool (b && decide
        ((contents argv i).drop off = chars.map Char.toNat))))) rest := by
  induction chars generalizing b off with
  | nil =>
    exact test (.lt64 (arg idx b argv off) (ending argv i small))
  | cons c chars ih =>
    rw [List.length_cons] at small
    rw [cons, <- nextByte argv i c chars (by omega), <- Bool.and_assoc]
    refine .seq (test (.binary (arg idx b argv off) .i64 rfl)) (ih _ (by omega))

private theorem scope (ok : StreamOnly index) (chars : List Char) (off : Nat) :
    Fragment false (argTests key index chars off) := by
  induction chars generalizing off with
  | nil => simp [argTests, argTest, argAt, Fragment, StreamOnly, StreamArgs, ok]
  | cons c chars ih =>
    rw [cons]
    exact .intro (by simp [argTest, argAt, Fragment, StreamOnly, StreamArgs, ok]) (ih _)

def equalWord (argv : View) (i : Int32) (chars : List Char) :=
  decide (contents argv i = chars.map Char.toNat)

/-- Both arms are arbitrary continuations in the path fragment. Only
the selected one must run. Its suffix need not consist of argByte calls. -/
theorem branch {yes no : Stmt} {z : EvalResult} (idx : Index env key index i)
    (chars : List Char) (small : chars.length < 2^63)
    (body : Stream.Runs p (if equalWord argv i chars then yes else no)
      (env.bind key (.bool (equalWord argv i chars))) cs z rest) :
    Stream.Runs p (matchArg key index chars yes no) env
      (probes argv i 0 chars.length ++ cs) z.leaveScope rest := by
  have readAll := tests (p := p) (rest := cs) idx argv chars true (off := 0) (by simpa using small)
  simp only [List.drop_zero, Bool.true_and] at readAll
  exact .slot key .bool rfl (.seq readAll (.branch
    (.var (by simp [EvalEnv.lookup?, EvalEnv.bind, equalWord])) body))

theorem matchScope {yes no : Stmt} {tail : Bool} (idx : StreamOnly index)
    (chars : List Char) (left : Fragment tail yes) (right : Fragment tail no) :
    Fragment tail (matchArg key index chars yes no) :=
  .intro trivial (.intro (scope idx _ _) (.intro trivial (.intro left right)))

/-- The linked statement consumes exactly one probe per literal
character and one end test before continuing with the selected branch. -/
theorem matchRuns {yes no : Stmt} {z : EvalResult} {tail : Bool}
    (idx : Index env key index i) (chars : List Char) (small : chars.length < 2^63)
    (left : Fragment tail yes) (right : Fragment tail no)
    (body : Runs argv .i32 (if equalWord argv i chars then yes else no)
      (env.bind key (.bool (equalWord argv i chars))) cs z rest) :
    Runs argv .i32 (matchArg key index chars yes no) env
      (probes argv i 0 chars.length ++ cs) z.leaveScope rest := by
  have selected : Fragment tail (if equalWord argv i chars then yes else no) := by
    split <;> assumption
  let .intro run (.intro used (.intro eq checked)) := exact.mp body
  let dummy : Program := {entry := "", functions := []}
  apply exact.mpr
  refine .intro ((Stream.Runs.statement (matchScope idx.1 chars left right) dummy ..).mp
    (branch idx chars small ((Stream.Runs.statement selected dummy ..).mpr run))) ?_
  refine .intro (probes argv i 0 chars.length ++ used)
    (.intro (by rw [eq, List.append_assoc]) ?_)
  intro e hit
  exact (List.mem_append.mp hit).elim (probes_checked argv i 0 chars.length e) (checked e)

/-- Compare the result with the selected word directly. An invalid index
has the same byte observations as an empty argument. -/
theorem compare (idx : Index env key index i) (argv : View) (chars : List Char)
    (small : chars.length < 2^63) (rest : Calls) (z : EvalResult) (suffix : Calls) :
    Runs argv .i32 (matchArg key index chars (.return (.i32Lit 1)) (.return (.i32Lit 0)))
      env (probes argv i 0 chars.length ++ rest) z suffix <->
    z = .returned (.i32 (if contents argv i = chars.map Char.toNat then 1 else 0)) /\
      suffix = rest := by
  let flag := equalWord argv i chars
  let answer : EvalResult := .returned (.i32 (if flag then 1 else 0))
  have scope (n : Int32) : Fragment true (.return (.i32Lit n)) := .intro trivial rfl
  have path : Runs argv .i32 (matchArg key index chars (.return (.i32Lit 1))
      (.return (.i32Lit 0))) env (probes argv i 0 chars.length ++ rest) answer rest := by
    apply matchRuns (z := answer) (tail := true) idx chars small (scope 1) (scope 0)
    apply exact.mpr
    refine .intro ?_ (.intro [] (.intro rfl (fun _ h => nomatch h)))
    let dummy : Program := {entry := "", functions := []}
    unfold answer flag
    split <;> exact (Stream.Runs.statement (scope _) dummy ..).mp
      (.ret .i32)
  have eq : answer = .returned (.i32 (if contents argv i = chars.map Char.toNat then 1 else 0)) := by
    simp [answer, flag, equalWord]
  rw [<- eq]
  constructor
  . intro h
    exact Statement.unique (exact.mp h).1 (exact.mp path).1
  . intro h; rw [h.1, h.2]; exact path

end Gnosis.Verifier.Stream.Statement.Argv
