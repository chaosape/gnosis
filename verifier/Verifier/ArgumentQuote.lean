import Verifier.ArgumentEcho

/-! The diagnostic quotes at most 48 argv bytes. The first byte after
the limit distinguishes exact length from a truncated word. Read results
come from the immutable view. Every output may independently fail. -/
namespace Gnosis.Verifier.Stream.Quote
open Gnosis.Language
open Gnosis.Libraries.Arguments (View)
open Statement.Argv (read value)
open Symbolic (World Replies Term)

def send (e : Expr) := Expr.stream .putByte [.i32Lit 2,e]
def offer (x : Int64) (err : Bool) : StreamCall :=
  .mk .putByte [.i32 2,.i64 x] (.i32 (Echo.reply err))

def opening := Expr.binary .i32Add
  (.binary .i32Add (.i32Lit 0) (send (.i64Lit 32))) (send (.i64Lit 39))
def dot := send (.i64Lit 46)
def dots := Expr.binary .i32Add (.binary .i32Add (.binary .i32Add (.i32Lit 0) dot) dot) dot
def guard := Expr.unary .i64SgtZero (.var "cli_byte")
def replace := Stmt.discard (send (.i64Lit 63))
def emit := Stmt.ite (.unary .i64SltZero (.binary .i64Sub (.var "cli_byte") (.i64Lit 32))) replace
  (.ite (.unary .i64SgtZero (.binary .i64Sub (.var "cli_byte") (.i64Lit 126))) replace
    (.ite (.binary .i64Eq (.var "cli_byte") (.i64Lit 39)) replace
      (.discard (send (.var "cli_byte")))))

def body := Stmt.ite (.binary .i64Eq (.var "cli_offset") (.i64Lit 48))
  (.seq (.discard dots) (.assign "cli_byte" (.i64Lit 0)))
  (.seq emit (.seq
    (.assign "cli_offset" (.binary .i64Add (.var "cli_offset") (.i64Lit 1)))
    (.assign "cli_byte" (.stream .argByte [.var "cli_word", .var "cli_offset"]))))

def code := Stmt.local "cli_offset" .i64 (.i64Lit 0)
  (.local "cli_byte" .i64 (.stream .argByte [.var "cli_word", .i64Lit 0])
    (.seq (.discard opening) (.seq (.whileDo guard body (.discard .unit))
      (.seq (.discard (send (.i64Lit 39))) (.discard .unit)))))

def sanitize (b : Int64) :=
  if b - 32 < 0 then 63 else if 0 < b - 126 then 63 else if b == 39 then 63 else b

def part (argv : View) (i : Int32) (err : Replies) (k : Nat) : Nat -> Calls
  | 0 => if 0 < value argv i (Int64.ofNat k) then
      [offer 46 (err 50), offer 46 (err 51), offer 46 (err 52)] else []
  | n+1 =>
    let b := value argv i (Int64.ofNat k)
    if 0 < b then
      offer (sanitize b) (err (k+2)) :: read argv i (Int64.ofNat (k+1)) ::
        part argv i err (k+1) n
    else []

def calls (argv : View) (i : Int32) (err : Replies) :=
  read argv i 0 :: offer 32 (err 0) :: offer 39 (err 1) ::
    (part argv i err 0 48 ++ [offer 39 (err 53)])

def regs (g : EvalEnv) (k : Nat) (b : Int64) :=
  (g.bind "cli_offset" (.i64 (Int64.ofNat k))).bind "cli_byte" (.i64 b)

variable {p : Program} {g : EvalEnv} {rest : Calls} {i : Int32}

private theorem sent (x : Int64) (e : Bool) :
    Calculates (send (.i64Lit x)) g (offer x e :: rest) (.i32 (Echo.reply e)) rest :=
  .call (values := [.i32 2,.i64 x]) (.cons .i32 (.cons .i64 .nil)) rfl

private theorem emitRuns (k : Nat) (b : Int64) (err : Bool) :
    Runs p emit (regs g k b) (offer (sanitize b) err :: rest) (.continued (regs g k b)) rest := by
  have get : (regs g k b).lookup? "cli_byte" = some (.i64 b) := rfl
  unfold emit sanitize
  apply Runs.branch (.lt64 (.sub64 (.var get) .i64) rfl)
  by_cases lo : b - 32 < 0
  . rw [ite_eq_left (decide_eq_true lo), ite_eq_left lo]
    exact .discard (sent ..)
  rw [ite_eq_right (by simpa using lo : Not (decide (b - 32 < 0) = true)), ite_eq_right lo]
  apply Runs.branch (.gt64 (.sub64 (.var get) .i64) rfl)
  by_cases hi : 0 < b - 126
  . rw [ite_eq_left (decide_eq_true hi), ite_eq_left hi]
    exact .discard (sent ..)
  rw [ite_eq_right (by simpa using hi : Not (decide (0 < b - 126) = true)), ite_eq_right hi]
  apply Runs.branch (.binary (op := .i64Eq) (v := .bool (b == 39)) (.var get) (.i64 (y := 39)) rfl)
  cases h : b == 39
  . exact .discard (.call (values := [.i32 2,.i64 b]) (.cons .i32 (.cons (.var get) .nil)) rfl)
  . exact .discard (sent ..)

private theorem loop (argv : View) (err : Replies) (hit : g.lookup? "cli_word" = some (.i32 i))
    (n k : Nat) (limit : k+n = 48) :
    exists j b, Iterates p guard body (regs g k (value argv i (Int64.ofNat k)))
      (part argv i err k n ++ rest) (regs g j b) rest := by
  induction n generalizing k with
  | zero =>
    have eq : k = 48 := by omega
    subst k
    rw [part]
    let b := value argv i (Int64.ofNat 48)
    by_cases pos : 0 < b
    . rw [ite_eq_left pos]
      refine .intro 48 (.intro 0 (.step (.gt64 (.var (v := .i64 b) rfl) (decide_eq_true pos))
        (more := rest) ?_ (.done (.gt64 (y := 0) (.var rfl) rfl))))
      unfold body
      apply Runs.branch (b := true) (.binary (op := .i64Eq) (.var (v := .i64 48) rfl) (.i64 (y := 48)) rfl)
      exact .seq (.discard (.add32 (.add32 (.add32 .i32 (sent ..)) (sent ..)) (sent ..)))
        (.assign .i64 rfl)
    rw [ite_eq_right pos]
    exact .intro 48 (.intro b (.done (.gt64 (y := b) (.var rfl) (decide_eq_false pos))))
  | succ n ih =>
    let b := value argv i (Int64.ofNat k)
    rw [part]
    dsimp only
    by_cases pos : 0 < b
    . rw [ite_eq_left pos]
      let .intro j (.intro last run) := ih (k+1) (by omega)
      refine .intro j (.intro last (.step (.gt64 (y := b) (.var rfl) (decide_eq_true pos)) ?_ run))
      have ne : (Int64.ofNat k == 48) = false := by
        apply beq_eq_false_iff_ne.mpr
        unfold Ne
        rw [<- Int64.toInt_inj, Int64.toInt_ofNat_of_lt (by omega)]
        change Not ((k : Int) = 48)
        omega
      unfold body
      apply Runs.branch (.binary (op := .i64Eq) (v := .bool (Int64.ofNat k == 48)) (.var (v := .i64 (Int64.ofNat k)) rfl) (.i64 (y := 48)) rfl)
      rw [ne]
      have word : (regs g (k+1) b).lookup? "cli_word" = some (.i32 i) := by
        simpa [regs,EvalEnv.bind,EvalEnv.lookup?] using hit
      exact .seq (emitRuns k b _) (.seq (mid := regs g (k+1) b)
        (.assign (.add64 (.var (v := .i64 (Int64.ofNat k)) rfl) .i64) (by
          simp [regs, EvalEnv.assign, EvalEnv.assign.go, EvalEnv.bind, Int64.ofNat_add]))
        (.assign (.call (values := [.i32 i,.i64 (Int64.ofNat (k+1))])
          (.cons (.var word) (.cons (.var rfl) .nil)) rfl) rfl))
    rw [ite_eq_right pos]
    exact .intro k (.intro b (.done (.gt64 (y := b) (.var rfl) (decide_eq_false pos))))

def index := Term.param "cursor" 1 0
def summary (idx : Term) : Symbolic.Summary := .mk code [] [] [("cli_word",idx)] []

theorem valid (argv : View) (err : Replies) (w : World)
    {x : Term} (idx : x.val w = .i32 i) (seg : w.segment = calls argv i err) :
    (summary x).Valid p w := by
  refine .intro ?_ (by intro j d h; simp [summary] at h)
  intro tail rest ok
  have hit : tail.lookup? "cli_word" = some (.i32 i) := by rw [<- idx]; exact ok _ (.head _)
  have word : (tail.bind "cli_offset" (.i64 0)).lookup? "cli_word" = some (.i32 i) := by
    simpa [EvalEnv.bind,EvalEnv.lookup?] using hit
  let .intro j (.intro b run) := loop (p := p) (rest := offer 39 (err 53) :: rest)
    argv err hit 48 0 rfl
  let last := regs tail j b
  rw [seg,calls,List.cons_append,List.cons_append,List.cons_append,List.append_assoc]
  exact Runs.slot (r := (EvalResult.continued last).leaveScope) "cli_offset" .i64 rfl
    (Runs.slot (r := .continued last) "cli_byte"
      (.call (values := [.i32 i,.i64 0]) (.cons (.var word) (.cons .i64 .nil)) rfl) rfl
      (.seq (.discard (.add32 (.add32 .i32 (sent ..)) (sent ..)))
        (.seq run.runs (.seq (.discard (sent ..)) (.discard .unit)))))

end Gnosis.Verifier.Stream.Quote
