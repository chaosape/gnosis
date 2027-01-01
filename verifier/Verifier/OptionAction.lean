import Verifier.OptionFrame

/-! Slot updates and the cursor part of the successful CLI loop.
Slot values are one-based indices into the immutable input view. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (OptionDecl)

def stop : Stmt := .assign "cli_active" (.boolLit false)
def inc : Stmt := .assign "cli_index" (.binary .i32Add (.var "cli_index") (.i32Lit 1))
def dec : Stmt := .assign "cli_left" (.binary .i32Sub (.var "cli_left") (.i32Lit 1))
def actionIs (n : Int32) := Expr.unary .i32EqZero (.binary .i32Sub (.var "cli_action") (.i32Lit n))

def advance : Stmt :=
  .ite (actionIs 5) (.assign "cli_pos" (.binary .i64Add (.var "cli_pos") (.i64Lit 1)))
    (.seq (.ite (actionIs 1) stop skip)
      (.seq (.ite (actionIs 3) (.seq inc dec) skip)
        (.seq inc (.seq dec (.assign "cli_pos" (.i64Lit 1))))))

def offset (d : OptionDecl) : Int32 := if d.required then 1 else 0

def save (d : OptionDecl) : Stmt :=
  .ite (.binary .i64Eq (.var "cli_key") (.i64Lit (Int64.ofNat d.number)))
    (.assign d.slot (.binary .i32Add (.var "cli_index") (.i32Lit (offset d)))) skip

def saveAll (opts : Options) := opts.foldr (fun d next => Stmt.seq (save d) next) advance

def react (opts : Options) : Stmt :=
  .ite (.unary .i32EqZero (.var "cli_action")) stop
    (.ite (actionIs 4)
      (.seq (.assign "cli_invalid" (.boolLit true))
        (.seq (.assign "cli_rejected" (.var "cli_key"))
          (.seq (.assign "cli_attached" (.binary .i64Eq (.var "cli_ahead") (.i64Lit 2))) stop)))
      (saveAll opts))

structure Decision where
  event : Event
  ahead : Ahead
  key : Int64

def Decision.action (d : Decision) := policy d.event d.ahead

def decorate (q : Decision) (g : EvalEnv) :=
  (registers g (forecast q.ahead) (number q.event,q.key)).bind "cli_action" (.i32 q.action.code)

def marked (opts : Options) (base : EvalEnv) (q : Decision) (c : Cursor) (vs : Values) :=
  decorate q (state opts base c vs)

variable {p : Program} {opts : Options} {base : EvalEnv} {vs : Values}
  {c : Cursor} {q : Decision} {rest : Calls} {d : OptionDecl}

theorem indexAt (l : Layout opts) :
    (state opts base c vs).lookup? "cli_index" = some (.i32 c.index) := by
  rw [state, slotsGet l (by decide)]
  rfl

theorem leftAt (l : Layout opts) :
    (state opts base c vs).lookup? "cli_left" = some (.i32 c.left) := by
  rw [state, slotsGet l (by decide)]
  rfl

theorem posAt (l : Layout opts) :
    (state opts base c vs).lookup? "cli_pos" = some (.i64 c.pos) := by
  rw [state, slotsGet l (by decide)]
  rfl

theorem activeAt (l : Layout opts) :
    (state opts base c vs).lookup? "cli_active" = some (.bool c.active) := by
  rw [state, slotsGet l (by decide)]
  rfl

private theorem put {x : String} {w : Value} {g h : EvalEnv}
    (ne : Not (x = "cli_action")) (ne' : Not (x = "cli_key"))
    (ev : Not (x = "cli_event")) (ah : Not (x = "cli_ahead"))
    (ok : g.assign x w = some h) :
    (decorate q g).assign x w = some (decorate q h) :=
  behind (Ne.symm ne) (behind (Ne.symm ne') (behind (Ne.symm ah) (behind (Ne.symm ev) ok)))

private theorem see {x : String} {w : Value} {g : EvalEnv}
    (ne : Not (x = "cli_action")) (ne' : Not (x = "cli_key"))
    (ev : Not (x = "cli_event")) (ah : Not (x = "cli_ahead"))
    (ok : g.lookup? x = some w) :
    (decorate q g).lookup? x = some w := by
  unfold decorate registers
  rw [underneath (Ne.symm ne), underneath (Ne.symm ne'), underneath (Ne.symm ah),
    underneath (Ne.symm ev), ok]

theorem stopped (l : Layout opts) :
    Runs p stop (marked opts base q c vs) rest
      (.continued (marked opts base q {c with active := false} vs)) rest :=
  .assign .bool (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl))

theorem increment (l : Layout opts) :
    Runs p inc (marked opts base q c vs) rest
      (.continued (marked opts base q {c with index := c.index+1} vs)) rest :=
  .assign (.add32 (.var (see (by decide) (by decide) (by decide) (by decide) (indexAt l))) .i32)
    (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl))

theorem decrement (l : Layout opts) :
    Runs p dec (marked opts base q c vs) rest
      (.continued (marked opts base q {c with left := c.left-1} vs)) rest :=
  .assign (.sub32 (.var (see (by decide) (by decide) (by decide) (by decide) (leftAt l))) .i32)
    (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl))

theorem moveRight (l : Layout opts) :
    Runs p (.assign "cli_pos" (.binary .i64Add (.var "cli_pos") (.i64Lit 1)))
      (marked opts base q c vs) rest
      (.continued (marked opts base q {c with pos := c.pos+1} vs)) rest :=
  .assign (.add64 (.var (see (by decide) (by decide) (by decide) (by decide) (posAt l))) .i64)
    (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl))

theorem reset (l : Layout opts) :
    Runs p (.assign "cli_pos" (.i64Lit 1)) (marked opts base q c vs) rest
      (.continued (marked opts base q {c with pos := 1} vs)) rest :=
  .assign .i64 (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl))

def commit (d : OptionDecl) (c : Cursor) (vs : Values) :=
  record vs d.long (c.index + offset d)

theorem saved (l : Layout opts) (has : List.Mem d opts) (hit : q.key = Int64.ofNat d.number) :
    Runs p (save d) (marked opts base q c vs) rest
      (.continued (marked opts base q c (commit d c vs))) rest := by
  have ne := l.fresh d has
  have free (x) (mem : Membership.mem reserved x) : Not (d.slot = x) := fun eq => ne (by rw [eq]; exact mem)
  have key : (marked opts base q c vs).lookup? "cli_key" = some (.i64 q.key) := rfl
  apply Runs.branch (.binary (op := .i64Eq) (.var key) (.i64 (y := Int64.ofNat d.number)) (v := .bool (q.key == Int64.ofNat d.number)) rfl)
  rw [ite_eq_left (beq_iff_eq.mpr hit)]
  exact .assign (.add32 (.var (see (by decide) (by decide) (by decide) (by decide) (indexAt l))) .i32)
    (put (free _ (by decide)) (free _ (by decide)) (free _ (by decide)) (free _ (by decide))
      (slotPut l has _))

theorem skipped (miss : Not (q.key = Int64.ofNat d.number)) :
    Runs p (save d) (marked opts base q c vs) rest
      (.continued (marked opts base q c vs)) rest := by
  have key : (marked opts base q c vs).lookup? "cli_key" = some (.i64 q.key) := rfl
  apply Runs.branch (.binary (op := .i64Eq) (.var key) (.i64 (y := Int64.ofNat d.number)) (v := .bool (q.key == Int64.ofNat d.number)) rfl)
  rw [ite_eq_right (fun h => miss (beq_iff_eq.mp h))]
  exact .discard .unit

variable {out : EvalEnv} {ds : Options}

theorem saveMiss (miss : forall x, List.Mem x ds -> Not (q.key = Int64.ofNat x.number))
    (last : Runs p advance (marked opts base q c vs) rest (.continued out) rest) :
    Runs p (saveAll ds) (marked opts base q c vs) rest (.continued out) rest := by
  induction ds with
  | nil => exact last
  | cons x xs ih => exact .seq (skipped (miss x (.head _))) (ih (fun y m => miss y (.tail _ m)))

theorem saveMatch (l : Layout opts) (ld : Layout ds) (within : forall x, List.Mem x ds -> List.Mem x opts)
    (has : List.Mem d ds) (hit : q.key = Int64.ofNat d.number)
    (last : Runs p advance (marked opts base q c (commit d c vs)) rest (.continued out) rest) :
    Runs p (saveAll ds) (marked opts base q c vs) rest (.continued out) rest := by
  have eq (x) (m : List.Mem x opts) (same : q.key = Int64.ofNat x.number) : d.number = x.number := by
    have h := congrArg Int64.toInt (hit.symm.trans same)
    rw [Int64.toInt_ofNat_of_lt (l.table.2 d (within d has)).2.2.2,
      Int64.toInt_ofNat_of_lt (l.table.2 x m).2.2.2] at h
    omega
  induction ds with
  | nil => cases has
  | cons x xs ih =>
    cases has with
    | head =>
      apply Runs.seq (saved l (within d (.head _)) hit)
      apply saveMiss _ last
      intro y m same
      have ne := (List.pairwise_cons.mp ld.separate).1 y m
      simp [distinct] at ne
      exact ne.2 (eq y (within y (.tail _ m)) same)
    | tail _ h =>
      have ne := (List.pairwise_cons.mp ld.separate).1 d h
      simp [distinct] at ne
      exact .seq (skipped (fun same => ne.2 (eq x (within x (.head _)) same).symm))
        (ih ld.tail (fun y m => within y (.tail _ m)) h)

def Cursor.bump (c : Cursor) := {c with index := c.index+1, left := c.left-1}

def Cursor.next (c : Cursor) : Action -> Cursor
  | .leave => {c with active := false}
  | .stop => {c.bump with active := false, pos := 1}
  | .takeOne => {c.bump with pos := 1}
  | .takeTwo => {c.bump.bump with pos := 1}
  | .continueCluster => {c with pos := c.pos+1}
  | .reject => c

private theorem act (q : Decision) (n : Int32) :
    Calculates (actionIs n) (marked opts base q c vs) rest (.bool (q.action.code - n == 0)) rest :=
  .eq32 (.sub32 (.var (v := .i32 q.action.code) rfl) .i32) rfl

private theorem moved (l : Layout opts) (q : Decision) (h : Action)
    (same : q.action = h) (leave : Not (h = .leave)) (reject : Not (h = .reject)) :
    Runs p advance (marked opts base q c vs) rest
      (.continued (marked opts base q (c.next h) vs)) rest := by
  have test (n) (g : Cursor) := act (opts := opts) (base := base) (c := g) (vs := vs) (rest := rest) q n
  simp only [same] at test
  unfold advance
  apply Runs.branch (test 5 c)
  cases h
  . contradiction
  . exact .seq (.branch (test 1 c) (stopped l))
      (.seq (.branch (test 3 {c with active := false}) (.discard .unit)) (.seq (increment l) (.seq (decrement l) (reset l))))
  . exact .seq (.branch (test 1 c) (.discard .unit))
      (.seq (.branch (test 3 c) (.discard .unit)) (.seq (increment l) (.seq (decrement l) (reset l))))
  . exact .seq (.branch (test 1 c) (.discard .unit))
      (.seq (.branch (test 3 c) (.seq (increment l) (decrement l)))
        (.seq (increment l) (.seq (decrement l) (reset l))))
  . contradiction
  . exact moveRight l

def remember (s : Symbol) (c : Cursor) (vs : Values) : Values :=
  match s.1 with
  | .flag => record vs s.2 c.index
  | .value => record vs s.2 (c.index+1)
  | _ => vs

theorem reactRuns {s : Symbol} {a : Ahead} {k : Int64} (l : Layout opts)
    (matchKey : Key opts s k) (success : Not (policy s.1 a = .reject)) :
    let q := Decision.mk s.1 a k
    Runs p (react opts) (marked opts base q c vs) rest
      (.continued (marked opts base q (c.next q.action) (remember s c vs))) rest := by
  let q := Decision.mk s.1 a k
  have get : (marked opts base q c vs).lookup? "cli_action" = some (.i32 q.action.code) := rfl
  dsimp only
  unfold react
  apply Runs.branch (.eq32 (.var get) rfl)
  by_cases leave : q.action = .leave
  . have zero : (q.action.code == 0) = true := by rw [leave]; rfl
    rw [ite_eq_left zero, show (Decision.mk s.1 a k).action = .leave from leave]
    have operand : s.1 = .operand := by
      change policy s.1 a = .leave at leave
      generalize s.1 = e at *
      cases e <;> cases a <;> first | rfl | contradiction
    have same : remember s c vs = vs := by rw [remember, operand]
    rw [same]
    exact stopped l
  have neq : Not ((q.action.code == 0) = true) := by
    cases h : q.action <;> first | decide | exact False.elim (leave h)
  rw [ite_eq_right neq]
  apply Runs.branch (act q 4)
  have valid : Not (q.action = .reject) := success
  have notFour : Not ((q.action.code - 4 == 0) = true) := by
    cases h : q.action <;> first | decide | exact False.elim (valid h)
  rw [ite_eq_right notFour]
  have last := moved (p := p) (base := base) (c := c) (rest := rest)
    (vs := remember s c vs) l q q.action rfl leave valid
  clear get neq notFour leave valid success
  unfold q at *
  cases matchKey with
  | option mem =>
    rename_i d
    have eq : remember (symbol (some d)) c vs = commit d c vs := by
      cases z : d.required <;> simp [remember, symbol, commit, offset, z]
    rw [eq] at last |-
    exact saveMatch l l (fun _ m => m) mem rfl last
  | operand | terminator | unknown =>
    apply saveMiss _ last
    intro x m eq
    have bounds := (l.table.2 x m).2.2
    change (0 : Int64) = Int64.ofNat x.number at eq
    rw [<- Int64.toInt_inj, Int64.toInt_zero, Int64.toInt_ofNat_of_lt bounds.2] at eq
    omega

def failed (opts : Options) (base : EvalEnv) (c : Cursor) (vs : Values) (key : Int64) (a : Ahead) :=
  slots opts (initialized base {c with active := false} true key (forecast a == 2)) vs

theorem rejectRuns (l : Layout opts) (bad : q.action = .reject) :
    Runs p (react opts) (marked opts base q c vs) rest
      (.continued (decorate q (failed opts base c vs q.key q.ahead))) rest := by
  let updated := fun key att => decorate q (slots opts (initialized base c true key att) vs)
  have get : (marked opts base q c vs).lookup? "cli_action" = some (.i32 q.action.code) := rfl
  unfold react
  apply Runs.branch (.eq32 (.var get) rfl)
  rw [ite_eq_right (show Not ((q.action.code == 0) = true) by rw [bad]; decide)]
  apply Runs.branch (act q 4)
  rw [ite_eq_left (show (q.action.code - 4 == 0) = true by rw [bad]; rfl)]
  have first : Runs p (.assign "cli_invalid" (.boolLit true)) (marked opts base q c vs) rest
      (.continued (updated 0 false)) rest :=
    .assign .bool (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl))
  have second : Runs p (.assign "cli_rejected" (.var "cli_key")) (updated 0 false) rest
      (.continued (updated q.key false)) rest :=
    .assign (.var (v := .i64 q.key) rfl)
      (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl))
  have third : Runs p (.assign "cli_attached" (.binary .i64Eq (.var "cli_ahead") (.i64Lit 2)))
      (updated q.key false) rest (.continued (updated q.key (forecast q.ahead == 2))) rest :=
    .assign (.binary (v := .bool (forecast q.ahead == 2))
      (.var (v := .i64 (forecast q.ahead)) rfl) .i64 rfl)
      (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl))
  exact .seq first (.seq second (.seq third (.assign .bool
    (put (by decide) (by decide) (by decide) (by decide) (slotsPut l (by decide) rfl)))))

end Gnosis.Verifier.Cli.OptionCode
