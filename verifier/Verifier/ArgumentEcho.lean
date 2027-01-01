import Verifier.SymbolicStatement
import Verifier.ArgumentEffects

/-! A composable argument-output block. Individual byte offers can
fail independently. Failure of an earlier byte is never forgotten. -/
namespace Gnosis.Verifier.Stream.Echo
open Gnosis.Language
open Symbolic (Term Cells World)

structure Layout where
  index : String
  status : String
  offset : String
  byte : String
  out : Int32
  gap : UInt8
  fresh : [byte, offset, status, index].Nodup

def query (l : Layout) := Expr.stream .argByte [.var l.index, .var l.offset]
def guard (l : Layout) := Expr.unary .i64SgtZero (.var l.byte)
def send (l : Layout) (e : Expr) := Expr.stream .putByte [.i32Lit l.out, e]

def body (l : Layout) : Stmt :=
  .seq (.ite (.unary .i32LtZero (send l (.var l.byte))) (.assign l.status (.i32Lit (-1)))
      (.discard .unit))
    (.seq (.assign l.offset (.binary .i64Add (.var l.offset) (.i64Lit 1)))
      (.assign l.byte (query l)))

def code (l : Layout) : Stmt :=
  .local l.offset .i64 (.i64Lit 0)
    (.local l.byte .i64 (.stream .argByte [.var l.index,.i64Lit 0])
      (.seq (.assign l.status (.binary .i32Add (.var l.status)
          (send l (.i64Lit (Int64.ofNat l.gap.toNat)))))
        (.whileDo (guard l) (body l) (.discard .unit))))

def reply (bad : Bool) : Int32 := if bad then -1 else 0

def put (l : Layout) (b : UInt8) (bad : Bool) : StreamCall :=
  .mk .putByte [.i32 l.out, .i64 (Int64.ofNat b.toNat)] (.i32 (reply bad))

def current : List UInt8 -> Int64
  | [] => -1
  | b :: _ => Int64.ofNat b.toNat

def read (i : Int32) (k : Nat) (xs : List UInt8) :=
  Statement.Argv.call i (Int64.ofNat k) (current xs)

def offers (l : Layout) (i : Int32) (bad : Nat -> Bool) (k : Nat) : List UInt8 -> Calls
  | [] => []
  | b :: bs => put l b (bad k) :: read i (k+1) bs :: offers l i bad (k+1) bs

def calls (l : Layout) (i : Int32) (bs : List UInt8) (space : Bool) (bad : Nat -> Bool) :=
  read i 0 bs :: put l l.gap space :: offers l i bad 0 bs

def failed (bad : Nat -> Bool) (k : Nat) : List UInt8 -> Bool
  | [] => false
  | _ :: bs => bad k || failed bad (k+1) bs

def status (v : Int32) (err : Bool) : Int32 := if err then -1 else v

private def locals (l : Layout) (env : EvalEnv) (n : Nat) (b : Int64) (v : Int32) :=
  ((env.bind l.status (.i32 v)).bind l.offset (.i64 (Int64.ofNat n))).bind l.byte (.i64 b)

variable {p : Program} {l : Layout} {env : EvalEnv} {i : Int32} {rest : Calls}

private theorem getIndex (l : Layout) (hit : env.lookup? l.index = some (.i32 i))
    (k : Nat) (b : Int64) (v : Int32) :
    (locals l env k b v).lookup? l.index = some (.i32 i) := by
  have ns := l.fresh
  simp [List.nodup_cons] at ns
  simpa [locals, EvalEnv.lookup?, EvalEnv.bind, ns.1.2.2, ns.2.1.2, ns.2.2] using hit

private theorem setStatus (l : Layout) (env : EvalEnv) (k : Nat) (b : Int64) (v r : Int32) :
    (locals l env k b v).assign l.status (.i32 r) = some (locals l env k b r) := by
  have ns := l.fresh
  simp [List.nodup_cons] at ns
  simp [locals, EvalEnv.assign, EvalEnv.assign.go, EvalEnv.bind, ns.1.2.1, ns.2.1.1]

private theorem step (l : Layout) (hit : env.lookup? l.index = some (.i32 i)) (k : Nat)
    (b : UInt8) (bs : List UInt8) (v : Int32) (err : Bool) :
    Runs p (body l) (locals l env k (current (b :: bs)) v)
      (put l b err :: read i (k+1) bs :: rest)
      (.continued (locals l env (k+1) (current bs) (status v err))) rest := by
  have ns := l.fresh
  simp [List.nodup_cons] at ns
  let x := current (b :: bs)
  have pos (n : Nat) (r : Int32) :
      (locals l env n x r).lookup? l.offset = some (.i64 (Int64.ofNat n)) := by
    simp [locals, EvalEnv.bind, EvalEnv.lookup?, ns.1.1]
  have branch : Runs p (.ite (.unary .i32LtZero (send l (.var l.byte)))
        (.assign l.status (.i32Lit (-1))) (.discard .unit))
      (locals l env k x v) (put l b err :: read i (k+1) bs :: rest)
      (.continued (locals l env k x (status v err))) (read i (k+1) bs :: rest) := by
    apply Runs.branch (b := err) (more := read i (k+1) bs :: rest)
    . exact .lt32 (.call (values := [.i32 l.out,.i64 x]) (.cons .i32
        (.cons (.var (by simp [locals, EvalEnv.lookup?, EvalEnv.bind])) .nil)) rfl)
        (by cases err <;> rfl)
    cases err
    . exact .discard .unit
    . exact .assign .i32 (setStatus ..)
  refine .seq branch (.seq (mid := locals l env (k+1) x (status v err))
    (more := read i (k+1) bs :: rest) (.assign (.add64 (.var (pos ..)) .i64) ?_) ?_)
  . simp [locals, EvalEnv.bind, EvalEnv.assign, EvalEnv.assign.go, ns.1.1]
  exact .assign (.call (values := [.i32 i, .i64 (Int64.ofNat (k+1))])
    (.cons (.var (getIndex l hit ..)) (.cons (.var (pos ..)) .nil)) rfl)
    (by simp [locals, EvalEnv.bind, EvalEnv.assign, EvalEnv.assign.go])

private theorem loop (l : Layout) (hit : env.lookup? l.index = some (.i32 i))
    (k : Nat) (bs : List UInt8) (clean : Not (List.Mem 0 bs)) (v : Int32) (bad : Nat -> Bool) :
    Iterates p (guard l) (body l) (locals l env k (current bs) v)
      (offers l i bad k bs ++ rest)
      (locals l env (k+bs.length) (-1) (status v (failed bad k bs))) rest := by
  induction bs generalizing k v with
  | nil =>
    exact .done (.gt64 (y := -1) (.var (by simp [locals, EvalEnv.lookup?, EvalEnv.bind, current])) rfl)
  | cons b bs ih =>
    have nz : Not (b = 0) := by intro eq; subst b; exact clean (.head _)
    have pos : (0 : Int64) < Int64.ofNat b.toNat := by
      have n := b.toNat_lt
      have z : Not (b.toNat = 0) := fun h => nz (UInt8.toNat_inj.mp h)
      rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero, Int64.toInt_ofNat_of_lt (by omega)]
      omega
    have next := ih (k+1) (fun m => clean (.tail _ m)) (status v (bad k))
    have eq : status (status v (bad k)) (failed bad (k+1) bs) = status v (failed bad k (b::bs)) := by
      simp only [failed]; cases bad k <;> cases failed bad (k+1) bs <;> rfl
    rw [eq, show k + 1 + bs.length = k + (b :: bs).length by simp; omega] at next
    exact .step (.gt64 (.var (by simp [locals, EvalEnv.lookup?, EvalEnv.bind, current]))
      (decide_eq_true pos)) (step l hit k b bs v (bad k)) next

def block (l : Layout) (idx : Term) (v : Int32) (space err : Bool) : Symbolic.Block :=
  .mk (code l) [(l.status, .lit (.i32 v))]
    [(l.status, .lit (.i32 (status (v + reply space) err)))] [(l.index,idx)]

theorem valid (l : Layout) (idx : Term) (w : World) (eq : idx.val w = .i32 i)
    (bs : List UInt8) (clean : Not (List.Mem 0 bs)) (v : Int32) (space : Bool) (bad : Nat -> Bool) :
    (block l idx v space (failed bad 0 bs)).Valid p w (calls l i bs space bad) := by
  intro tail rest ok
  have ns := l.fresh
  simp [List.nodup_cons] at ns
  have hit : tail.lookup? l.index = some (.i32 i) := by rw [<- eq]; exact ok _ (.head _)
  let env := (tail.bind l.status (.i32 v)).bind l.offset (.i64 0)
  have get : env.lookup? l.index = some (.i32 i) := by
    simpa [env, EvalEnv.bind, EvalEnv.lookup?, ns.2.1.2, ns.2.2] using hit
  let mid := locals l tail 0 (current bs) v
  let more := offers l i bad 0 bs ++ rest
  let last := locals l tail (0+bs.length) (-1) (status (v + reply space) (failed bad 0 bs))
  have run := loop (p := p) (rest := rest) l hit 0 bs clean (v + reply space) bad
  have first : Calculates (.stream .argByte [.var l.index,.i64Lit 0]) env (calls l i bs space bad ++ rest) (.i64 (current bs))
      (put l l.gap space :: more) :=
    .call (values := [.i32 i, .i64 0]) (.cons (.var get)
      (.cons .i64 .nil)) rfl
  have step : Calculates (.binary .i32Add (.var l.status)
      (send l (.i64Lit (Int64.ofNat l.gap.toNat)))) mid (put l l.gap space :: more)
      (.i32 (v + reply space)) more :=
    .add32 (.var (by simp [mid, locals, EvalEnv.lookup?, EvalEnv.bind, ns.1.2.1, ns.2.1.1]))
      (.call (values := [.i32 l.out, .i64 (Int64.ofNat l.gap.toNat)])
        (.cons .i32 (.cons .i64 .nil)) rfl)
  exact Runs.slot (r := (EvalResult.continued last).leaveScope) l.offset
    .i64 rfl (Runs.slot (r := .continued last) l.byte first rfl
      (.seq (.assign step (setStatus ..)) run.runs))

end Gnosis.Verifier.Stream.Echo
