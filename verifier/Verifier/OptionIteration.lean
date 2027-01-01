import Verifier.OptionAction
import Verifier.CliHandoff

/-! The real option loop, including the call of the separately checked
controller. One successful iteration preserves all unrelated locals. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View entry)

def invoke (opts : Options) (controller : Stmt) : Stmt :=
  .invoke Language.Cli.target (.var "cli_event") (.var "cli_ahead") "cli_action" controller (react opts)

def step (opts : Options) (keys : Keys) (controller : Stmt) : Stmt :=
  .ite (.unary .i32EqZero (.var "cli_left")) stop
    (.local "cli_event" .i64 (.i64Lit 0)
      (.local "cli_ahead" .i64 (.i64Lit 0)
        (.local "cli_key" .i64 (.i64Lit 0)
          (.seq aheadTest (.seq (dispatch opts keys) (invoke opts controller))))))

def loop (opts : Options) (keys : Keys) (controller : Stmt) : Stmt :=
  .whileDo (.var "cli_active") (step opts keys controller) skip

variable {li ls lb lp : String} {p : Program} {argv : View} {base : EvalEnv}
  {opts : Options} {c : Cursor} {vs : Values} {rest : Calls}
  {item : Symbol} {k : Nat} {pending : List Symbol} {tail : List Arg}

private theorem picked (l : Layout opts) (v : Verified li ls lb lp) {key : Int64} {a : Ahead}
    (choice : Key opts item key) (valid : Not (policy item.1 a = .reject)) :
    let d := Decision.mk item.1 a key
    let regs := fun x w => registers (state opts base x w) (forecast a) (number item.1,key)
    Runs p (invoke opts v.lib.body) (regs c vs) rest
      (.continued (regs (c.next d.action) (remember item c vs))) rest := by
  let d := Decision.mk item.1 a key
  exact Runs.invoke (r := .continued (marked opts base d (c.next d.action) (remember item c vs)))
    (.var (v := .i64 (number item.1)) rfl) (.var (v := .i64 (forecast a)) rfl)
    (v.guarantee item.1 a p rest).2.1 (reactRuns l choice valid)

def atWord (off n k : Nat) : Cursor :=
  .mk (Int32.ofNat (off+1)) (Int32.ofNat n) (Int64.ofNat (k+1)) true

private theorem isLive (n : Nat) (small : n + 1 < 2^31) :
    (Int32.ofNat (n+1) == 0) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  rw [<- Int32.toInt_inj, Int32.toInt_ofNat_of_lt small, Int32.toInt_zero] at h
  omega

private theorem followed {x y z : Stmt} {g finish : EvalEnv} {cs : Calls}
    (first : Runs p (.seq x y) base cs (.continued g) rest)
    (last : Runs p z g rest (.continued finish) rest) :
    Runs p (.seq x (.seq y z)) base cs (.continued finish) rest := by
  let .intro mid (.intro left right) := Flow.seq.mp first
  exact Flow.seq.mpr (.intro mid (.intro left (Flow.seq.mpr
    (.intro (.continued g, rest) (.intro right last)))))

theorem iteration (l : Layout opts) (v : Verified li ls lb lp) (keys : Keys) (off : Nat)
    (small : tail.length+1 < 2^31) (room : k+2 < 2^63)
    (current : (classify opts (entry argv (Int32.ofNat (off+1)).toInt)).drop k = item :: pending)
    (valid : Not (policy item.1 (look pending tail) = .reject)) :
    let cursor := atWord off (tail.length+1) k
    let action := policy item.1 (look pending tail)
    Path p argv (step opts keys v.lib.body) (state opts base cursor vs)
      (state opts base (cursor.next action) (remember item cursor vs)) := by
  let cursor := atWord off (tail.length+1) k
  let a := look pending tail
  let afterStep := cursor.next (policy item.1 a)
  let updated := remember item cursor vs
  have before := leftAt (c := cursor) (base := base) (vs := vs) l
  let .intro key (.intro good path) := classified (p := p) l.table keys
    (indexAt (c := cursor) (base := base) (vs := vs) l) (posAt l) before small room current
  let .intro reads (.intro legal run) := path
  refine .intro reads (.intro legal ?_)
  intro rest
  let endState := state opts base afterStep updated
  let out1 := endState.bind "cli_event" (.i64 (number item.1))
  let out2 := out1.bind "cli_ahead" (.i64 (forecast a))
  let out3 := out2.bind "cli_key" (.i64 key)
  refine Runs.branch (.eq32 (.var before) (isLive _ small)) ?_
  refine Runs.slot (r := .continued out1) "cli_event" .i64 rfl ?_
  refine Runs.slot (r := .continued out2) "cli_ahead" .i64 rfl ?_
  refine Runs.slot (r := .continued out3) "cli_key" .i64 rfl ?_
  exact followed (run rest) (picked (p := p) (base := base) (c := cursor)
    (vs := vs) (rest := rest) l v good valid)

def finished (off n : Nat) (pos : Int64) : Cursor :=
  .mk (Int32.ofNat (off+1)) (Int32.ofNat n) pos false

theorem exit (l : Layout opts) (keys : Keys) (controller : Stmt) (h : c.active = false) :
    Path p argv (loop opts keys controller) (state opts base c vs) (state opts base c vs) := by
  have active := activeAt (c := c) (base := base) (vs := vs) l
  rw [h] at active
  exact .silent (fun _ => Iterates.runs (.done (.var active)))

theorem again {next last : EvalEnv} {keys : Keys} {controller : Stmt} (l : Layout opts)
    (h : c.active = true)
    (one : Path p argv (step opts keys controller) (state opts base c vs) next)
    (many : Path p argv (loop opts keys controller) next last) :
    Path p argv (loop opts keys controller) (state opts base c vs) last := by
  let .intro xs (.intro valid run) := one
  let .intro ys (.intro legal more) := many
  have active := activeAt (c := c) (base := base) (vs := vs) l
  rw [h] at active
  refine .intro (xs ++ ys) (.intro (appendChecks valid legal) ?_)
  intro rest
  rw [List.append_assoc]
  exact Iterates.runs (.step (.var active) (run _) (more _))

theorem empty (l : Layout opts) (off : Nat) (keys : Keys) (controller : Stmt) :
    Path p argv (loop opts keys controller) (state opts base (atWord off 0 0) vs)
      (state opts base (finished off 0 1) vs) := by
  have before := leftAt (c := atWord off 0 0) (base := base) (vs := vs) l
  apply again l rfl _ (exit l keys controller rfl)
  apply Path.silent
  exact fun _ => .branch (.eq32 (.var before) (flag := true) rfl)
    (.assign .bool (slotsPut l (by decide) rfl))

theorem refused (l : Layout opts) (v : Verified li ls lb lp) (keys : Keys) (off : Nat)
    (small : tail.length+1 < 2^31) (room : k+2 < 2^63)
    (current : (classify opts (entry argv (Int32.ofNat (off+1)).toInt)).drop k = item :: pending)
    (bad : policy item.1 (look pending tail) = .reject) :
    let c := atWord off (tail.length+1) k
    exists key, Key opts item key /\
      Path p argv (loop opts keys v.lib.body) (state opts base c vs)
        (failed opts base c vs key (look pending tail)) := by
  let cursor := atWord off (tail.length+1) k
  let a := look pending tail
  have before := leftAt (c := cursor) (base := base) (vs := vs) l
  let .intro key (.intro good path) := classified (p := p) l.table keys
    (indexAt (c := cursor) (base := base) (vs := vs) l) (posAt l) before small room current
  let endState := failed opts base cursor vs key a
  let d := Decision.mk item.1 a key
  have inactive : endState.lookup? "cli_active" = some (.bool false) := by
    unfold endState failed
    rw [slotsGet l (by decide)]
    rfl
  refine .intro key (.intro good (again l rfl ?_ (.silent (fun _ =>
    Iterates.runs (.done (.var inactive))))))
  let .intro reads (.intro legal run) := path
  refine .intro reads (.intro legal ?_)
  intro rest
  let out1 := endState.bind "cli_event" (.i64 (number item.1))
  let out2 := out1.bind "cli_ahead" (.i64 (forecast a))
  let out3 := out2.bind "cli_key" (.i64 key)
  refine Runs.branch (.eq32 (.var before) (isLive _ small)) ?_
  refine Runs.slot (r := .continued out1) "cli_event" .i64 rfl ?_
  refine Runs.slot (r := .continued out2) "cli_ahead" .i64 rfl ?_
  refine Runs.slot (r := .continued out3) "cli_key" .i64 rfl ?_
  refine followed (run rest) ?_
  exact Runs.invoke (r := .continued (decorate d endState))
    (.var (v := .i64 (number item.1)) rfl) (.var (v := .i64 (forecast a)) rfl)
    (v.guarantee item.1 a p rest).2.1 (rejectRuns (q := d) l bad)

end Gnosis.Verifier.Cli.OptionCode
