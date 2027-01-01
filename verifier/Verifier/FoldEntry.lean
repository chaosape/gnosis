import Verifier.FoldLoop

namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli (Result firstOperand Invocation)
open Gnosis.Verifier.Cli.OptionCode (Linked Sized options ParsedExit)
open Gnosis.Verifier.Cli.OptionCode.Paths (parameterAt flags base assumptions keys realized)
open Symbolic (Term World Keys Summary Every Chain)

def carrier (inv : Invariant) (k : Policy) (body : Stmt) (active : Keys) (many err : Bool) : Summary :=
  .mk (.whileDo (.var inv.loop) body (.discard .unit))
    (cells inv k active many (.mk cursor (count many) true false (fun _ => .lit (.i64 0))))
    (cells inv k active many (.mk (.stopped 0) (.stopped 1) false err .prior)) [] []

def outside (k : Policy) : Symbolic.Trace :=
  [Symbolic.Resource.allocate k.channel.capacity 1, .block, Symbolic.Resource.free]

def exitCode (err : Bool) : Int32 := if err then 1 else 0

def Boundary (p : Program) (cmd : Cli.Command) (tail : Stmt) (inv : Invariant) (k : Policy)
    (body : Stmt) (active : Keys) (many err : Bool) :=
  Symbolic.Returns p (base (options cmd) (count many) active)
    (carrier inv k body active many err) tail (outside k) (exitCode err)

def Each (p : Program) (cmd : Cli.Command) (tail : Stmt) (inv : Invariant) (s : Spec) (a : Strategy)
    (k : Policy) (body : Stmt) :=
  Every (Symbolic.subsets (keys (options cmd))) fun active =>
  Every [false,true] fun many =>
    EveryEdge p inv s a k body active many /\
    Every [false,true] (Boundary p cmd tail inv k body active many)

def checkEach (p : Program) (cmd : Cli.Command) (tail : Stmt) (inv : Invariant) (s : Spec) (a : Strategy)
    (k : Policy) (body : Stmt) : Except String (PLift (Each p cmd tail inv s a k body)) :=
  Symbolic.checkAll (fun active =>
    Symbolic.checkAll (fun many => do
      let .up edges <- checkEdges p inv s a k body active many
      let .up out <- Symbolic.checkAll (q := Boundary p cmd tail inv k body active many)
        (fun err => Symbolic.check p (base (options cmd) (count many) active)
          (carrier inv k body active many err) tail (outside k) (exitCode err) 512) [false,true]
      return .up (.intro edges out)) [false,true]) (Symbolic.subsets (keys (options cmd)))

def indexAt (argv : View) (r : Result) := argv.words.length - r.operands.length + 1

def entryCalls (k : Policy) (cs : Calls) : Calls :=
  Statement.Buffers.request (Int64.ofNat k.channel.capacity) 1 :: (cs ++ [Statement.Buffers.release 1])

def schedule (s : Spec) (k : Policy) (cmd : Cli.Command) (argv : View) (r : Result)
    (fin : Symbolic.Replies) (vs : List (Visit k)) :=
  run s k (flags (options cmd) r) (decide (1 < r.operands.length)) fin
    (initial (indexAt argv r) r.operands.length) vs

def target (s : Spec) (k : Policy) (cmd : Cli.Command) (argv : View) (r : Result)
    (fin : Symbolic.Replies) (vs : List (Visit k)) : EntryCase :=
  let pair := schedule s k cmd argv r fin vs
  .mk argv (entryCalls k pair.1) (exitCode pair.2.error)

variable {k : Policy} {s : Spec} {a : Strategy} {rows : Table} {p : Program}
  {inv : Invariant} {body : Stmt} {active : Keys} {many : Bool}
  {lib : Cli.Library} {cmd : Cli.Command} {argv : View} {r : Result} {path : List String}

theorem bounds (size : Sized argv) (ok : Invocation cmd argv.words (path,r)) :
    indexAt argv r + r.operands.length = argv.words.length + 1 /\
    argv.words.length + 1 < 2^31 := by
  let .intro _ (.intro _ (.intro _ (.intro eq _))) := ok.accounting
  refine .intro ?_ size.1
  unfold indexAt
  rw [eq, List.length_append]
  omega

theorem entry (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    (safe : s.names.safe) (steps : validates s a rows = true)
    (labelOK : inv.echo.out = k.print.out /\ inv.echo.gap = k.print.space)
    (shape : Guarded inv) {e : Linked lib p p.entry cmd}
    (checked : Each p cmd e.tail inv s a k body)
    (size : Sized argv) (ok : Invocation cmd argv.words (path,r)) (parsed : ParsedExit e argv path r)
    (nonempty : 0 < r.operands.length) (fin : Symbolic.Replies) (vs : List (Visit k)) (matchArgs : matchesArgs vs r.operands) :
    EntryCase.Realized p (target s k cmd argv r fin vs) := by
  let first := indexAt argv r
  let n := r.operands.length
  let m := decide (1 < n)
  let on := flags (options cmd) r
  let start := initial first n
  let pair := schedule s k cmd argv r fin vs
  let .intro len limit := bounds size ok
  have total : first + n = argv.words.length + 1 := len
  have positiveN : 0 < n := nonempty
  have room : n < 2^31 := by omega
  have length : vs.length = n := by simpa [n] using congrArg List.length matchArgs.1
  have pos : 1 <= first := Nat.le_add_left _ _
  have live : At vs m first start := by
    refine .mk pos (by omega) rfl length.symm ?_
    simp [start, initial, length, positiveN]
  let .intro trail done :=
    chain (s := s) (active := on) fin matchArgs.2 live
  let .intro edges ends := checked on (Symbolic.exhaustive _ _) m (boolean m)
  let .intro offset (.intro vals (.intro reads (.intro reached _))) := parsed.reached
  let env := Gnosis.Verifier.Cli.OptionCode.finishAt (options cmd) e.name argv r offset vals
  let w : World := {
    base := env, ints := vals, params := parameterAt argv r,
    longs := pair.2.sums, bits := fun _ => false, segment := pair.1, prior := pair.2.sums,
    stopped := fun i => if i = 0 then pair.2.cursor else Int32.ofNat pair.2.remaining}
  have countOK (u : World) :
      (count m).val {u with params := parameterAt argv r} = .i32 (Int32.ofNat n) :=
    countEq n room positiveN _ rfl
  have pre : Symbolic.Assumes (base (options cmd) (count m) on) w :=
    assumptions (name := e.name) (pos := offset) e.layout reached.last parsed.ordinary w size _ countOK
  have post : (carrier inv k body on m pair.2.error).Valid p w := by
    refine .intro ?_ (by intro i b h; simp [carrier] at h)
    intro caller rest _
    let z := {w with base := caller}
    have left : cursor.val z = .i32 start.cursor := by
      have good : 1 <= firstOperand argv r := positive first (by omega) pos
      simpa [cursor,z,w,Term.val,parameterAt,Symbolic.parameter,good] using
        (show firstOperand argv r = start.cursor from rfl)
    have startEq := store_eq inv k on m z start
      (.mk cursor (count m) true false (fun _ => .lit (.i64 0)))
        left (countOK z) rfl rfl (fun _ => rfl)
    have endEq := store_eq inv k on m z pair.2
      (.mk (.stopped 0) (.stopped 1) false pair.2.error .prior)
      rfl rfl
      done.symm rfl (fun _ => rfl)
    have result := iterate safe steps labelOK shape edges caller rest trail done
    change Runs p _ (store inv k on m z.base start) _ (.continued (store inv k on m z.base pair.2)) rest at result
    rw [<- startEq, <- endEq] at result
    have same (g : Symbolic.Cells) : Symbolic.frame z g = Symbolic.extend w caller g := by
      unfold Symbolic.frame Symbolic.extend
      rw [List.map_congr_left (g := fun r => (r.1, r.2.val w)) (by
        intro x _
        cases x.2 <;> rfl)]
    rw [same, same] at result
    exact result
  have runBody := ends pair.2.error (boolean _) w pre post
  have eq : Symbolic.calls w (outside k) = entryCalls k pair.1 := rfl
  rw [eq] at runBody
  exact realized typed covered e.actual reached.valid (reached.resume _ _ _ runBody)

end Gnosis.Verifier.Stream.Scan.Fold
