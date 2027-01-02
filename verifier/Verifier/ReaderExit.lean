import Verifier.ReaderEntry
import Verifier.ScanPaths

/-! Relate symbolic output requests to the application's declared path.
Check the actual instructions following the loop for all final counts. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream IR.Pattern
open Scan (Input Spec Reads)
open Gnosis.Verifier.Cli.OptionCode.Paths (parameterAt)

def argv : Gnosis.Libraries.Arguments.View := .mk [] (fun _ h => nomatch h)
def parsed : Gnosis.Verifier.Cli.Result := .mk [] []

abbrev Params := String -> Int32
def world (s : Spec) (xs : List UInt8) (cs : Calls) (params : Params := parameterAt argv parsed) :=
  {Scan.resultWorld s xs cs with params := params}

def encode (s : Spec) (t : Symbolic.Term) (params : Params := parameterAt argv parsed) : Except String
    {v : Value // forall i xs cs, value (words i (s.result xs) 0) v =
      Word.encode (t.val (world s xs cs params))} :=
  match t with
  | .lit w => .ok (.mk (.literal (Word.encode w)) (by intros; rfl))
  | .param key lo shift => .ok (.mk
      (.literal (.w32 (Symbolic.parameter (params key) lo - shift).toBitVec)) (by intros; rfl))
  | .long k =>
    .ok (.mk (.wide (if k = s.names.x then 2 else if k = s.names.y then 3 else 4) 0)
      (by
        intro i xs cs
        simp only [world,Scan.resultWorld,Symbolic.Term.val,Word.encode,value,addZero]
        split
        . rfl
        . split <;> rfl))
  | _ => .error "expected a literal, argument parameter or counter in the path"

def encodeArgs (s : Spec) (ts : List Symbolic.Term) (params : Params := parameterAt argv parsed) : Except String
    {vs : List Value // forall i xs cs, vs.map (value (words i (s.result xs) 0)) =
      (ts.map (Symbolic.Term.val (world s xs cs params))).map Word.encode} :=
  match ts with
  | [] => .ok (.mk [] (by intros; rfl))
  | t :: rest => do
    let .mk v h <- encode s t params
    let .mk vs more <- encodeArgs s rest params
    return .mk (v :: vs) (by intro i xs cs; simp only [List.map_cons,h i xs cs,more i xs cs])

def encodeTrace (s : Spec) (ts : Symbolic.Trace) (params : Params := parameterAt argv parsed) : Except String
    {qs : List Request // forall i xs cs, qs.map (Request.event (words i (s.result xs) 0)) =
      events (Symbolic.calls (world s xs cs params) ts)} :=
  match ts with
  | [] => .ok (.mk [] (by intros; rfl))
  | .call op args result :: rest => do
    let .mk vs ready <- encodeArgs s args params
    let .mk v ok <- encode s result params
    let .mk tail more <- encodeTrace s rest params
    return .mk (.mk op.signature.symbol vs v :: tail) (by
      intro i xs cs
      rw [List.map_cons,more i xs cs]
      simp only [Symbolic.calls,events,List.map_cons,event,Request.event,ready i xs cs,ok i xs cs])
  | _ => .error "unexpected block in direct service requests"

variable {site : Site} {s : Spec} {i : Input} {saved : Slots}
  {ir : String} {cs : Calls} {xs : List UInt8} {err : Bool}

def Returns (m : IR.Module) (x : IR.Layout) (code : List IR.Line) (pre : Slots)
    (qs : List Request) (w : Word) :=
  exists bound, forall r b k, Aligned x r pre b -> bound <= k ->
    (IR.executeFrom m k x b code).follow (qs.map (Request.event r)) = some (.done w)

def checkReturn (m : IR.Module) (x : IR.Layout) (code : List IR.Line) (gas : Nat)
    (pre : Slots) (qs : List Request) (w : Word) :
    Except String (PLift (Returns m x code pre qs w)) := do
  let part <- slice m gas unrestricted x none pre empty code qs
  if done : part.rest = [] then
    match out : part.out with
    | .visit _ => throw "unexpected label at return"
    | .finish v =>
      if eq : v = .literal w then
        return .up (by
          refine .intro (gas+1) ?_
          intro r b k frame fuel
          cases k with
          | zero => omega
          | succ j =>
            let .intro tr (.intro path final) := part.sound r b (fun _ => none) 0 j frame
              (by intro _ _ h; contradiction) (by omega)
            rw [out,eq] at final
            have same : qs = part.used := by simpa only [done,List.append_nil] using part.split
            rw [<- same] at path
            exact path.trans (congrArg some final))
      throw "wrong return value after service requests"
  throw "unconsumed service calls at return"

def Exit (site : Site) (saved : Slots) (err : Bool) (qs : List Request) (w : Word) :=
  forall q, Returns site.g.program site.g.layout site.leave.code (restored site saved q err) qs w

def checkExit (site : Site) (gas : Nat) (saved : Slots) (err : Bool)
    (qs : List Request) (w : Word) : Except String (PLift (Exit site saved err qs w)) := do
  let test := fun q => checkReturn site.g.program site.g.layout site.leave.code gas
    (restored site saved q err) qs w
  let .up first <- test false
  let .up second <- test true
  return .up (by intro q; cases q; exact first; exact second)

theorem completed {o : Opening} (dec : IR.decode ir = some site.g.program)
    (start : Starts site s i saved o) (ok : Correct site s)
    (path : Reads i cs xs err) (small : xs.length < 2^63)
    {qs : List Request} {w : Word} (post : Exit site saved err qs w) :
    File.Included ir entry o.argc (events (o.calls ++ cs) ++
      qs.map (Request.event (words i (s.result xs) 0))) w := by
  let .intro bound finish := post (s.result xs).flag
  let .intro k (.intro b (.intro j (.intro frame (.intro _ (.intro fuel run))))) :=
    start.read ok path small bound
  apply File.includedOfReplay (fuel := k) dec
  rw [Trace.follow_append]
  change ((IR.execute site.g.program entry o.args k).follow _).bind _ = _
  rw [run,Option.bind_some]
  exact finish _ _ _ frame fuel

def Direct (m : IR.Module) (qs : List Request) (w : Word) (argc : Nat := 0) :=
  forall r, exists k, (IR.execute m entry [.w32 (Int32.ofNat argc).toBitVec] k).follow (qs.map (Request.event r)) = some (.done w)

def checkDirect (m : IR.Module) (gas : Nat) (qs : List Request) (w : Word) (argc : Nat := 0) :
    Except String (PLift (Direct m qs w argc)) := do
  match found : IR.lookup m entry with
  | none => throw "missing entry"
  | some fn =>
    let init <- IR.Pattern.initial fn [.literal (.w32 (Int32.ofNat argc).toBitVec)]
    let .up exit <- checkReturn m fn.layout (fn.layout.code.drop (fn.args.length+1))
      gas init.cells qs w
    return .up (by
      intro r
      let .intro b (.intro entered frame) := init.valid r
      let .intro k run := exit
      have start : IR.enter fn [.w32 (Int32.ofNat argc).toBitVec] = some b := entered
      refine .intro k ?_
      rw [IR.execute,found]
      simp only [IR.start,start]
      exact run r _ k frame (Nat.le_refl _))

end Gnosis.Verifier.FileProof.Reader
