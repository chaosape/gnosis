import Verifier.DrainStrategy
import Verifier.ControlMachine
import Verifier.CopyFiles

/-! Control routes for buffered copy. Reassociation groups consecutive
instructions around the loop and branch boundaries of the source AST.
The routes and formulas depend on capacity, never on the call schedule. -/
namespace Gnosis.Verifier.Stream.Copy.Control
open Gnosis.Language hiding Node
open Gnosis.Libraries.Control (Script)
open ControlPlan (Route Routes Piece means Valid)
open WriteInduction (Params readStart readEnd)
open Protocol (Node Layer)

variable (d : Strategy)

def readHead : Script Instruction :=
  .seq (.atom (.repeatWhile (.var "reading"))) readStart
def drain : Script Instruction := .loop d.pass
def reads : Script Instruction := .loop (.seq readHead (.seq (drain d) readEnd))

def setup : Script Instruction :=
  .seq (.atom (.slot "input" .i32 (.i32Lit 0)))
    (.seq (.atom (.slot "reading" .bool (.boolLit true))) (script acquire))
def selectInput (b : Bool) : Script Instruction :=
  .atom (.branch (.unary .i32LtZero (.var "input")) b)
def close : Script Instruction :=
  .seq (.atom (.exit (.var "reading") (.discard .unit))) (script finish)
def advance : Script Instruction :=
  .seq (.atom (.assign "index" (.binary .i32Add (.var "index") (.i32Lit 1))))
    (.seq (.atom (.assign "left" (.binary .i32Sub (.var "left") (.i32Lit 1))))
      (.seq (.atom .leave) (.atom .leave)))
def missing : Script Instruction := .seq (selectInput true) (script failInput)
def input : Script Instruction :=
  .seq setup (.seq (.alt missing (.seq (selectInput false) (.seq (reads d) close))) advance)
def guardFile : Script Instruction := .atom (.repeatWhile fileCond)
def inputs : Script Instruction := .loop (.seq guardFile (input d))

def header (cap : Nat) : Script Instruction :=
  .seq (.atom (.bind "capacity" (.i64Lit (Int64.ofNat cap))))
    (.seq (.atom (.bind "buffer" (.stream .newBuffer [.var "capacity"])))
      (.seq (.atom (.slot "index" .i32 (.i32Lit 0)))
        (.seq (.atom (.slot "left" .i32 (.var "count")))
          (.atom (.slot "status" .i32 (.i32Lit 0))))))
def allocated (b : Bool) : Script Instruction :=
  .atom (.branch (.unary .i64SltZero (.var "buffer")) b)
def failure : Script Instruction :=
  .seq (allocated true) (script (.seq (.discard (.stream .report [.i32Lit 0])) (.return (.i32Lit 1))))
def initFiles : Script Instruction :=
  .seq (allocated false) (script (.ite (.unary .i32EqZero (.var "count"))
    (.assign "left" (.i32Lit 1)) (.assign "index" (.i32Lit 1))))
def releaseAndReturn : Script Instruction :=
  .seq (.atom (.exit fileCond (.discard .unit)))
    (script (.seq (.discard (.stream .freeBuffer [.var "buffer"])) (.return (.var "status"))))
def cleanup : Script Instruction :=
  .seq (.atom .leave) (.seq (.atom .leave) (.seq (.atom .leave) (.seq (.atom .leave) (.atom .leave))))
def main (cap : Nat) : Script Instruction :=
  .seq (header cap) (.seq (.alt failure (.seq initFiles (.seq (inputs d) releaseAndReturn))) cleanup)

theorem grouping (cap : Nat) :
    Flow.associate (main d cap) = Flow.associate (script (mainWith d.block cap)) := rfl

def source (cap : Nat) : ControlPlan.Program Instruction where
  label := Flow.PathWitness.number (main d cap)
  script
    | .drain => drain d
    | .reads => reads d
    | .input => input d
    | .inputs => inputs d
    | .session => main d cap

variable {d : Strategy} {cap : Nat} {J : Type}
abbrev Path (d : Strategy) (cap : Nat) (J : Type) := Route (source d cap) J

def reading (w : Path d cap J (drain d)) (r : Path d cap J (reads d)) : Path d cap J (reads d) :=
  .more (.seq (.block readHead) (.seq w (.block readEnd))) r
def opened (j : J) : Path d cap J (input d) :=
  .seq (.block setup) (.seq (.right (.seq (.block (selectInput false))
    (.seq (.child j .reads) (.block close)))) (.block advance))
def refused : Path d cap J (input d) :=
  .seq (.block setup) (.seq (.left (.block missing)) (.block advance))
def file (j : J) (rest : Path d cap J (inputs d)) : Path d cap J (inputs d) :=
  .more (.seq (.block guardFile) (.child j .input)) rest
def success (j : J) : Path d cap J (main d cap) :=
  .seq (.block (header cap)) (.seq (.right (.seq (.block initFiles)
    (.seq (.child j .inputs) (.block releaseAndReturn)))) (.block cleanup))
def failed : Path d cap J (main d cap) :=
  .seq (.block (header cap)) (.seq (.left (.block failure)) (.block cleanup))

def plans (d : Strategy) (cap : Nat) : ControlPlan.Plans (source d cap) where
  base
    | false, .drain => [.stop]
    | false, .reads => [reading .stop .stop]
    | false, .inputs => [.stop]
    | true, .drain => [.more (.block d.pass) .stop]
    | _, _ => []
  next
    | false, .drain => [.more (.block d.pass) (.child () .drain)]
    | false, .reads => [reading (.child () .drain) .stop]
    | true, .reads => [reading .stop .stop]
    | false, .input => [opened ()]
    | true, .input => [refused, opened ()]
    | false, .inputs => [file () .stop]
    | false, .session => [success ()]
    | true, .session => [failed]
    | _, _ => []
  join
    | .reads => [reading (.child false .drain) (.child true .reads)]
    | .inputs => [file false (.child true .inputs)]
    | _ => []

open Gnosis.Libraries
open Object (natCode)
open Logic.Reasoning.BinderTrial (Bits)

def key (w : Params) : Bits :=
  let z := w.frame
  ApiEmbedding.bits (.fork (natCode z.cap) (.fork (natCode z.count) (.fork (natCode z.i)
    (.fork (natCode z.left) (.fork (Object.tagCode z.bad.toNat)
      (.fork (ApiCode.int32 w.fd) (ApiCode.int64 w.n)))))))

theorem key_inj : _root_.Function.Injective key := by
  intro u v h
  have eq := congrArg ApiEmbedding.unpack h
  have fd (a b : Int32) : ApiCode.int32 a = ApiCode.int32 b <-> a = b :=
    .intro ApiCode.int32_injective (congrArg _)
  have val (a b : Int64) : ApiCode.int64 a = ApiCode.int64 b <-> a = b :=
    .intro ApiCode.int64_injective (congrArg _)
  have flag (a b : Bool) : a.toNat = b.toNat <-> a = b := by cases a <;> cases b <;> decide
  let .mk (.mk _ _ _ _ _) _ _ := u
  let .mk (.mk _ _ _ _ _) _ _ := v
  simp only [key, ApiEmbedding.roundTrip, Object.Data.fork.injEq, ProgramMachine.numEq,
    ProgramMachine.tagEq, fd, val, flag] at eq
  simpa only [Params.mk.injEq, Frame.mk.injEq, and_assoc] using eq

variable (d : Strategy)

def beginAt (cap : Nat) (w : Params) : Node -> Point -> Prop
  | .drain off bs cs _ _ _, x =>
    off + bs.length < 2^63 /\ d.invariant w.n off bs.length /\ x = d.start w off bs cs
  | .reads c i fd cs _ _, x =>
    w.frame.cap = c /\ Int32.ofNat w.frame.i = i /\ c < 2^63 /\
      x = (.continued (w.frame.reading fd true), cs)
  | .input c i cs _ _, x =>
    w.frame.cap = c /\ w.frame.i = i /\ c < 2^63 /\ i < 2^31 /\ 0 < w.frame.left /\
      x = (.continued w.frame.env, cs)
  | .inputs c i n cs _ _, x =>
    c < 2^63 /\ i + n < 2^31 /\
      x = (.continued (Frame.mk c w.frame.count i n w.frame.bad).env, cs)
  | .session c n cs _, x =>
    c = cap /\ c < 2^63 /\ n < 2147483647 /\ x = (.continued (initial n), cs)

def endAt (w : Params) : Node -> Point -> Prop
  | .drain off bs _ tail _ pending, y => y = d.finish w off bs pending tail
  | .reads _ _ fd _ tail r, y => y = (.continued ((w.frame.update r).reading fd false), tail)
  | .input _ _ _ tail r, y => y = (.continued (w.frame.update r).advance.env, tail)
  | .inputs c _ _ _ tail r, y =>
    exists j, y = (.continued (Frame.mk c w.frame.count j 0 (w.frame.bad || r.failed)).env, tail)
  | .session _ _ _ r, y => y = (.returned (.i32 (status r.failed)), [])

def machine (cap : Nat) (p : Program) : ControlPlan.Machine Instruction Params Point where
  key := key
  key_inj := key_inj
  point := Joint.point
  point_inj := Joint.point_injective
  step := marked p d.watch
  start := fun l a w x => l = a.layer /\ beginAt d cap w a x
  finish := fun _ a w => endAt d w a

end Gnosis.Verifier.Stream.Copy.Control
