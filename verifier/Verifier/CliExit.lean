import Verifier.ArgumentQuote
import Verifier.OptionPaths
import Verifier.OptionRejection
import Verifier.OutputTrace

/-! Observable early returns of a linked CLI. The command provides the
page text. A policy chooses the file descriptors and return statuses.
The trace contains no calls into an application or buffer service. -/
namespace Gnosis.Verifier.Cli.OptionCode.Exit
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (Command Switch OptionDecl)
open Gnosis.Libraries.Arguments (View)
open Symbolic (Term World Replies Trace Cells)

structure Policy where
  output : Int32
  success : Int32
  failure : Int32
  diagnostic : Int32
  error : Int32

inductive Reason where
  | page (help usage : Bool)
  | invalid (key : Int64) (attached : Bool)
  | missing (count : Nat)
  | excess
  deriving Repr, DecidableEq

def casesOf (c : Command) :=
  [Reason.page true true, .page true false, .page false true] ++
  (0 :: (options c).map (fun d => Int64.ofNat d.number)).flatMap
    (fun k => [.invalid k true, .invalid k false]) ++
  (List.range c.minimum).map Reason.missing ++
  (if c.unlimited then [] else [.excess])

def Reason.help : Reason -> Bool
  | .page h _ => h
  | _ => false
def Reason.usage : Reason -> Bool
  | .page _ u => u
  | _ => false

def Reason.controls (c : Command) : Reason -> Cells
  | .page .. => []
  | .invalid key attached =>
    [("cli_invalid", .lit (.bool true)), ("cli_rejected", .lit (.i64 key)),
     ("cli_attached", .lit (.bool attached)), ("cli_index",Quote.index)]
  | .missing n => [("cli_invalid", .lit (.bool false)), ("cli_left", .lit (.i32 (Int32.ofNat n)))]
  | .excess => [("cli_invalid", .lit (.bool false)),
     ("cli_left", .param "count" (Int32.ofNat (c.operands.length+1)) 0), ("cli_index",Quote.index)]

def base (c : Command) (r : Reason) : Cells :=
  ((options c).filter (fun d => Command.isDisplay d.long)).map
    (fun d => (d.slot, .index d.long (if d.long == "help" then r.help else r.usage))) ++ r.controls c

def quoteIndex (c : Command) : Reason -> Term
  | .excess => .param "cursor" 1 (0 - Int32.ofNat c.operands.length)
  | _ => Quote.index

def quotedAt (c : Command) (cursor : Int32) : Reason -> Int32
  | .excess => cursor + Int32.ofNat c.operands.length
  | _ => cursor

structure Message where
  fd : Int32
  before : List UInt8
  quoted : Bool
  after : List UInt8
  good : Int32
  bad : Int32

def lines (xs : List String) := String.join (xs.map fun s => s ++ "\n")

def diagnostic (k : Policy) (c : Command) (path : List String) (msg : String) (quote : Bool) : Message :=
  let name := String.intercalate " " path
  let header := lines (c.usage path) ++ name ++ ": " ++ msg
  let hint := "\nTry '" ++ name ++ " --help' for more information.\n"
  .mk k.diagnostic header.toUTF8.data.toList quote hint.toUTF8.data.toList k.error k.error

def messageAt (path : List String) (k : Policy) (c : Command) : Reason -> Message
  | .page h _ =>
    let page := if h then c.help path else c.usage path
    .mk k.output (lines page).toUTF8.data.toList false [] k.success k.failure
  | .invalid key attached =>
    match c.switches.find? (fun s => s.option.required && Int64.ofNat s.option.number == key) with
    | none => diagnostic k c path "invalid option" true
    | some s =>
      let cause := if attached then "use a separate value for " else "missing value for "
      diagnostic k c path (cause ++ "--" ++ s.option.long ++ " " ++ s.metaVar) false
  | .missing n =>
    let required := c.operands.filter (fun d => d.arity.required)
    let name := (required[n]?.map (fun d => d.name)).getD ""
    diagnostic k c path ("missing argument " ++ name) false
  | .excess => diagnostic k c path "too many arguments, unexpected" true

def message (k : Policy) (c : Command) := messageAt [c.name] k c

namespace Message

def width (m : Message) := m.before.length + m.after.length
def status (m : Message) (bad : Bool) := if bad then m.bad else m.good

-- Number the constant output positions from the end. This is the
-- order used by the symbolic proof of the sum of output statuses.
def symbolic (fd : Int32) (n : Nat) (bad : Bool) (offset : Nat) : List UInt8 -> Trace
  | [] => []
  | b :: bs =>
    .call .putByte [.lit (.i32 fd),.lit (.i64 (Int64.ofNat b.toNat))]
      (.charge n bad (.bit (bs.length + offset))) :: symbolic fd n bad offset bs

def trace (m : Message) (bad : Bool) :=
  symbolic m.fd m.width bad m.after.length m.before ++
  (if m.quoted then [Symbolic.Event.block] else []) ++ symbolic m.fd m.width bad 0 m.after

def outputs (fd : Int32) (err : Replies) (offset : Nat) : List UInt8 -> Calls
  | [] => []
  | b :: bs =>
    .mk .putByte [.i32 fd,.i64 (Int64.ofNat b.toNat)] (.i32 (Echo.reply (err (bs.length + offset)))) ::
      outputs fd err offset bs

def expected (m : Message) (argv : View) (i : Int32) (err quoted : Replies) : EntryCase :=
  .mk argv (outputs m.fd err m.after.length m.before ++
    (if m.quoted then Quote.calls argv i quoted else []) ++ outputs m.fd err 0 m.after)
    (m.status (Symbolic.failed m.width err))

theorem concretize (w : World) (fd : Int32) (n offset : Nat) (bytes : List UInt8) (t : Trace) :
    Symbolic.calls w (symbolic fd n (Symbolic.failed n w.replies) offset bytes ++ t) =
      outputs fd w.replies offset bytes ++ Symbolic.calls w t := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    simp only [symbolic,List.cons_append,Symbolic.calls,ih,outputs,List.map_cons,List.map_nil,
      Term.val,Symbolic.restrict_actual,Symbolic.Charge.bit_eq,Echo.reply]

theorem concrete (w : World) (m : Message) :
    Symbolic.calls w (m.trace (Symbolic.failed m.width w.replies)) =
      outputs m.fd w.replies m.after.length m.before ++ (if m.quoted then w.segment else []) ++
        outputs m.fd w.replies 0 m.after := by
  rw [trace, List.append_assoc, concretize, List.append_assoc]
  have endEq := concretize w m.fd m.width 0 m.after []
  simp only [List.append_nil,Symbolic.calls] at endEq
  cases m.quoted <;> simp [Symbolic.calls,endEq]

end Message

def Checked (path : List String) (p : Program) (tail : Stmt) (c : Command) (k : Policy) (r : Reason) :=
  let m := messageAt path k c r
  forall bad, Symbolic.Returns p (base c r) (Quote.summary (quoteIndex c r))
    tail (m.trace bad) (m.status bad)

def checkOne (path : List String) (p : Program) (tail : Stmt) (c : Command) (k : Policy) (r : Reason) :
    Except String (PLift (Checked path p tail c k r)) := do
  let m := messageAt path k c r
  let test := fun bad => Symbolic.check p (base c r) (Quote.summary (quoteIndex c r))
    tail (m.trace bad) (m.status bad) 1024
  let .up yes <- test true
  let .up no <- test false
  return .up (by intro bad; cases bad; exact no; exact yes)

def Covered (path : List String) (p : Program) (tail : Stmt) (c : Command) (k : Policy) :=
  Symbolic.Every (casesOf c) (Checked path p tail c k)

def checkAt (path : List String) (p : Program) (tail : Stmt) (c : Command) (k : Policy) :
    Except String (PLift (Covered path p tail c k)) :=
  Symbolic.checkAll (checkOne path p tail c k) (casesOf c)

def check (p : Program) (tail : Stmt) (c : Command) (k : Policy) := checkAt [c.name] p tail c k

end Gnosis.Verifier.Cli.OptionCode.Exit
