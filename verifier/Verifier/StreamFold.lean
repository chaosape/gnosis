import Verifier.SymbolicLoop
import Verifier.ArgumentEcho
import Verifier.ScanPaths

/-! An ordered fold of a stream transformation over an argument suffix.
The specification selects counters, conditions, order, separators and
labels. The proof identifies the local representation of the invariant.
Each input has a fresh service schedule and fresh block results. -/
namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language
open Symbolic (Term Cells Block World Trace Guard Keys Summary Every)
open Gnosis.Verifier.Cli (Arg)

structure Format where
  fields : List (Prod Guard String)
  out : Int32
  space : UInt8
  ending : UInt8
  footer : List UInt8

inductive Field where
  | cursor | remaining | running | many | status | capacity | handle
  | total (x : String)
  | flag (g : Guard)

structure Invariant where
  loop : String
  cells : List (Prod String Field)
  echo : Echo.Layout

structure Policy where
  print : Format
  channel : Channel

-- Integers in the accumulator have the same modular semantics as the
-- target. No machine wrap is needed on a bounded aggregate.
abbrev Totals := String -> Int64
structure State where
  cursor : Int32
  remaining : Nat
  more : Bool
  error : Bool
  sums : Totals

structure Vars where
  cursor : Term
  remaining : Term
  more : Bool
  error : Bool
  sums : String -> Term

def slot (k : Policy) (active : Keys) (many : Bool) (u : Vars) : Field -> Term
  | .cursor => u.cursor
  | .remaining => u.remaining
  | .running => .lit (.bool u.more)
  | .many => .lit (.bool many)
  | .status => .lit (.i32 (if u.error then 1 else 0))
  | .capacity => .lit (.i64 (Int64.ofNat k.channel.capacity))
  | .handle => .lit (.i64 k.channel.handle)
  | .total x => u.sums x
  | .flag g => .lit (.bool (g.eval active))

def cells (inv : Invariant) (k : Policy) (active : Keys) (many : Bool) (u : Vars) : Cells :=
  inv.cells.map fun (name,f) => (name,slot k active many u f)

def snap (s : State) : Vars :=
  .mk (.lit (.i32 s.cursor)) (.lit (.i32 (Int32.ofNat s.remaining))) s.more s.error
    (fun x => .lit (.i64 (s.sums x)))

def store (inv : Invariant) (k : Policy) (active : Keys) (many : Bool) (base : EvalEnv) (s : State) :=
  Symbolic.frame {base, ints := fun _ => 0, longs := s.sums, bits := fun _ => false, segment := []}
    (cells inv k active many (snap s))

theorem store_eq (inv : Invariant) (k : Policy) (active : Keys) (many : Bool) (w : World)
    (s : State) (u : Vars)
    (pos : u.cursor.val w = .i32 s.cursor)
    (len : u.remaining.val w = .i32 (Int32.ofNat s.remaining))
    (flag : u.more = s.more) (code : u.error = s.error)
    (tot : forall x, (u.sums x).val w = .i64 (s.sums x)) :
    Symbolic.frame w (cells inv k active many u) = store inv k active many w.base s := by
  simp only [store, Symbolic.frame, Symbolic.extend, cells, List.map_map]
  congr 2
  apply List.map_congr_left
  intro e _
  cases e with
  | mk x f =>
    cases f <;> simp only [Function.comp_apply,slot,snap,flag,code,Prod.mk.injEq,true_and] <;>
      first | rfl | exact pos | exact len | exact tot _

inductive InputKind where
  | stdin | path | leading | finish
  deriving DecidableEq, Repr

-- A leading dash followed by another byte is an ordinary path.
def classify : Arg -> InputKind
  | [45] => .stdin
  | 45 :: _ :: _ => .leading
  | _ => .path

structure Branch where
  kind : InputKind
  missing : Bool
  failed : Bool
  closed : Bool
  deriving Repr

def file (b : Branch) := b.kind == .path || b.kind == .leading

def scan (b : Branch) := b.kind != .finish && !b.missing
def error (b : Branch) := b.missing || b.failed || b.closed
def cursor := Term.param "cursor" 1 0
def count (many : Bool) := if many then Term.param "length" 2 0 else .lit (.i32 1)
def fd (b : Branch) := if file b then Term.param "fd" 3 0 else .lit (.i32 0)
def call (op : StreamOp) (args : List Term) (v : Value) := Symbolic.Event.call op args (.lit v)
def report (idx : Term) := call .report [idx] .unit
def probe (n : Int64) (v : Term) := Symbolic.Event.call .argByte [cursor,.lit (.i64 n)] v

def probes (b : Branch) : Trace :=
  match b.kind with
  | .stdin => [probe 0 (.lit (.i64 45)), probe 1 (.lit (.i64 (-1)))]
  | .path => [probe 0 (.except 45)]
  | .leading => [probe 0 (.lit (.i64 45)), probe 1 .nonneg]
  | .finish => []

def acquire (b : Branch) : Trace :=
  if file b then [.call .openInput [cursor] (if b.missing then .lit (.i32 (-1)) else fd b)]
  else []

def process (b : Branch) : Trace :=
  if b.missing then [report cursor]
  else if scan b then [.block] ++ (if b.failed then [report cursor] else []) ++
    (if file b then [call .close [fd b] (.i32 (Echo.reply b.closed))] ++
      (if b.closed then [report cursor] else []) else [])
  else []

-- Index replies from the end. Slot zero is always the newline.
-- For labels, one summarizes all label bytes and two is the separator.
inductive Offer where
  | number (final : Bool) (x : String)
  | byte (b : UInt8)

def columns (f : Format) (active : Keys) (last : Bool) : List Offer :=
  ((f.fields.filter (fun r => r.1.eval active)).map (fun r =>
    Offer.number last r.2)).intersperse (.byte f.space)

def row (f : Format) (active : Keys) (last : Bool) :=
  columns f active last ++ if last then f.footer.map Offer.byte else []

def width (f : Format) (active : Keys) (b : Branch) :=
  let last := b.kind == .finish
  (row f active last).length + (if last then 1 else 3)

def offer (fd : Int32) (n : Nat) (bad : Bool) (i : Nat) (o : Offer) :=
  let reply := Term.charge n bad (.bit i)
  match o with
  | .number final x => Symbolic.Event.call .putInt [.lit (.i32 fd),
      if final then .prior x else .long x] reply
  | .byte b => Symbolic.Event.call .putByte [.lit (.i32 fd), .lit (.i64 (Int64.ofNat b.toNat))] reply

def offers (fd : Int32) (n : Nat) (bad : Bool) (offset : Nat) : List Offer -> Trace
  | [] => []
  | o :: os => offer fd n bad (os.length + offset) o :: offers fd n bad offset os

def display (f : Format) (active : Keys) (b : Branch) (bad : Bool) : Trace :=
  if b.missing then [] else
  let last := b.kind == .finish
  let n := width f active b
  offers f.out n bad (if last then 1 else 3) (row f active last) ++
    (if last then [] else [.part 0]) ++
    [offer f.out n bad 0 (.byte f.ending)] ++ (if bad then [report (.lit (.i32 0))] else [])

def events (k : Policy) (active : Keys) (b : Branch) (bad : Bool) :=
  probes b ++ acquire b ++ process b ++ display k.print active b bad

-- Recover the left-associated symbolic accumulator at the label boundary.
def charges (n : Nat) : Symbolic.Charge :=
  match (List.range n).reverse.map (fun i => Symbolic.Charge.bit (i+3)) with
  | [] => .zero
  | x :: xs => xs.foldl Symbolic.Charge.add x

def chargeTerm (n : Nat) (bad : Bool) : Symbolic.Charge -> Term
  | .zero => .lit (.i32 0)
  | a => .charge n bad a

def echoBlock (l : Echo.Layout) (n : Nat) (bad : Bool) : Symbolic.Block :=
  let input := charges (n - 3)
  .mk (Echo.code l) [(l.status, chargeTerm n bad input)]
    [(l.status, .charge n bad (.set (.add input (.bit 2)) 1))] [(l.index,cursor)]

def abort (b : Branch) (bad : Bool) := !b.missing && bad

def before (b : Branch) (more prev : Bool) : Vars :=
  .mk cursor (if b.kind == .finish then .lit (.i32 0) else count more) true prev .prior

def after (b : Branch) (many more prev bad : Bool) : Vars :=
  if b.kind == .finish then .mk cursor (.lit (.i32 0)) false (prev || abort b bad) .prior
  else .mk (.param "cursor" 1 (-1))
      (if more then .param "length" 2 1 else .lit (.i32 0))
      ((more || many) && !abort b bad) (prev || error b || abort b bad) (fun x => if scan b then .plus x x else .prior x)

def plan (inv : Invariant) (s : Spec) (a : Strategy) (k : Policy) (active : Keys) (b : Branch) (bad : Bool) : Summary :=
  {summary s a k.channel b.failed with
    needs := [("input", fd b), ("buffer", .lit (.i64 k.channel.handle)),
      ("capacity", .lit (.i64 (Int64.ofNat k.channel.capacity)))]
    parts := if b.kind == .finish then [] else [echoBlock inv.echo (width k.print active b) bad]}

def Edge (p : Program) (inv : Invariant) (s : Spec) (a : Strategy) (k : Policy) (body : Stmt)
    (active : Keys) (many more prev : Bool) (b : Branch) (bad : Bool) :=
  Symbolic.Change p (plan inv s a k active b bad) body (cells inv k active many (before b more prev))
    (cells inv k active many (after b many more prev bad)) (events k active b bad)

end Gnosis.Verifier.Stream.Scan.Fold
