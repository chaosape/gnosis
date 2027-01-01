import Verifier.SymbolicStatement
import Verifier.ScanReads

/-! An instance of the general block rule for a checked byte scan.
All data-dependent counts stay symbolic in the surrounding proof.
The schedule of short reads is arbitrary, subject to Reads. -/
namespace Gnosis.Verifier.Stream.Scan

open Gnosis.Language
open Symbolic (World Summary Cells)

structure Channel where
  fd : Int32
  handle : Int64
  capacity : Nat
  small : capacity < 2^63
  positive : 0 < capacity

def Channel.input (c : Channel) : Input where
  outer := .mk [("input", .i32 c.fd), ("buffer", .i64 c.handle),
    ("capacity", .i64 (Int64.ofNat c.capacity))]
  fd := c.fd
  handle := c.handle
  capacity := c.capacity
  small := c.small
  positive := c.positive
  descriptor := rfl
  buffer := rfl
  size := rfl

theorem Reads.changeFrame {i j : Input} {xs : List UInt8} {cs : Calls} {err : Bool}
    (path : Reads i cs xs err) (fd : i.fd = j.fd) (buf : i.handle = j.handle)
    (size : i.capacity = j.capacity) : Reads j cs xs err := by
  have same : i.reply = j.reply := by funext v; simp [Input.reply, fd, buf, size]
  induction path with
  | eof => rw [same]; exact .eof
  | error negative => rw [same]; exact .error negative
  | more pos fit _ ih =>
    rw [same, buf]
    exact .more pos (by rw [<- size]; exact fit) ih

def Channel.needs (c : Channel) : Cells :=
  [("input", .lit (.i32 c.fd)), ("buffer", .lit (.i64 c.handle)),
    ("capacity", .lit (.i64 (Int64.ofNat c.capacity)))]

def summary (s : Spec) (a : Strategy) (c : Channel) (err : Bool) : Summary :=
  let n := s.names
  .mk (reader n a)
    [(n.flag, .lit (.bool s.initial)), (n.z, .lit (.i64 0)), (n.y, .lit (.i64 0)),
     (n.x, .lit (.i64 0)), (n.active, .lit (.bool true)), ("readError", .lit (.bool false))]
    [(n.flag, .bit n.flag), (n.z, .long n.z), (n.y, .long n.y),
     (n.x, .long n.x), (n.active, .lit (.bool false)), ("readError", .lit (.bool err))]
    c.needs []

def resultWorld (s : Spec) (xs : List UInt8) (cs : Calls) : World :=
  let out := s.result xs
  { base := {}, ints := fun _ => 0, segment := cs, bits := fun _ => out.flag,
    longs := fun x => Int64.ofNat
      (if x = s.names.x then out.x else if x = s.names.y then out.y else out.z) }

variable {s : Spec} {xs : List UInt8} {cs : Calls} {a : Strategy} {rows : Table}
  {p : Program} {c : Channel} {err : Bool}

theorem block_valid (safe : s.names.safe) (steps : validates s a rows = true)
    (path : Reads c.input cs xs err) (small : xs.length < 2^63) (env : EvalEnv)
    (ints params : String -> Int32) (prior : String -> Int64)
    (extra : Nat -> Calls) (suffix : Calls) (probe : Int64) (replies : Symbolic.Replies) :
    (summary s a c err).main.Valid p {resultWorld s xs cs with
      base := env, ints := ints,
      params := params, prior := prior, extra := extra, suffix := suffix, probe := probe, replies} cs := by
  intro tail rest matchFrame
  let i : Input := .mk tail c.fd c.handle c.capacity c.small c.positive
    (matchFrame _ (.head _)) (matchFrame _ (.tail _ (.head _)))
    (matchFrame _ (.tail _ (.tail _ (.head _))))
  have run := (scan_correct (p := p) (rest := rest) safe steps
    (path.changeFrame (j := i) rfl rfl rfl) small).1
  have names := Names.distinct safe
  simp [Names.slots, List.nodup_cons] at names
  have yx : Not (s.names.y = s.names.x) := by grind
  have zx : Not (s.names.z = s.names.x) := by grind
  have zy : Not (s.names.z = s.names.y) := by grind
  simp only [Symbolic.Summary.main, summary, Symbolic.extend, resultWorld, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, Symbolic.Term.val, yx, zx, zy, ite_false, ite_true]
  exact run

theorem summary_valid (safe : s.names.safe) (steps : validates s a rows = true)
    (path : Reads c.input cs xs err) (small : xs.length < 2^63) (env : EvalEnv)
    (ints params : String -> Int32) :
    (summary s a c err).Valid p {resultWorld s xs cs with base := env, ints := ints, params := params} :=
  .intro (block_valid safe steps path small env ints params _ _ _ _ _)
    (by intro i b h; simp [summary] at h)

end Gnosis.Verifier.Stream.Scan
