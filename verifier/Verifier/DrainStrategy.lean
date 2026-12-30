import Verifier.WriteModel
import Verifier.LoopAssertions

/-! A replacement for the inner loop must implement both possible
responses to a write. The protocol tracks the true byte offset even
if the program uses a different representation for its local cursor. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language
open Gnosis.Libraries.Control (Script)
open WriteInduction (Params)

structure Strategy where
  block : Stmt
  cursor : Nat -> Nat
  invariant : Int64 -> Nat -> Nat -> Prop

namespace Strategy

def pass (d : Strategy) : Script Instruction :=
  .seq (.atom (.repeatWhile writeCond)) (script d.block)

def start (d : Strategy) (w : Params) (off : Nat) (bs : Data) (cs : Calls) : Point :=
  (.continued (w.frame.writing w.fd w.n (d.cursor off) (Int64.ofNat bs.length)), cs)

def finish (d : Strategy) (w : Params) (off : Nat) (bs pending : Data) (tail : Calls) : Point :=
  (.continued (if pending = [] then w.frame.writing w.fd w.n (d.cursor (off + bs.length)) 0
    else w.frame.abort.writing w.fd w.n (d.cursor (off + bs.length - pending.length)) 0 false), tail)

/-- Assertions apply at successful guards. Error exits leave pending
data in the protocol even though the program sets its counter to zero. -/
def watch (d : Strategy) (c : Expr) (x : Point) :=
  if c = writeCond then
    exists w off bs cs, x = d.start w off bs cs /\ 0 < bs.length /\
      off + bs.length < 2^63 /\ d.invariant w.n off bs.length
  else if c = fileCond then
    exists z cs, x = (.continued (Frame.env z), cs) /\ 0 < z.left
  else
    c = .var "reading" /\ exists z fd cs, x = (.continued (Frame.reading z fd true), cs)

structure Laws (d : Strategy) (p : Program) : Prop where
  plain : unguarded (script d.block) = true
  straight : Flow.Uniform.Straight d.pass
  zero : d.cursor 0 = 0
  init : forall len, d.invariant (Int64.ofNat len) 0 len
  positive : forall {w : Params} {off k : Nat} {bs : Data} {cs : Calls},
    0 < k -> k <= bs.length -> off + bs.length < 2^63 -> d.invariant w.n off bs.length ->
    Flow.Run (Step p) (script d.block)
      (d.start w off bs (send off bs.length (Int64.ofNat k) :: cs))
      (d.start w (off+k) (bs.drop k) cs) /\
    d.invariant w.n (off+k) (bs.drop k).length
  blocked : forall {w : Params} {off : Nat} {bs : Data} {r : Int64} {cs : Calls},
    r <= 0 -> off + bs.length < 2^63 -> d.invariant w.n off bs.length ->
    Runs p d.block (w.frame.writing w.fd w.n (d.cursor off) (Int64.ofNat bs.length))
      (send off bs.length r :: report 0 :: cs)
      (.continued (w.frame.abort.writing w.fd w.n (d.cursor off) 0 false)) cs

def standard : Strategy := .mk writeBody id (fun _ _ _ => True)

theorem reference (p : Program) : Laws standard p where
  plain := rfl
  straight := WriteInduction.straight
  zero := rfl
  init _ := trivial
  positive pos le bound _ := .intro (writeStep pos le (by omega)) trivial
  blocked bad _ _ := writeStop bad

end Strategy
end Gnosis.Verifier.Stream.Copy
