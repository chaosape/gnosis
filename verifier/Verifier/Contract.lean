import Language.Model

/-! Audited behavioral contracts for the first executable.

The proof file supplies inputs and environment replies. It does not choose
the expected exit status or stdout. Those are computed here from the
contract named by both the specification and the binding. -/

namespace Gnosis.Verifier.Contract

open Gnosis.Language

inductive Behavior where
  | randomListSum
  deriving Repr, DecidableEq

def Behavior.parse? : String -> Option Behavior
  | "random-list-sum-v1" => some .randomListSum
  | _ => none

structure Expected where
  exit : Int32
  stdout : List UInt8
  deriving Repr, DecidableEq

def decimalBytes (value : Int64) : List UInt8 :=
  (toString value).toList.map (fun character => character.toNat.toUInt8) ++ [10]

def drawValues : Nat -> List DrawReply -> Option (List Int32)
  | 0, _ => some []
  | _ + 1, [] => none
  | count + 1, .ok value :: rest => do
      let values <- drawValues count rest
      pure (value :: values)
  | _ + 1, .failure :: _ => none

def firstAllocationsFail (count : Nat) : List Nat -> Bool
  | [] => false
  | request :: rest =>
      decide (request < count) || firstAllocationsFail count rest

def sumDraws : List Int32 -> Int64
  | [] => 0
  | value :: rest => value.toInt64 + sumDraws rest

structure WriteEvaluation where
  accepted : Nat
  complete : Bool
  deriving Repr, DecidableEq

def acceptedCount (remaining : Nat) : WriteReply -> Option Nat
  | .accept count => some (min count remaining)
  | .zero | .failure | .overAccept _ => none

def writeRemaining (replies : List WriteReply) :
    (remaining : Nat) -> (accepted : Nat) -> Option (WriteEvaluation)
  | 0, accepted => some { accepted := accepted, complete := true }
  | remaining, accepted =>
      match replies with
      | [] => some { accepted := accepted + remaining, complete := true }
      | reply :: rest =>
          match acceptedCount remaining reply with
          | some 0 => some { accepted := accepted, complete := false }
          | some count =>
              match writeRemaining rest (remaining - count) (accepted + count) with
              | none => none
              | some result => some result
          | none => some { accepted := accepted, complete := false }

def writes (bytes : List UInt8) (replies : List WriteReply) :
    WriteEvaluation :=
  (writeRemaining replies bytes.length 0).getD
    { accepted := 0, complete := false }

def expectedRandomListSum (count : UInt32) (script : Script) : Expected :=
  let normalExit : Expected := { exit := 0, stdout := [] }
  let failure : Expected := { exit := 1, stdout := [] }
  if script.openResult < 0 then
    failure
  else if firstAllocationsFail count.toNat script.allocationFailures then
    failure
  else
    match drawValues count.toNat script.drawReplies with
    | none => failure
    | some values =>
        if script.closeResult != 0 then
          failure
        else
          let line := decimalBytes (sumDraws values)
          let outcome := writes line script.writeReplies
          { exit := if outcome.complete then normalExit.exit else failure.exit
            stdout := line.take outcome.accepted }

def expected (behavior : Behavior) (count : UInt32) (script : Script) :
    Expected :=
  match behavior with
  | .randomListSum => expectedRandomListSum count script

end Gnosis.Verifier.Contract
