import Verifier.SessionEdges
import Verifier.ExpressionCode

/-! Each index includes the full call suffix and observation. In particular
two uses of the same descriptor or the same byte count cannot identify
judgments with different contents. -/
namespace Gnosis.Verifier.Stream.Copy.Protocol
open Gnosis.Language Gnosis.Libraries
open Object (natCode taggedCode)
open Logic.Reasoning.BinderTrial

private def bytes := ApiCode.list ApiCode.byte
private def flag (b : Bool) := Object.tagCode b.toNat

private def observation (r : Result) : Object.Data :=
  .fork (bytes r.received) (.fork (bytes r.accepted) (.fork (bytes r.pending)
    (.fork (flag r.failed) (flag r.stopped))))

def Node.raw : Node -> Object.Data
  | .drain off bs cs tail out pending => taggedCode 0
    (.fork (natCode off) (.fork (bytes bs) (.fork (Embedded.calls cs)
      (.fork (Embedded.calls tail) (.fork (bytes out) (bytes pending))))))
  | .reads cap i fd cs tail r => taggedCode 1
    (.fork (natCode cap) (.fork (ApiCode.int32 i) (.fork (ApiCode.int32 fd)
      (.fork (Embedded.calls cs) (.fork (Embedded.calls tail) (observation r))))))
  | .input cap i cs tail r => taggedCode 2
    (.fork (natCode cap) (.fork (natCode i) (.fork (Embedded.calls cs)
      (.fork (Embedded.calls tail) (observation r)))))
  | .inputs cap i n cs tail r => taggedCode 3
    (.fork (natCode cap) (.fork (natCode i) (.fork (natCode n)
      (.fork (Embedded.calls cs) (.fork (Embedded.calls tail) (observation r))))))
  | .session cap n cs r => taggedCode 4
    (.fork (natCode cap) (.fork (natCode n) (.fork (Embedded.calls cs) (observation r))))

def Node.code (a : Node) : Bits := ApiEmbedding.bits a.raw

private theorem bytesEq (a b : Data) : bytes a = bytes b <-> a = b :=
  .intro (ApiCode.list_injective ApiCode.byte_injective) (congrArg _)

private theorem flagEq (a b : Bool) : flag a = flag b <-> a = b := by
  simp only [flag, ProgramMachine.tagEq]
  cases a <;> cases b <;> decide

private theorem observationEq (a b : Result) : observation a = observation b <-> a = b := by
  cases a; cases b
  simp only [observation, Object.Data.fork.injEq, flagEq, bytesEq, Result.mk.injEq]

private theorem callsEq (a b : Calls) : Embedded.calls a = Embedded.calls b <-> a = b :=
  .intro (ApiCode.list_injective Primitive.call_injective) (congrArg _)

private theorem fdEq (a b : Int32) : ApiCode.int32 a = ApiCode.int32 b <-> a = b :=
  .intro ApiCode.int32_injective (congrArg _)

theorem code_injective {a b : Node} (h : a.code = b.code) : a = b := by
  have raw : a.raw = b.raw := by
    simpa only [Node.code, ApiEmbedding.roundTrip] using congrArg ApiEmbedding.unpack h
  cases a <;> cases b <;>
    simp [Node.raw, taggedCode, ProgramMachine.tagEq, ProgramMachine.numEq,
      bytesEq, observationEq, callsEq, fdEq] at raw <;> simp [raw]

end Gnosis.Verifier.Stream.Copy.Protocol
