import Verifier.WriterLink

/-! Review the exact caller interface and writer inputs together.
A snapshot is only an expected value. Always resolve and check the
actual sources, including both proofs, on a fresh invocation. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Imported
open Lean (Json toJson)

structure Inputs where
  caller : Interface.Inputs
  writerSpec : String
  writerBind : String
  deriving DecidableEq, Lean.ToJson, Lean.FromJson

structure Review (a : Inputs) where
  caller : Interface a.caller.specification a.caller.binding a.caller.dependencies
  writer : Signature a.writerSpec a.writerBind

def review (a : Inputs) : Except String (Review a) := do
  discard (Gnosis.Verifier.Cli.Grammar.check a.caller.specification none)
  return .mk (<- Interface.resolve a.caller.specification a.caller.binding a.caller.dependencies)
    (<- resolve a.writerSpec a.writerBind)

variable {a : Inputs}

def Review.render (r : Review a) : String :=
  let writer := Json.mkObj [("contract",toJson r.writer.name), ("symbol",toJson r.writer.symbol),
    ("signature",toJson "i64 -> i64 -> i32"), ("handle",toJson 1),
    ("borrows",toJson "initialized prefix of allocation 1"),
    ("result",toJson "0 drained, 1 stopped after reporting the output error")]
  (Json.mkObj [("format",toJson "gnosis-writer-client-1"), ("inputs",toJson a),
    ("writer",writer), ("caller",Interface.metadata r.caller)]).pretty ++ "\n"

def readInputs (s : String) : Except String Inputs := do
  (Json.parse s >>= fun obj => obj.getObjValAs? Inputs "inputs")

structure Matches (r : Review a) (s : String) : Prop where
  inputs : readInputs s = .ok a
  canonical : s = r.render

def Review.compare (r : Review a) (text : String) : Except String (PLift (Matches r text)) := do
  let .mk inputs eq <- Interface.parse "review" (readInputs text)
  if same : inputs = a then
    if exactText : text = r.render then return .up (.mk (by rw [eq, same]) exactText)
    else throw "caller or writer metadata differs from the resolved exports"
  else throw "reviewed caller, writer or dependency text has changed"

theorem Matches.same {b : Inputs} {r : Review a} {u : Review b} {s : String}
    (h : Matches r s) (k : Matches u s) :
    a = b /\ r.caller.exports = u.caller.exports /\ r.writer.name = u.writer.name /\
      r.writer.symbol = u.writer.symbol := by
  have eq := Except.ok.inj (h.inputs.symm.trans k.inputs)
  subst b
  exact .intro rfl (.intro (congrArg Interface.exports (Interface.unique ..))
    (Prod.mk.inj (Except.ok.inj (r.writer.bound.symm.trans u.writer.bound))))

structure Verified (r : Review a) (impl proof wi wp : String) where
  caller : Caller r.caller r.writer impl proof
  writer : Provider r.writer wi wp
  closed : Linked caller writer

def Review.verify (r : Review a) (impl proof wi wp : String) :
    Except String (Verified r impl proof wi wp) := do
  let c <- checkCaller r.caller r.writer impl proof
  let v <- provide r.writer wi wp
  let .up linked <- link c v
  return .mk c v linked

end Gnosis.Verifier.Stream.Copy.Writer.Imported
