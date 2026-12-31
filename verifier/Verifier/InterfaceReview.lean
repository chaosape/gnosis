import Lean.Data.Json
import Verifier.StreamInterface

/-! Optional generated metadata for human review and makefile builds.
The comparison checks the exact texts and the rendered export list.
A reviewed file must come from a trusted location. It cannot substitute
for a proof or grant approval to itself. -/
namespace Gnosis.Verifier.Stream.Copy.Interface
open Lean (Json toJson)

structure Inputs where
  specification : String
  binding : String
  dependencies : List String
  deriving DecidableEq, Lean.ToJson, Lean.FromJson

variable {spec mapping : String} {deps : List String}

private def summary (b : Binding) (s : Specification) : Json :=
  Json.mkObj [("contract", toJson s.name), ("module", toJson b.moduleName), ("entry", toJson b.entry),
    ("signature", toJson "i32 -> i32"), ("argument", toJson "path count"),
    ("result", toJson "process status"), ("capacity", toJson s.capacity),
    ("countLessThan", toJson s.limit), ("obligations", toJson (s.claims.map Claim.name))]

def metadata (i : Interface spec mapping deps) : Json :=
  let entries := i.exports.map (fun (b,s) => summary b s)
  Json.mkObj [("format", toJson "gnosis-stream-interface-1"),
    ("exports", toJson entries), ("inputs", toJson (Inputs.mk spec mapping deps))]

def render (i : Interface spec mapping deps) : String :=
  i.metadata.pretty ++ "\n"

def readInputs (text : String) : Except String Inputs := do
  let obj <- Json.parse text
  obj.getObjValAs? Inputs "inputs"

structure Matches (i : Interface spec mapping deps) (text : String) : Prop where
  inputs : readInputs text = .ok (.mk spec mapping deps)
  canonical : text = render i

/-- Keep the exact submitted texts and the human-readable summary in
sync. A changed declaration cannot pass by changing its provider too. -/
def compareSnapshot (expected : Inputs) (canonical text : String) :
    Except String (PLift (readInputs text = .ok expected /\ text = canonical)) := do
  let .mk inputs eq <- parse "interface" (readInputs text)
  if same : inputs = expected then
    if exactText : text = canonical then
      return .up (.intro (by rw [eq, same]) exactText)
    else throw "interface metadata differs from the resolved exports"
  else throw "reviewed specification, binding or dependency text has changed"

def compareReview (i : Interface spec mapping deps) (text : String) :
    Except String (PLift (Matches i text)) := do
  let .up ok <- compareSnapshot (.mk spec mapping deps) (render i) text
  return .up (.mk ok.1 ok.2)

theorem Matches.same {other bind : String} {libs : List String} {text : String}
    {i : Interface spec mapping deps} {j : Interface other bind libs}
    (h : Matches i text) (k : Matches j text) :
    spec = other /\ mapping = bind /\ deps = libs /\ i.exports = j.exports := by
  have eq := Inputs.mk.inj (Except.ok.inj (h.inputs.symm.trans k.inputs))
  let .intro a (.intro b c) := eq
  subst other bind libs
  exact .intro rfl (.intro rfl (.intro rfl (congrArg exports (unique i j))))

end Gnosis.Verifier.Stream.Copy.Interface
