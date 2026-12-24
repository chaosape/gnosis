import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson

namespace Lucifer.Certificate
open Lean

/-- Shared ASCII input boundary for the independent certificate formats. -/
def readAscii {a : Type} [FromJson a] (source : String) : Except String a := do
  if !source.toList.all (fun c => c.toNat < 128) then
    throw "certificate input must be ASCII"
  let json <- Json.parse source
  fromJson? json

end Lucifer.Certificate
