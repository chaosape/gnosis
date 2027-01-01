import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson

namespace Logic.Certificate
open Lean

/-- Shared ASCII input boundary for the independent certificate formats. -/
def readAscii {a : Type} [FromJson a] [ToJson a] (source : String) : Except String a := do
  if !source.toList.all (fun c => c.toNat < 128) then
    throw "certificate input must be ASCII"
  let json <- Json.parse source
  let value : a <- fromJson? json
  -- Derived decoders ignore unknown fields. Require exact structured data,
  -- while retaining insignificant whitespace and object key order.
  if json != toJson value then throw "unexpected or noncanonical certificate fields"
  return value

end Logic.Certificate
