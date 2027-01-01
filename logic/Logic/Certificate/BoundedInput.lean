/-! Transport limits apply before decimal conversion and prefix tree
decoding. They do not bound the cost of beta/eta conversion. -/
namespace Logic.Certificate.Input

def maxBytes : Nat := 8388608
def maxTokens : Nat := 1048576
def maxDepth : Nat := 512
def maxDigits : Nat := 10

-- Parse only the tree shape here. The checked decoders still decide
-- exact syntax, expected types, proof obligations and complete consumption.
def checkBudget (s : String) : Except String Unit := do
  let mut count := 0
  let mut pending : List Nat := [0]
  for part in s.splitOn " " do
    count := count + 1
    if count > maxTokens then throw "token limit exceeded"
    let atom := part.trimAsciiEnd
    if atom.utf8ByteSize > maxDigits then throw "decimal token limit exceeded"
    match pending with
    | [] => pure ()
    | h :: t =>
      if h > maxDepth then throw "tree depth limit exceeded"
      pending := if atom == "0".toSlice then (h+1) :: (h+1) :: t else t

def readBounded (path : System.FilePath) (wire : Bool) : IO String :=
  IO.FS.withFile path .read fun h => do
    let mut data := ByteArray.empty
    repeat
      let chunk <- h.read 65536
      if chunk.size == 0 then break
      if data.size + chunk.size > maxBytes then throw (IO.userError "file size limit exceeded")
      data := data ++ chunk
    let some s := String.fromUTF8? data | throw (IO.userError "invalid UTF-8")
    if wire then
      if let .error msg := checkBudget s then throw (IO.userError msg)
    return s

end Logic.Certificate.Input
