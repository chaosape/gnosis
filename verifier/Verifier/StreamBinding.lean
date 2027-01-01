import Language.Tokens

/-! Entry bindings take a path count. The execution workflow can also
select the binary helper signature for specific reviewed contracts. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language
open Gnosis.Language.Tokens

structure Binding where
  contract : String
  entry : String
  moduleName : String

private def binding (binary : String -> Bool) (h : Header) : Parser Binding := do
  let contract <- h.contractName
  expect "="
  let (moduleName, entry) <- h.reference
  expect ":"
  if binary contract then expectWords "i64 -> i64 -> i32"
  else expectWords "i32 -> i32"
  return {contract, entry, moduleName}

def parseWithSignatures (binary : String -> Bool) := parseAll (do
  let h <- header
  let bs <- declarations "bind" (binding binary h)
  h.checkUses (bs.flatMap (fun b => [namespaceOf b.contract, b.moduleName]))
  return bs)

def parseBindings := parseWithSignatures (fun _ => false)

def parseBinding (text : String) : Except String Binding := do
  let [b] <- parseBindings text | throw "expected one binding"
  return b

/-- Invoke this function in the original function table. -/
def Binding.target (b : Binding) (source : Program) : Program :=
  { source with entry := b.entry }

def Binding.signature (b : Binding) (source : Program) : Option (Prod (List Ty) Ty) :=
  if b.moduleName == source.moduleName then
    (lookupFunction source b.entry).map (fun fn => (fn.params.map Prod.snd, fn.result))
  else none

end Gnosis.Verifier.Stream
