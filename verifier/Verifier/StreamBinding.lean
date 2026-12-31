import Language.CliCommand

/-! Each binding names a contract and a stream function taking a path
count and returning a process status. Contracts may share a function. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language
open Gnosis.Language.Tokens

structure Binding where
  contract : String
  entry : String
  moduleName : String

private def binding (h : Header) : Parser Binding := do
  let contract <- h.contractName
  expect "="
  let (moduleName, entry) <- h.reference
  expect ":"
  expect "i32"
  expect "-"
  expect ">"
  expect "i32"
  return {contract, entry, moduleName}

def parseBindings := parseAll (do
  let h <- header
  discard Cli.bindingCommand
  let bs <- declarations "bind" (binding h)
  h.checkUses (bs.flatMap (fun b => [namespaceOf b.contract, b.moduleName]))
  return bs)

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
