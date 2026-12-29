import Verifier.Predicates

/-! Resolve the reviewed specification sources without consulting the file
system. A dependency can export definitions, never extra client obligations
or proofs. Expansion captures the environment of the defining module. -/
namespace Gnosis.Verifier.Stream.Copy.Modules
open Gnosis.Language.Tokens

structure Source where
  info : Header
  body : List String

abbrev Exports := List (Prod String Definitions)

private def parseSource (text : String) : Except String Source := do
  let (info, body) <- splitHeader text
  return {info, body}

def finish {A : Type} (body : List String) (p : Parser A) : Except String A := do
  let (x, rest) <- p.run body
  if let first :: _ := rest then throw s!"trailing input at '{first}'"
  return x

/-- Qualified references are always available. Only uniquely exported
short names are available without qualification. -/
private def scope (env : Exports) (h : Header) : Except String Definitions := do
  let pairs <- h.imports.mapM fun ns => do
    let some ds := env.lookup ns | throw s!"missing import '{ns}'"
    return (ns, ds)
  let full := pairs.flatMap fun (ns, ds) =>
    ds.map fun d => {d with name := qualify ns d.name}
  let short := pairs.flatMap Prod.snd
  let unique := short.filter fun d => short.countP (fun e => e.name == d.name) == 1
  return full ++ unique

private def resolve : Nat -> List Source -> Exports -> Except String Exports
  | _, [], env => .ok env
  | 0, _ :: _, _ => .error "cyclic imports"
  | n+1, pending, env => do
    let some m := pending.find? (fun m =>
      m.info.imports.all (fun ns => env.any (fun e => e.1 == ns)))
      | throw s!"cyclic imports among {pending.map (fun m => m.info.ns)}"
    let visible <- scope env m.info
    let defs <- (finish m.body (PredicateParser.definitions visible)).mapError
      (fun msg => s!"namespace '{m.info.ns}': {msg}")
    let exports := defs.drop visible.length
    if exports.isEmpty then throw s!"empty library '{m.info.ns}'"
    resolve n (pending.filter (fun x => x.info.ns != m.info.ns)) ((m.info.ns, exports) :: env)

def load (text : String) (dependencies : List String) :
    Except String (Prod Source Definitions) := do
  let root <- parseSource text
  let libs <- dependencies.mapM parseSource
  let names := libs.map (fun m => m.info.ns)
  if names.contains "" then throw "imported specifications need a namespace"
  if Gnosis.Language.duplicateName (root.info.ns :: names) then throw "duplicate namespace"
  let imports := (root :: libs).flatMap (fun m => m.info.imports)
  for ns in imports do
    if ns != streamModule && !names.contains ns then throw s!"missing import '{ns}'"
  for ns in names do
    if !imports.contains ns then throw s!"unused library '{ns}'"
  let env <- resolve libs.length libs [(streamModule, library)]
  let visible <- if root.info.ns.isEmpty && root.info.imports.isEmpty then pure library
    else scope env root.info
  return (root, visible)

end Gnosis.Verifier.Stream.Copy.Modules
