import Verifier.StreamBinding
import Verifier.StreamSpecification

/-! The stream interface depends only on reviewed source texts.
Resolving it establishes the policy and name checks. It does not
establish that a provider implements the claims. -/
namespace Gnosis.Verifier.Stream.Copy

structure Eligible (s : Specification) : Prop where
  sizes : 0 < s.capacity /\ s.capacity < 2^63 /\ 0 < s.limit /\ s.limit <= 2147483647
  execution : s.claims.any (fun c => c.post.isRun) = true
  policy : Policy.Equivalent s.policy

structure Interface (spec mapping : String) (dependencies : List String) where
  contracts : List Specification
  bindings : List Binding
  parsedSpec : parseSpecifications spec dependencies = .ok contracts
  parsedBinding : parseBindings mapping = .ok bindings
  uniqueNames : (bindings.map Binding.contract).Nodup
  specNames : (bindings.map Binding.contract).Perm (contracts.map Specification.name)
  eligible : forall s, List.Mem s contracts -> Eligible s

namespace Interface

def parse {A : Type} (role : String) (value : Except String A) :
    Except String { x : A // value = .ok x } :=
  match value with
  | .error msg => .error s!"{role}: {msg}"
  | .ok x => .ok (.mk x rfl)

private def check (s : Specification) : Except String (PLift (Eligible s)) := do
  if sizes : 0 < s.capacity /\ s.capacity < 2^63 /\ 0 < s.limit /\ s.limit <= 2147483647 then
    if hasRun : s.claims.any (fun c => c.post.isRun) = true then
      let .up policy <- Policy.check s.policy
      return .up (.mk sizes hasRun policy)
    else throw "a contract must specify execution"
  else throw "unsupported numeric bounds"

private def checkAll : (ss : List Specification) ->
    Except String (PLift (forall s, List.Mem s ss -> Eligible s))
  | [] => pure (.up (by intro s mem; cases mem))
  | s :: ss => do
    let .up first <- (check s).mapError (fun msg => s!"specification '{s.name}': {msg}")
    let .up more <- checkAll ss
    return .up (by
      intro t mem
      cases mem with
      | head => exact first
      | tail _ hit => exact more t hit)

def resolve (spec mapping : String) (deps : List String := []) :
    Except String (Interface spec mapping deps) := do
  let .mk ss specEq <- parse "spec" (parseSpecifications spec deps)
  let .mk bs bindEq <- parse "bind" (parseBindings mapping)
  let names := bs.map Binding.contract
  if uniqueNames : names.Nodup then
    if specNames : names.Perm (ss.map Specification.name) then
      let .up eligible <- checkAll ss
      return .mk ss bs specEq bindEq uniqueNames specNames eligible
    else throw "binding and specification names disagree: missing, duplicate or extra specification"
  else throw "duplicate contract name in binding file"

variable {spec mapping : String} {deps : List String}

def exports (i : Interface spec mapping deps) : List (Prod Binding Specification) :=
  i.bindings.flatMap fun b =>
    (i.contracts.filter (fun s => s.name == b.contract)).map (fun s => (b,s))

theorem exported (i : Interface spec mapping deps) (b : Binding) (s : Specification) :
    List.Mem (b,s) i.exports <->
      List.Mem b i.bindings /\ List.Mem s i.contracts /\ s.name = b.contract := by
  change Membership.mem i.exports (b,s) <-> Membership.mem i.bindings b /\
    Membership.mem i.contracts s /\ _
  simp [exports, and_assoc]
  grind

theorem covers (i : Interface spec mapping deps) (b : Binding) (hit : List.Mem b i.bindings) :
    exists s, List.Mem (b,s) i.exports /\ Eligible s := by
  have mem := i.specNames.mem_iff.mp (List.mem_map_of_mem (f := Binding.contract) hit)
  let .intro s (.intro found eq) := List.mem_map.mp mem
  exact .intro s (.intro ((i.exported ..).mpr (.intro hit (.intro found eq))) (i.eligible _ found))

theorem unique (i j : Interface spec mapping deps) : i = j := by
  have h := Except.ok.inj (i.parsedSpec.symm.trans j.parsedSpec)
  have k := Except.ok.inj (i.parsedBinding.symm.trans j.parsedBinding)
  cases i
  cases j
  cases h
  cases k
  rfl

end Interface
end Gnosis.Verifier.Stream.Copy
