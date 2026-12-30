import Verifier.WriterInterface
import Verifier.WriterReuse

/-! A checked open caller. It has no writer implementation or writer
proof. Its execution obligations are conditional on a named service. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Imported
open Gnosis.Language

private def Conditional (cap : Nat) (post : Post) : Prop :=
  forall p, Execution p cap -> Obligation p cap post

private def step (name : String) (src : Program) {cap : Nat} (bound : cap < 2^63)
    (ctx : Context) (key : String) (post : Post) (arg : Argument) :
    Except String (Prod Context (PLift (Conditional cap post))) := do
  match (dependent := true) post with
  | .run n code =>
    let .copyWith ref := arg | throw "expected copyWith and an imported contract"
    if ref != name then throw s!"expected imported writer contract '{name}'"
    if eq : n = .count /\ code = .choose (.atom 0) 1 0 then
      return (ctx, .up (by
        intro p run count cs io small session
        rw [Post.holds, eq.1, eq.2, runStatus]
        exact run count cs io small session))
    else throw "copyWith requires the path count and status 1 on failure, 0 on success"
  | other =>
    let (next, .up checked) <- checkPost src bound ctx key other arg
    return (next, .up (fun _ run => checked.reuse run))

structure OpenEntry (p : Program) (t : Target) (b : Binding) (s : Specification) : Prop where
  moduleEq : b.moduleName = p.moduleName
  entry : Entry (b.target p) t .unresolved s.capacity
  claims : forall q, Execution q s.capacity -> s.holds q

private def checkEntry (src : Program) (name : String) (t : Target) (ds : List Proof)
    (b : Binding) (s : Specification) (eligible : Eligible s) :
    Except String (PLift (OpenEntry src t b s)) := do
  let .mk d _ <- named ds Proof.name b.contract "proof"
  if same : b.moduleName = src.moduleName then
    if entry : lookupFunction src b.entry =
        some (.mk b.entry [("count", .i32)] .i32 (entryBody t .unresolved s.capacity)) then
      let ctx <- checkLemmas s.definitions .empty d.lemmas
      let .up proved <- checkClaims (step name (b.target src) eligible.sizes.2.1) ctx s.claims d.claims
      return .up (.mk same entry (by
        intro q run n cs io small admitted c hit
        exact (proved c hit) q run n cs io (Nat.lt_of_lt_of_le small eligible.sizes.2.2.2)
          ((eligible.policy.iff_session ..).mp admitted).proves))
    else throw s!"'{b.entry}' does not match the checked caller, signature or capacity"
  else throw "wrong caller namespace"

private def checkEntries (src : Program) (name : String) (t : Target) (ds : List Proof) :
    (xs : List (Prod Binding Specification)) -> (forall b s, List.Mem (b,s) xs -> Eligible s) ->
    Except String (PLift (forall b s, List.Mem (b,s) xs -> OpenEntry src t b s))
  | [], _ => pure (.up (by intro _ _ h; cases h))
  | (b,s) :: rest, eligible => do
    let .up first <- checkEntry src name t ds b s (eligible b s (.head _))
    let .up more <- checkEntries src name t ds rest (fun x y h => eligible x y (.tail _ h))
    return .up (by
      intro x y hit
      cases hit with
      | head => exact first
      | tail _ h => exact more _ _ h)

variable {spec mapping ws wm impl proof : String} {deps : List String}
  {i : Interface spec mapping deps} {w : Signature ws wm}

structure Caller (i : Interface spec mapping deps) (w : Signature ws wm) (impl proof : String) where
  source : Program
  certificates : List Proof
  parsed : ML.parseOpen [target w.symbol] impl = .ok source
  evidence : parseProofs proof = .ok certificates
  proofNames : (i.bindings.map Binding.contract).Perm (certificates.map Proof.name)
  covered : (source.functions.map Function.name).Subset (i.bindings.map Binding.entry)
  bound : List.Mem source.entry (i.bindings.map Binding.entry)
  entries : forall b s, List.Mem (b,s) i.exports -> OpenEntry source (target w.symbol) b s

def checkCaller (i : Interface spec mapping deps) (w : Signature ws wm) (impl proof : String) :
    Except String (Caller i w impl proof) := do
  let .mk src parsed <- Interface.parse "caller" (ML.parseOpen [target w.symbol] impl)
  let .mk ds ev <- Interface.parse "caller proof" (parseProofs proof)
  if (i.bindings.map Binding.contract).contains w.name then throw "circular contract dependency"
  if names : (i.bindings.map Binding.contract).Perm (ds.map Proof.name) then
    if covered : src.functions.all (fun f => (i.bindings.map Binding.entry).contains f.name) then
      if bound : (i.bindings.map Binding.entry).contains src.entry then
        let .up entries <- checkEntries src w.name (target w.symbol) ds i.exports
          (fun b s h => i.eligible s ((i.exported ..).mp h).2.1)
        return .mk src ds parsed ev names (by
          intro name h
          let .intro f (.intro hit eq) := List.mem_map.mp h
          subst name
          exact List.contains_iff_mem.mp (List.all_eq_true.mp covered f hit))
          (List.contains_iff_mem.mp bound) entries
      else throw "unbound caller entry"
    else throw "missing caller binding"
  else throw "caller proof names do not match the binding"

theorem Caller.client (c : Caller i w impl proof) : Client i :=
  fun b s hit => (c.entries b s hit).claims

end Gnosis.Verifier.Stream.Copy.Writer.Imported
