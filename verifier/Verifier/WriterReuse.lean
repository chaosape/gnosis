import Verifier.WriterCall
import Verifier.StreamReplacement

/-! Reuse checked claims in memory. Each result is tied to the exact
resolved interface. Only a typed inline replacement for the library
caller is accepted. The old proof texts are absent from relink. -/
namespace Gnosis.Verifier.Stream.Copy.Writer
open Gnosis.Language

variable {spec mapping : String} {deps : List String} {i : Interface spec mapping deps}

/-- The caller proof requires only execution over the reviewed protocol. -/
def Client (i : Interface spec mapping deps) : Prop :=
  forall b s, List.Mem (b,s) i.exports ->
    forall p, Execution p s.capacity -> s.holds p

theorem client {impl proof : String} (v : Verified impl spec mapping proof deps) :
    Client v.toInterface :=
  fun _ _ hit => (v.provides _ hit).2.reuse

structure Connected (p : Program) (block : Stmt) (b : Binding) (s : Specification) : Prop where
  signature : b.signature p = some ([.i32], .i32)
  link : Link (b.target p) s.capacity block

structure Relinked (i : Interface spec mapping deps) (impl : String) (block : Stmt) where
  source : Program
  parsed : Source.parseProgram impl = .ok source
  typed : checkProgram source = .ok ()
  covered : (source.functions.map Function.name).Subset (i.bindings.map Binding.entry)
  links : forall b s, List.Mem (b,s) i.exports -> Connected source block b s
  proved : forall b s, List.Mem (b,s) i.exports -> Provides source b s

variable {block : Stmt} {impl : String} {p : Program}

theorem connect (use : Client i) (writer : Export block) {b s}
    (hit : List.Mem (b,s) i.exports) (link : Connected p block b s) :
    Provides p b s := by
  have size := (i.eligible s ((i.exported ..).mp hit).2.1).sizes
  have run : Execution (b.target p) s.capacity :=
    fun _ _ _ small session => link.link.path (writer.implements _) size.2.1 small session
  exact .mk link.signature (use b s hit _ run) (fun _ _ _ small trace =>
    link.link.boundary (writer.implements _) size.2.1 (Nat.lt_of_lt_of_le small size.2.2.2) trace)

private def matchEntry (p : Program) (block : Stmt) (scope : Fragment false block)
    (b : Binding) (s : Specification) : Except String (PLift (Connected p block b s)) := do
  let target := b.target p
  let some f := lookupFunction target target.entry | throw s!"missing entry '{b.entry}'"
  if sig : b.signature p = some ([.i32], .i32) /\
      lookupFunction target target.entry = some (.mk target.entry [("count", .i32)] .i32 f.body) then
    if same : SameControl (mainWith block s.capacity) (Peeling.target true f.body) then
      return .up (.mk sig.1 (.mk scope (.intro f.body (.intro true (.intro sig.2 same)))))
    else if plain : SameControl (mainWith block s.capacity) f.body then
      return .up (.mk sig.1 (.mk scope (.intro f.body (.intro false (.intro sig.2 plain)))))
    else throw s!"writer or caller mismatch at '{b.entry}'"
  else throw s!"incompatible entry signature at '{b.entry}'"

private def matchAll (p : Program) (block : Stmt) (scope : Fragment false block) :
    (xs : List (Prod Binding Specification)) ->
    Except String (PLift (forall b s, List.Mem (b,s) xs -> Connected p block b s))
  | [] => pure (.up (by intro _ _ h; cases h))
  | (b,s) :: rest => do
    let .up first <- matchEntry p block scope b s
    let .up more <- matchAll p block scope rest
    return .up (by
      intro x y hit
      cases hit with
      | head => exact first
      | tail _ h => exact more _ _ h)

def relink (i : Interface spec mapping deps) (use : Client i) (block : Stmt)
    (writer : Export block) (impl : String) : Except String (Relinked i impl block) := do
  let .mk src parsed <- Interface.parse "impl" (Source.parseProgram impl)
  let .mk _ typed <- Interface.parse "impl" (checkProgram src)
  if covered : src.functions.all (fun f => (i.bindings.map Binding.entry).contains f.name) then
    let .up links <- matchAll src block writer.scope i.exports
    return .mk src parsed typed (by
      intro name h
      let .intro f (.intro hit eq) := List.mem_map.mp h
      subst name
      exact List.contains_iff_mem.mp (List.all_eq_true.mp covered f hit))
      links (fun b s h => connect use writer h (links b s h))
  else throw "unbound function in replacement"

theorem Relinked.replacement {old proof : String} (v : Verified old spec mapping proof deps)
    (new : Relinked v.toInterface impl block) :
    Source.parseProgram impl = .ok new.source /\ checkProgram new.source = .ok () /\
      forall b s, List.Mem (b,s) v.toInterface.exports ->
        Provides v.source b s /\ Provides new.source b s :=
  .intro new.parsed (.intro new.typed
    (fun b s hit => .intro (v.provider hit) (new.proved b s hit)))

end Gnosis.Verifier.Stream.Copy.Writer
