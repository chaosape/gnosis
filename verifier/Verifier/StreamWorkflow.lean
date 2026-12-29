import Language.Source
import Language.Equality
import Verifier.EntryAgreement
import Verifier.StreamBinding
import Verifier.StreamSpecification
import Verifier.StreamProof
import Verifier.SessionElimination

/-! Parse four independent inputs, link names and check the submitted
derivations. No invocation fixtures or sampled inputs enter this interface. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

def Fact (f : Reason.Formula) : Prop :=
  forall {cap count cs r}, Protocol.Admitted cap count cs r -> Holds f r

def Established (h : Reason.Context) : Prop :=
  forall {cap count cs r}, Protocol.Admitted cap count cs r -> Reason.Valid r.values h

structure Context where
  facts : Reason.Context
  valid : Established facts

def Context.empty : Context := .mk [] (by intro _ _ _ _ _ _ mem; cases mem)

def Context.add (ctx : Context) (key : String) (f : Reason.Formula) (ok : Fact f) :
    Context := .mk ((key,f) :: ctx.facts) (by
  intro cap n cs r s e mem
  cases mem with
  | head => exact ok s
  | tail _ hit => exact ctx.valid s e hit)

def checkFact (ctx : Context) (f : Reason.Formula) : Argument -> Except String (PLift (Fact f))
  | .induction cases => do
    let .up d <- cases.check f
    return .up (fun s => s.closed d.closed)
  | .deduction e => do
    let .up d <- e.check ctx.facts f
    return .up (fun s => d.sound _ (ctx.valid s))
  | _ => .error "expected induction or a reasoning proof"

private def checkLemmas (defs : Definitions) (ctx : Context) :
    List Lemma -> Except String Context
  | [] => return ctx
  | l :: ls => do
    let key := l.proof.name
    if ctx.facts.any (fun e => e.1 == key) then throw s!"duplicate lemma '{key}'"
    let target <- predicateAt defs l.target
    let .up ok <- (checkFact ctx target l.proof.argument).mapError (fun msg => s!"lemma '{key}': {msg}")
    checkLemmas defs (ctx.add key target ok) ls

def Execution (p : Program) (cap : Nat) : Prop :=
  forall count calls io, count < 2147483647 -> Protocol.Admitted cap count calls io ->
    EntryPath p count calls (status io.failed)

def Obligation (p : Program) (cap : Nat) (post : Post) : Prop :=
  forall count calls io, count < 2147483647 -> Protocol.Admitted cap count calls io ->
    post.holds p cap count calls io

structure Checked (p : Program) (cap : Nat) (post : Post) : Prop where
  proved : Obligation p cap post
  execution : post.isRun = true -> SupportedEntry p /\ Execution p cap

/-- Specialize the library theorem to the actual typed entry and return codes.
This is an explicit proof rule, not a precondition on the four parsers. -/
def bufferedCopy (p : Program) {cap : Nat} (bound : cap < 2^63) (arg code : Number) :
    Except String (PLift (Checked p cap (.run arg code))) := do
  let some fn := lookupFunction p p.entry | throw "unknown function"
  if entry : lookupFunction p p.entry =
      some (.mk p.entry [("count",.i32)] .i32 fn.body) /\ SameControl (mainBody cap) fn.body then
    if eq : arg = .count /\ code = .choose (.atom 0) 1 0 then
      have run : Execution p cap := fun _ _ _ small session =>
        session.entryPath entry.1 entry.2 bound small
      return .up (.mk (by
        intro count cs io small session
        simp only [Post.holds, eq.1, eq.2]
        have result : Int32.ofNat (Number.eval count io (.choose (.atom 0) 1 0)) =
            status io.failed := by
          cases h : io.failed <;> simp [Number.eval, Reason.Formula.holds, Result.values, status, h]
        rw [result]
        exact run count cs io small session) (fun _ => .intro (.ofControl entry.1 entry.2) run))
    else throw "arguments or return codes disagree with bufferedCopy"
  else throw "bufferedCopy does not match the typed entry and capacity"

private def checkPost (p : Program) {cap : Nat} (bound : cap < 2^63)
    (ctx : Context) (key : String) (post : Post) (proof : Argument) :
    Except String (Prod Context (PLift (Checked p cap post))) := do
  match (dependent := true) post, proof with
  | .run arg code, .execution => return (ctx, <- bufferedCopy p bound arg code)
  | .descriptors, .descriptors =>
    return (ctx, .up (.mk (fun _ _ _ _ session => session.descriptors)
      (by intro hit; contradiction)))
  | .path input output first last, .linear before after =>
    if eq : input = .var 0 /\ output = .var 1 then
      let .up left <- before.check first
      let .up right <- after.check last
      return (ctx, .up (.mk (by
        intro count cs io _ session
        rw [eq.1, eq.2]
        exact session.memory (q := fun g h a => first.holds g h a /\ last.holds g h a)
          (fun g h a act => .intro (left g h a act) (right g h a act)) bound)
        (by intro hit; contradiction)))
    else throw "memorySteps requires the received and accepted histories"
  | .assertion f, arg =>
    let .up established <- checkFact ctx f arg
    return (ctx.add key f established, .up (.mk (fun _ _ _ _ session => established session)
      (by intro hit; contradiction)))
  | _, _ => throw "proof rule does not establish this kind of claim"

private def checkClaims (p : Program) {cap : Nat} (bound : cap < 2^63)
    (ctx : Context) (claims : List Claim) (proofs : List Discharge) :
    Except String (PLift (forall c, List.Mem c claims -> Checked p cap c.post)) := do
  match (dependent := true) claims, proofs with
  | [], [] => return .up (by intro c mem; cases mem)
  | c :: cs, d :: ds =>
    if c.name != d.name then throw s!"expected proof of '{c.name}', found '{d.name}'"
    if ctx.facts.any (fun e => e.1 == c.name) then throw s!"shadowed proof '{c.name}'"
    let (next, .up first) <- (checkPost p bound ctx c.name c.post d.argument).mapError
      (fun msg => s!"obligation '{c.name}': {msg}")
    let .up more <- checkClaims p bound next cs ds
    return .up (by
      intro x mem
      cases mem with
      | head => exact first
      | tail _ hit => exact more x hit)
  | c :: _, [] => throw s!"missing proof of '{c.name}'"
  | [], d :: _ => throw s!"unrequested proof '{d.name}'"

/-- A separate proof context is built for each contract. The selected
program uses the complete, unchanged function table. -/
structure VerifiedContract (source : Program) (contract : Specification) : Prop where
  safeSizes : 0 < contract.capacity /\ contract.capacity < 2^63 /\
    0 < contract.limit /\ contract.limit <= 2147483647
  coverage : Policy.Equivalent contract.policy
  supported : SupportedEntry source
  execution : Execution source contract.capacity
  correct : contract.holds source

private def checkContract (src : Program) (s : Specification) (d : Proof) :
    Except String (PLift (VerifiedContract src s)) := do
  if sizes : 0 < s.capacity /\ s.capacity < 2^63 /\
      0 < s.limit /\ s.limit <= 2147483647 then
    if hasRun : s.claims.any (fun c => c.post.isRun) = true then
      let .up policy <- Policy.check s.policy
      let ctx <- checkLemmas s.definitions .empty d.lemmas
      let .up proved <- checkClaims src sizes.2.1 ctx s.claims d.claims
      have result : SupportedEntry src /\ Execution src s.capacity := by
        let .intro c (.intro hit runs) := List.any_eq_true.mp hasRun
        exact (proved c hit).execution runs
      return .up (.mk sizes policy result.1 result.2 (by
        intro n calls io small admitted c hit
        exact (proved c hit).proved n calls io (Nat.lt_of_lt_of_le small sizes.2.2.2)
          ((policy.iff_session ..).mp admitted).proves))
    else throw "a contract must specify execution"
  else throw "unsupported numeric bounds"

/-- Match whole blocks by name. Within each block the order of claims
still matters because later deductions can refer to earlier ones. -/
inductive Discharged (src : Program) (specs : List Specification) (proofs : List Proof)
    (b : Binding) : Prop where
  | intro (s : Specification) (d : Proof)
      (spec : List.Mem s specs) (certificate : List.Mem d proofs)
      (bound : s.name = b.contract) (proved : d.name = b.contract)
      (signature : b.signature src = some ([.i32], .i32))
      (verified : VerifiedContract (b.target src) s)

private def named {A : Type} (items : List A) (key : A -> String) (name role : String) :
    Except String { x : A // List.Mem x items /\ key x = name } :=
  match h : items.find? (fun x => key x == name) with
  | none => .error s!"missing {role} '{name}'"
  | some x => .ok (.mk x (.intro (List.mem_of_find?_eq_some h)
      (eq_of_beq (List.find?_some (p := fun y => key y == name) h))))

private def parse {A : Type} (role : String) (value : Except String A) :
    Except String { x : A // value = .ok x } :=
  match value with
  | .error msg => .error s!"{role}: {msg}"
  | .ok x => .ok (.mk x rfl)

private def checkBinding (src : Program) (specs : List Specification) (proofs : List Proof)
    (b : Binding) : Except String (PLift (Discharged src specs proofs b)) := do
  let .mk s hs <- named specs Specification.name b.contract "specification"
  let .mk d hd <- named proofs Proof.name b.contract "proof"
  if sig : b.signature src = some ([.i32], .i32) then
    let .up correct <- checkContract (b.target src) s d
    return .up (.intro s d hs.1 hd.1 hs.2 hd.2 sig correct)
  else throw "expected a declared function of type i32 -> i32"

private def checkBindings (src : Program) (specs : List Specification) (proofs : List Proof) :
    (bs : List Binding) ->
    Except String (PLift (forall b, List.Mem b bs -> Discharged src specs proofs b))
  | [] => pure (.up (by intro b h; cases h))
  | b :: bs => do
    let .up first <- (checkBinding src specs proofs b).mapError
      (fun msg => s!"binding '{b.contract}' to '{b.entry}': {msg}")
    let .up rest <- checkBindings src specs proofs bs
    return .up (by
      intro x hit
      cases hit with
      | head => exact first
      | tail _ mem => exact rest x mem)

/-- Exactly one named spec and proof for every binding, no unused blocks,
and at least one binding for each exported function. -/
structure Verified (impl spec mapping proof : String) (dependencies : List String) where
  source : Program
  contracts : List Specification
  bindings : List Binding
  certificates : List Proof
  parsedSource : Source.parseProgram impl = .ok source
  parsedSpec : parseSpecifications spec dependencies = .ok contracts
  parsedBinding : parseBindings mapping = .ok bindings
  parsedProof : parseProofs proof = .ok certificates
  typed : checkProgram source = .ok ()
  uniqueNames : (bindings.map Binding.contract).Nodup
  specNames : (bindings.map Binding.contract).Perm (contracts.map Specification.name)
  proofNames : (bindings.map Binding.contract).Perm (certificates.map Proof.name)
  exports : (source.functions.map Function.name).Subset (bindings.map Binding.entry)
  checked : forall b, List.Mem b bindings -> Discharged source contracts certificates b

def verify (impl spec mapping proof : String) (dependencies : List String := []) :
    Except String (Verified impl spec mapping proof dependencies) := do
  let .mk src srcEq <- parse "impl" (Source.parseProgram impl)
  let .mk ss specEq <- parse "spec" (parseSpecifications spec dependencies)
  let .mk bs bindEq <- parse "bind" (parseBindings mapping)
  let .mk ds proofEq <- parse "proof" (parseProofs proof)
  let .mk _ typed <- parse "impl" (checkProgram src)
  let names := bs.map Binding.contract
  if uniqueNames : names.Nodup then
    if specNames : names.Perm (ss.map Specification.name) then
      if proofNames : names.Perm (ds.map Proof.name) then
        if exports : src.functions.all (fun f => (bs.map Binding.entry).contains f.name) then
          let .up checked <- checkBindings src ss ds bs
          return .mk src ss bs ds srcEq specEq bindEq proofEq typed uniqueNames specNames
            proofNames (by
              intro name mem
              let .intro f (.intro hit eq) := List.mem_map.mp mem
              subst name
              exact List.contains_iff_mem.mp (List.all_eq_true.mp exports f hit)) checked
        else throw "binding and implementation names disagree: unbound function"
      else throw "binding and proof names disagree: missing, duplicate or extra proof"
    else throw "binding and specification names disagree: missing, duplicate or extra specification"
  else throw "duplicate contract name in binding file"

theorem Verified.sound {impl spec mapping proof : String} {dependencies : List String} (v : Verified impl spec mapping proof dependencies) :
    Source.parseProgram impl = .ok v.source /\ parseSpecifications spec dependencies = .ok v.contracts /\
    parseBindings mapping = .ok v.bindings /\ parseProofs proof = .ok v.certificates /\
    checkProgram v.source = .ok () /\
    forall b, List.Mem b v.bindings -> b.signature v.source = some ([.i32], .i32) /\
      exists s, List.Mem s v.contracts /\ s.name = b.contract /\ s.holds (b.target v.source) := by
  refine .intro v.parsedSource (.intro v.parsedSpec (.intro v.parsedBinding
    (.intro v.parsedProof (.intro v.typed ?_))))
  intro b hit
  let .intro s _ mem _ name _ sig ok := v.checked b hit
  exact .intro sig (.intro s (.intro mem (.intro name ok.correct)))

private theorem sameName {ss : List Specification} {s t : Specification}
    (names : (ss.map Specification.name).Nodup)
    (hs : List.Mem s ss) (ht : List.Mem t ss) (eq : s.name = t.name) : s = t := by
  let .intro i (.intro hi si) := List.mem_iff_getElem.mp hs
  let .intro j (.intro hj tj) := List.mem_iff_getElem.mp ht
  have e : i = j := (names.getElem_inj (hi := by simpa using hi)
    (hj := by simpa using hj)).mp (by simpa only [List.getElem_map, si, tj] using eq)
  subst j
  exact si.symm.trans tj

/-- Every audited specification, including those out of binding order,
holds for its selected implementation. -/
theorem Verified.everyContract {impl spec mapping proof : String} {dependencies : List String}
    (v : Verified impl spec mapping proof dependencies) (s : Specification) (hs : List.Mem s v.contracts) :
    exists b, List.Mem b v.bindings /\ b.contract = s.name /\
      VerifiedContract (b.target v.source) s := by
  have mem := v.specNames.mem_iff.mpr (List.mem_map_of_mem (f := Specification.name) hs)
  let .intro b (.intro hit name) := List.mem_map.mp mem
  let .intro t _ ht _ bound _ _ ok := v.checked b hit
  have eq := sameName (v.specNames.nodup_iff.mp v.uniqueNames) ht hs (bound.trans name)
  subst t
  exact .intro b (.intro hit (.intro name ok))

end Gnosis.Verifier.Stream.Copy
