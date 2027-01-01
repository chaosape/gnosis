import Language.Source
import Language.Equality
import Verifier.GuardObligations
import Verifier.LoopPeeling
import Verifier.ResourceModel
import Verifier.StreamInterface
import Verifier.StreamProof
import Verifier.CliTreeProof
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

def checkLemmas (defs : Definitions) (ctx : Context) :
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

/-- Retain the checked match. A new control rule must explain how to
recover its supported fragment and its path for every admitted session. -/
inductive ControlEvidence (p : Program) (cap : Nat) : Prop where
  | buffered {d : Strategy} {body : Stmt} {peel : Bool} :
      d.Laws p -> Fragment false d.block ->
      lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body) ->
      SameControl (mainWith d.block cap) (Peeling.target peel body) -> ControlEvidence p cap

theorem ControlEvidence.supported {p cap} (h : ControlEvidence p cap) : SupportedEntry p := by
  cases h with
  | buffered _ scope entry control =>
    exact .intro _ (.intro entry (Peeling.supported ((fragmentWith cap scope).transport control)))

theorem ControlEvidence.generated {p cap} (h : ControlEvidence p cap) (bound : cap < 2^63) :
    exists body watch, lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body) /\
      Fragment true body /\ annotated (Guards.decode p watch) (Guards.table (script body))
        p body (requests cap 2147483647) := by
  cases h with
  | @buffered d body peel ok scope entry control =>
    refine .intro body (.intro d.watch (.intro entry (.intro
      (Peeling.supported ((fragmentWith cap scope).transport control)) (Guards.certify ?_))))
    intro n cs code claim
    let .intro small (.intro io (.intro session eq)) := claim
    subst code
    exact Peeling.transferMarked (Control.bodyWith ok session bound small) control

theorem ControlEvidence.execution {p cap} (h : ControlEvidence p cap) (bound : cap < 2^63) :
    Execution p cap := by
  let .intro _ (.intro _ (.intro entry (.intro _ checked))) := h.generated bound
  intro _ _ io small session
  exact checked.2.path entry (.intro small (.intro io (.intro session rfl)))

def Obligation (p : Program) (cap : Nat) (post : Post) : Prop :=
  forall count calls io, count < 2147483647 -> Protocol.Admitted cap count calls io ->
    post.holds p cap count calls io

structure Checked (p : Program) (cap : Nat) (post : Post) : Prop where
  proved : Obligation p cap post
  control : post.isRun = true -> ControlEvidence p cap
  executionForm : forall arg code, post = .run arg code ->
    arg = .count /\ code = .choose (.atom 0) 1 0

theorem runStatus (count : Nat) (io : Result) :
    Int32.ofNat (Number.eval count io (.choose (.atom 0) 1 0)) = status io.failed := by
  cases h : io.failed <;> simp [Number.eval, Reason.Formula.holds, Result.values, status, h]

/-- Pure facts, descriptor order and the two SL sequents refer only to
the protocol. For an execution claim use the new entry's actual path. -/
theorem Checked.reuse {p q cap post} (h : Checked p cap post) (run : Execution q cap) :
    Obligation q cap post := by
  cases post with
  | run arg code =>
    let .intro a c := h.executionForm arg code rfl
    intro count cs io small session
    rw [Post.holds, a, c, runStatus]
    exact run count cs io small session
  | descriptors | path | assertion => exact h.proved

private theorem Checked.fixed {p cap} {post : Post} (pure : post.isRun = false)
    (ok : Obligation p cap post) : Checked p cap post where
  proved := ok
  control := by intro h; rw [pure] at h; contradiction
  executionForm := by intro _ _ eq; subst post; contradiction

/-- Specialize the library theorem to the actual typed entry and return codes.
This is an explicit proof rule, not a precondition on the four parsers. -/
private def checkControl (p : Program) {cap : Nat} (bound : cap < 2^63) (arg code : Number)
    (peel : Bool) (rule : String) (d : Strategy) (ok : d.Laws p) (scope : Fragment false d.block) :
    Except String (PLift (Checked p cap (.run arg code))) := do
  let some fn := lookupFunction p p.entry | throw "unknown function"
  if entry : lookupFunction p p.entry =
      some (.mk p.entry [("count",.i32)] .i32 fn.body) /\ SameControl (mainWith d.block cap) (Peeling.target peel fn.body) then
    if eq : arg = .count /\ code = .choose (.atom 0) 1 0 then
      have matchBody : ControlEvidence p cap := .buffered ok scope entry.1 entry.2
      return .up (.mk (by
        intro count cs io small session
        simp only [Post.holds, eq.1, eq.2]
        rw [runStatus]
        exact matchBody.execution bound count cs io small session) (fun _ => matchBody)
        (by intro _ _ same; cases same; exact eq))
    else throw s!"arguments or return codes disagree with {rule}"
  else throw s!"{rule} does not match the typed entry and capacity"

def bufferedCopy (p : Program) {cap : Nat} (bound : cap < 2^63) (arg code : Number)
    (peel : Bool := false) : Except String (PLift (Checked p cap (.run arg code))) := by
  apply checkControl p bound arg code peel "bufferedCopy" Strategy.standard (Strategy.reference p)
  exact writeFragment

def writeLoop (p : Program) {cap : Nat} (bound : cap < 2^63) (arg code : Number)
    (a : WriteCertificate.Proof) (peel : Bool) :
    Except String (PLift (Checked p cap (.run arg code))) := do
  let .up valid <- a.check
  checkControl p bound arg code peel "writeLoop" a.strategy (WriteCertificate.Proof.laws valid p)
    a.supported

def checkPost (p : Program) {cap : Nat} (bound : cap < 2^63)
    (ctx : Context) (key : String) (post : Post) (proof : Argument) :
    Except String (Prod Context (PLift (Checked p cap post))) := do
  match (dependent := true) post, proof with
  | .run arg code, .execution peel => return (ctx, <- bufferedCopy p bound arg code peel)
  | .run arg code, .writeLoop a peel => return (ctx, <- writeLoop p bound arg code a peel)
  | .descriptors, .descriptors =>
    return (ctx, .up (Checked.fixed rfl (fun _ _ _ _ session => session.descriptors)))
  | .path input output first last, .linear before after =>
    if eq : input = .var 0 /\ output = .var 1 then
      let .up left <- before.check first
      let .up right <- after.check last
      return (ctx, .up (Checked.fixed rfl (by
        intro count cs io _ session
        rw [eq.1, eq.2]
        have travel := ResourcePlan.travelFromSession
          (q := fun g h a => first.holds g h a /\ last.holds g h a)
          (fun g h a act => .intro (left g h a act) (right g h a act)) bound session
        exact (Resource.travel_iff.mp travel).2)))
    else throw "memorySteps requires the received and accepted histories"
  | .assertion f, arg =>
    let .up established <- checkFact ctx f arg
    return (ctx.add key f established, .up (Checked.fixed rfl (fun _ _ _ _ session => established session)))
  | _, _ => throw "proof rule does not establish this kind of claim"

def checkClaims {evidence : Post -> Prop}
    (step : Context -> String -> (post : Post) -> Argument ->
      Except String (Prod Context (PLift (evidence post))))
    (ctx : Context) (claims : List Claim) (proofs : List Discharge) :
    Except String (PLift (forall c, List.Mem c claims -> evidence c.post)) := do
  match (dependent := true) claims, proofs with
  | [], [] => return .up (by intro c mem; cases mem)
  | c :: cs, d :: ds =>
    if c.name != d.name then throw s!"expected proof of '{c.name}', found '{d.name}'"
    if ctx.facts.any (fun e => e.1 == c.name) then throw s!"shadowed proof '{c.name}'"
    let (next, .up first) <- (step ctx c.name c.post d.argument).mapError
      (fun msg => s!"obligation '{c.name}': {msg}")
    let .up more <- checkClaims step next cs ds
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
  control : ControlEvidence source contract.capacity
  reuse : forall p, Execution p contract.capacity -> contract.holds p

theorem VerifiedContract.supported {p s} (v : VerifiedContract p s) : SupportedEntry p :=
  v.control.supported

theorem VerifiedContract.execution {p s} (v : VerifiedContract p s) : Execution p s.capacity :=
  v.control.execution v.safeSizes.2.1

theorem VerifiedContract.correct {p s} (v : VerifiedContract p s) : s.holds p :=
  v.reuse p v.execution

private def checkContract (src : Program) (s : Specification) (audited : Eligible s) (d : Proof) :
    Except String (PLift (VerifiedContract src s)) := do
  let ctx <- checkLemmas s.definitions .empty d.lemmas
  let .up proved <- checkClaims (checkPost src audited.sizes.2.1) ctx s.claims d.claims
  have result : ControlEvidence src s.capacity := by
    let .intro c (.intro hit runs) := List.any_eq_true.mp audited.execution
    exact (proved c hit).control runs
  return .up (.mk audited.sizes audited.policy result (by
    intro p run n calls io small admitted c hit
    exact (proved c hit).reuse run n calls io (Nat.lt_of_lt_of_le small audited.sizes.2.2.2)
      ((audited.policy.iff_session ..).mp admitted).proves))

/-- Match whole blocks by name. Within each block the order of claims
still matters because later deductions can refer to earlier ones. -/
inductive Discharged (src : Program) (specs : List Specification) (proofs : List Proof)
    (b : Binding) : Prop where
  | intro (s : Specification) (d : Proof)
      (spec : List.Mem s specs) (certificate : List.Mem d proofs)
      (bound : s.name = b.contract) (proved : d.name = b.contract)
      (signature : b.signature src = some ([.i32], .i32))
      (verified : VerifiedContract (b.target src) s)

def named {A : Type} (items : List A) (key : A -> String) (name role : String) :
    Except String { x : A // List.Mem x items /\ key x = name } :=
  match h : items.find? (fun x => key x == name) with
  | none => .error s!"missing {role} '{name}'"
  | some x => .ok (.mk x (.intro (List.mem_of_find?_eq_some h)
      (eq_of_beq (List.find?_some (p := fun y => key y == name) h))))

private def checkBinding (src : Program) (specs : List Specification)
    (eligible : forall s, List.Mem s specs -> Eligible s) (proofs : List Proof)
    (b : Binding) : Except String (PLift (Discharged src specs proofs b)) := do
  let .mk s hs <- named specs Specification.name b.contract "specification"
  let .mk d hd <- named proofs Proof.name b.contract "proof"
  if sig : b.signature src = some ([.i32], .i32) then
    let .up correct <- checkContract (b.target src) s (eligible s hs.1) d
    return .up (.intro s d hs.1 hd.1 hs.2 hd.2 sig correct)
  else throw "expected a declared function of type i32 -> i32"

def checkBindings (src : Program) (specs : List Specification)
    (eligible : forall s, List.Mem s specs -> Eligible s) (proofs : List Proof) :
    (bs : List Binding) ->
    Except String (PLift (forall b, List.Mem b bs -> Discharged src specs proofs b))
  | [] => pure (.up (by intro b h; cases h))
  | b :: bs => do
    let .up first <- (checkBinding src specs eligible proofs b).mapError
      (fun msg => s!"binding '{b.contract}' to '{b.entry}': {msg}")
    let .up rest <- checkBindings src specs eligible proofs bs
    return .up (by
      intro x hit
      cases hit with
      | head => exact first
      | tail _ mem => exact rest x mem)

def hasCliClaims (spec : String) :=
  !((Gnosis.Verifier.Cli.Grammar.claims spec).toOption.getD []).isEmpty

/-- Exactly one named spec and proof for every binding, no unused blocks,
and at least one binding for each exported function. -/
structure Verified (impl spec mapping proof : String) (dependencies : List String)
    extends Interface spec mapping dependencies where
  source : Program
  certificates : List Proof
  parsedSource : Source.parseProgram impl = .ok source
  parsedProof : parseProofs proof (hasCliClaims spec) (Gnosis.Verifier.Cli.Grammar.executionNames spec)
    ((Exits.readSpec spec).toOption.join) = .ok certificates
  typed : checkProgram source = .ok ()
  proofNames : (bindings.map Binding.contract).Perm (certificates.map Proof.name)
  exports : (source.functions.map Function.name).Subset (bindings.map Binding.entry)
  checked : forall b, List.Mem b bindings -> Discharged source contracts certificates b

def Interface.verifyBody {spec mapping : String} {deps : List String} (i : Interface spec mapping deps)
    (impl proof : String) : Except String (Verified impl spec mapping proof deps) := do
  let .mk src srcEq <- Interface.parse "impl" (Source.parseProgram impl)
  let .mk ds proofEq <- Interface.parse "proof" (parseProofs proof (hasCliClaims spec) (Gnosis.Verifier.Cli.Grammar.executionNames spec)
    ((Exits.readSpec spec).toOption.join))
  let .mk _ typed <- Interface.parse "impl" (checkProgram src)
  if proofNames : (i.bindings.map Binding.contract).Perm (ds.map Proof.name) then
    if exports : src.functions.all (fun f => (i.bindings.map Binding.entry).contains f.name) then
      let .up checked <- checkBindings src i.contracts i.eligible ds i.bindings
      return .mk i src ds srcEq proofEq typed proofNames (by
        intro name mem
        let .intro f (.intro hit eq) := List.mem_map.mp mem
        subst name
        exact List.contains_iff_mem.mp (List.all_eq_true.mp exports f hit)) checked
    else throw "binding and implementation names disagree: unbound function"
  else throw "binding and proof names disagree: missing, duplicate or extra proof"

def Interface.verify {spec mapping : String} {deps : List String} (i : Interface spec mapping deps)
    (impl proof : String) : Except String (Verified impl spec mapping proof deps) := do
  discard (Gnosis.Verifier.Cli.Grammar.check spec none)
  i.verifyBody impl proof

def verify (impl spec mapping proof : String) (dependencies : List String := []) :
    Except String (Verified impl spec mapping proof dependencies) := do
  let audited <- Interface.resolve spec mapping dependencies
  audited.verify impl proof

theorem Verified.sound {impl spec mapping proof : String} {dependencies : List String} (v : Verified impl spec mapping proof dependencies) :
    Source.parseProgram impl = .ok v.source /\ parseSpecifications spec dependencies = .ok v.contracts /\
    parseBindings mapping = .ok v.bindings /\ parseProofs proof (hasCliClaims spec) (Gnosis.Verifier.Cli.Grammar.executionNames spec)
    ((Exits.readSpec spec).toOption.join) = .ok v.certificates /\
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

/-- An independently resolved export has the selected signature and the
same full contract in every checked provider of the reviewed inputs. -/
theorem Verified.provides {impl spec mapping proof : String} {dependencies : List String}
    (v : Verified impl spec mapping proof dependencies) (i : Interface spec mapping dependencies)
    {b : Binding} {s : Specification} (hit : List.Mem (b,s) i.exports) :
    b.signature v.source = some ([.i32], .i32) /\ VerifiedContract (b.target v.source) s := by
  rw [Interface.unique i v.toInterface] at hit
  let .intro found (.intro member selected) := (v.toInterface.exported ..).mp hit
  let .intro t _ ht _ bound _ sig ok := v.checked b found
  have eq := sameName (v.specNames.nodup_iff.mp v.uniqueNames) ht member (bound.trans selected.symm)
  subst t
  exact .intro sig ok

end Gnosis.Verifier.Stream.Copy
