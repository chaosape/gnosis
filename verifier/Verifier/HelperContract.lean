import Verifier.HelperSchedule
import Verifier.StreamBinding

/-! One proof per reviewed helper, independent of the callers. R
establishes each exported contract. Import its result into symbolic
execution without replaying the body in the caller. -/
namespace Gnosis.Verifier.Stream.Helpers
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning
open Symbolic

structure Body where
  target : Target
  code : Stmt

def resolve (p : Program) (bs : List Binding) (d : Contract) : Option Body := do
  let b <- bs.find? (fun b => b.contract == qualify p.moduleName d.name)
  guard (b.moduleName == p.moduleName && b.entry != p.entry)
  let some (.mk name ps .i32 code) := lookupFunction p b.entry | none
  guard (name == b.entry)
  match d.args, ps with
  | .unary _, [(x,.i32)] => return .mk (.mk name x none) code
  | .binary .., [(x,.i64),(y,.i64)] => return .mk (.mk name x (some y)) code
  | _, _ => none

def Executes (p : Program) (d : Contract) (f : Body) (b : Branch) :=
  forall a rest, Runs p f.code
    (f.target.frame (d.args.left.val (world a)) (d.args.right.val (world a)))
    (instantiate a b.script ++ rest) (.returned (.i32 b.status)) rest

structure Valid (p : Program) (d : Contract) (f : Body) (b : Branch) : Prop where
  covered : forall a, ProtocolLoop.Covered (d.graph a) "in" [] (instantiate a b.script)
  output : forall a, OutputTrace.Guarantee (instantiate a b.script)
  framed : Checked d.pre b.script b.post
  executes : Executes p d f b
  scope : Statement.Supported f.code

def Contract.admits (d : Contract) (a : Actuals) :=
  a.map Prod.fst = d.args.names /\ Legal (ids a d.pre)

def Contract.InhabitedInputs (d : Contract) :=
  d.instances.isEmpty = false /\ Every d.instances d.admits

def Holds (p : Program) (bs : List Binding) (d : Contract) :=
  exists f, resolve p bs d = some f /\ d.branches.isEmpty = false /\
    d.InhabitedInputs /\ Every d.branches (Valid p d f)

private def checkBranch (p : Program) (d : Contract) (f : Body) (b : Branch) :
    Except String (PLift (Valid p d f b)) := do
  let .up covers <- coverage d [] b.script
  let .up good <- Pool.outputValid (instantiate [] b.script)
  let .up frame <- checkEffects b.post d.pre b.script
  if supported : Statement.accepts f.code then
    let g := formals f.target d.args.left d.args.right
    let .mk (.done (.lit (.i32 status))) [.suffix] run <-
      derive p [] Silent.skip 512 g (events b.script ++ [.suffix]) f.code
      | throw s!"expected an exact return in helper case {d.name}.{b.name}"
    if eq : status = b.status then
      return .up (.mk covers (output good) frame (by
        subst status
        intro a rest
        have proof := run (Silent.localWorld (world a) (.mk []) rest)
          (fun _ h => nomatch h) (Silent.empty ..)
        have eqTrace : calls (Silent.localWorld (world a) (.mk []) rest) (events b.script) =
            instantiate a b.script := by
          exact events_calls ..
        rw [append,eqTrace] at proof
        simp only [calls,List.append_nil] at proof
        have same : Symbolic.frame (Silent.localWorld (world a) (.mk []) rest) g =
            f.target.frame (d.args.left.val (world a)) (d.args.right.val (world a)) := by
          rw [Silent.fixed]
          unfold g formals Target.frame
          cases f.target.second <;> rfl
        rw [same] at proof
        exact proof) ((Statement.accepts_iff _).mp supported))
    throw s!"wrong return for helper case {d.name}.{b.name}"
  throw "unsupported helper body"

private def actuals (d : Contract) (a : Actuals) : Except String (PLift (d.admits a)) := do
  if ok : a.map Prod.fst = d.args.names /\ (ids a d.pre).Nodup /\
      (ids a d.pre).all (fun i => 0 < i && i < 2^63) = true then
    return .up ok
  throw s!"expected distinct positive handles for {d.name}"

def verify (p : Program) (bs : List Binding) (d : Contract) :
    Except String (PLift (Holds p bs d)) := do
  match hit : resolve p bs d with
  | none => throw s!"missing helper binding for {d.name}"
  | some f =>
    if ok : d.branches.isEmpty = false /\ d.instances.isEmpty = false then
      let .up live <- checkAll (actuals d) d.instances
      let .up checks <- checkAll (checkBranch p d f) d.branches
      return .up (.intro f (.intro hit (.intro ok.1 (.intro (.intro ok.2 live) checks))))
    throw s!"invalid helper declaration {d.name}"

def theory (ds : List Contract) : Ground.Theory Contract :=
  .mk (ds.map (fun d => (d.name,d))) (ds.zipIdx.map (fun r => (r.1.name,.atom r.2)))

variable {p : Program} {bs : List Binding} {ds : List Contract} {o : Ground.Outline}

abbrev Certified (p : Program) (bs : List Binding) (ds : List Contract) (o : Ground.Outline) :=
  Ground.Certified (theory ds) (Holds p bs) o

theorem exported (cert : Certified p bs ds o) : Every ds (Holds p bs) := by
  intro d mem
  let .intro i atIndex := List.mem_iff_getElem?.mp mem
  have claim : List.Mem (d.name,Form.atom i) (theory ds).claims := by
    apply List.mem_iff_getElem?.mpr
    exact .intro i (by simp [theory,List.getElem?_zipIdx,atIndex])
  have fact := cert.sound _ claim
  change (theory ds).meaning (Holds p bs) i at fact
  simpa [Ground.Theory.meaning,theory,atIndex] using fact

def rules (cert : Certified p bs ds o) : Rules p :=
  ds.attach.flatMap fun (r : {x // Membership.mem ds x}) =>
    match h : resolve p bs r.val with
    | none => []
    | some f =>
      r.val.instances.attach.flatMap fun (a : {x // Membership.mem r.val.instances x}) =>
        r.val.branches.attach.map fun (b : {x // Membership.mem r.val.branches x}) =>
          have ready : r.val.admits a.val /\ Valid p r.val f b.val := by
            let .intro g (.intro eq (.intro _ (.intro inputs all))) := exported cert _ r.property
            rw [h] at eq
            cases eq
            exact .intro (inputs.2 _ a.property) (all _ b.property)
          let w := world a.val
          let call := CallRule.mk (p := p) (r.val.key a.val b.val) f.target f.code
            (r.val.args.left.val w) (r.val.args.right.val w) (instantiate a.val b.val.script)
            b.val.status (ready.2.executes a.val)
          Rule.mk call (ids a.val r.val.pre) (ids a.val b.val.post)
            (ready.2.framed a.val ready.1.2)

end Gnosis.Verifier.Stream.Helpers
