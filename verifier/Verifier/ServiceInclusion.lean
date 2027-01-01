import Verifier.NamedTarget
import Verifier.SelectorUniversal
import Verifier.ScanWorkflow

/-! One transfer theorem for arbitrary typed entry services. A response
policy may depend on the entire prior interaction. Two runs may have
different lengths or issue different requests. They must agree only on
the answer to the same request after the same history. -/
namespace Gnosis.Verifier.Stream.File
open Gnosis.Language Gnosis.Compiler.Machine

def Compatible : List Compiler.Machine.Event -> List Compiler.Machine.Event -> Prop
  | a :: xs, b :: ys =>
    a.symbol = b.symbol -> a.args = b.args -> a.answer = b.answer /\ Compatible xs ys
  | _, _ => True

theorem compatibleSelf (es : List Compiler.Machine.Event) : Compatible es es := by
  induction es with
  | nil => exact True.intro
  | cons _ _ ih => exact fun _ _ => .intro rfl ih

/-- Neither the file requests nor its exit status occur in the
environment assumption. In particular an extra call is observable. -/
theorem determine {t : Trace Word} {xs ys : List Compiler.Machine.Event} {x y : Word}
    (done : t.follow xs = some (.done x)) (plan : Fits t ys y)
    (answers : Compatible xs ys) : xs = ys /\ x = y := by
  induction plan generalizing xs with
  | timeout => cases xs <;> simp [Trace.follow] at done
  | done =>
    cases xs with
    | nil => cases done; exact .intro rfl rfl
    | cons => contradiction
  | @ask sym args k w cs v _ ih =>
    cases xs with
    | nil => simp [Trace.follow] at done
    | cons a xs =>
      cases a with
      | mk s as r =>
        simp [Trace.follow] at done
        let .intro eq rest := answers done.1.1.symm done.1.2.symm
        change r = w at eq
        subst r
        let .intro same out := ih done.2 rest
        exact .intro (by rw [done.1.1,done.1.2,same]) out

def Completed (ir entry : String) (argc : Nat) (xs : List Compiler.Machine.Event) (w : Word) :=
  exists fuel, (IR.run ir entry [.w32 (Int32.ofNat argc).toBitVec] fuel).bind
    (fun t => t.follow xs) = some (.done w)

/-- At every budget the file follows the expected prefix or exhausts
the budget. Fits has no fault case. -/
def Safe (ir entry : String) (argc : Nat) (expected : List Compiler.Machine.Event) (w : Word) :=
  forall fuel, exists t, IR.run ir entry [.w32 (Int32.ofNat argc).toBitVec] fuel = some t /\
    Fits t expected w

/-- Once the finite environment supplies the replies, sufficiently
large budgets always finish. No fairness of an external device is inferred. -/
def Terminates (ir entry : String) (argc : Nat) (expected : List Compiler.Machine.Event) (w : Word) :=
  exists bound, forall fuel, bound <= fuel ->
    (IR.run ir entry [.w32 (Int32.ofNat argc).toBitVec] fuel).bind
      (fun t => t.follow expected) = some (.done w)

structure Included (ir entry : String) (argc : Nat) (expected : List Compiler.Machine.Event)
    (w : Word) : Prop where
  safety : Safe ir entry argc expected w
  progress : Terminates ir entry argc expected w
  unique : forall xs x, Completed ir entry argc xs x -> Compatible xs expected ->
    xs = expected /\ x = w

/-- The contract can be supplied by any entry proof. The same file works
for every argument count, read partition, allocation and failure choice. -/
def Transfers (p : Program) (ir : String) :=
  forall argc cs w, (exists bound, forall fuel, bound <= fuel ->
    (Lowering.start p argc fuel).follow (events cs) = some (.done w)) ->
      Included ir p.entry argc (events cs) w

theorem transfer {p : Program} {ir x : String} {body : Stmt}
    (out : checked p = .ok ir)
    (entry : lookupFunction p p.entry = some (.mk p.entry [(x,.i32)] .i32 body)) :
    Transfers p ir := by
  let .intro m (.intro printed (.intro name (.intro agree (.intro _
    (.intro sim (.intro flatSafe validEntry)))))) := Named.Flat.safeEntry out entry
  have cert := IR.certified printed flatSafe validEntry
  intro n cs w reach
  let .intro bound enough := reach
  have safe : Safe ir p.entry n (events cs) w := by
    intro fuel
    rw [<- name,cert.same]
    have below := (sim (Int32.ofNat n).toBitVec).backward fuel _ (Nat.le_max_left _ bound)
    rw [agree] at below
    exact .intro _ (.intro rfl (below.fits (enough _ (Nat.le_max_right ..))))
  refine .mk safe (.intro (Named.Flat.cost bound) ?_) ?_
  . intro fuel enoughFuel
    have forward := (sim (Int32.ofNat n).toBitVec).forward bound fuel enoughFuel
    rw [agree] at forward
    rw [<- name,cert.same]
    exact forward.complete (enough bound (Nat.le_refl _))
  . intro xs v done answers
    let .intro fuel actual := done
    let .intro tr (.intro file plan) := safe fuel
    rw [file] at actual
    exact determine actual plan answers

def Realizes (ir entry : String) (row : EntryCase) :=
  exists pre, Statement.Argv.Checks row.argv pre /\
    Included ir entry row.argv.words.length (events (pre ++ row.calls)) (.w32 row.status.toBitVec)

theorem Transfers.realizes {p : Program} {ir : String} {row : EntryCase}
    (h : Transfers p ir) (run : EntryCase.Realized p row) : Realizes ir p.entry row := by
  let .intro pre (.intro valid (.intro _ (.intro bound enough))) := run
  exact .intro pre (.intro valid (h _ _ _ (.intro bound (fun _ late => (enough _ late).2.1))))

/-- Use the same row and response policy in both interpretations.
This equality transports an entire specification, including occurrences
under arbitrary R connectives and domain quantifiers. -/
def Both (p : Program) (ir : String) (row : EntryCase) :=
  EntryCase.Realized p row /\ Realizes ir p.entry row

theorem Transfers.both {p : Program} {ir : String} (h : Transfers p ir) :
    Both p ir = EntryCase.Realized p :=
  funext fun _ => propext (.intro And.left (fun ok => .intro ok (h.realizes ok)))

theorem Transfers.family {p : Program} {ir : String} {f : EntryCase.Family}
    (h : Transfers p ir) (holds : f.Holds p) :
    forall a, List.Mem a f.inputs -> forall argv, a.Matches argv ->
      Realizes ir p.entry (f.atInput argv) /\
      OutputTrace.Guarantee f.calls /\
      exists dev, ServiceTrace.Buffer WindowAdapter.ceiling f.calls dev /\
        forall i, Gnosis.Libraries.Memory.lookup dev.heap i = none := by
  intro a hit argv good
  let .intro run legal := holds a hit argv good
  exact .intro (h.realizes run) (.intro legal.2.1 legal.resources)

open Gnosis.Prover.Reasoning

/-- Preserve every connective, including implications and disjunctions.
No atom can be promoted to a standalone claim merely because it occurs
in a formula. -/
theorem strengthen {A : Type} {t : Ground.Theory A} {P Q : A -> Prop}
    (valid : Ground.Supported (t.meaning P) t.claims) (lift : forall a, P a -> Q a) :
    Ground.Supported (t.meaning (fun a => P a /\ Q a)) t.claims := by
  have eq : (fun a => P a /\ Q a) = P := funext fun a =>
    propext (.intro And.left (fun h => .intro h (lift a h)))
  rw [eq]
  exact valid

def Execution (p : Program) (ir : String) (f : EntryCase.Family) :=
  forall a, List.Mem a f.inputs -> forall argv, a.Matches argv ->
    Realizes ir p.entry (f.atInput argv) /\
    OutputTrace.Guarantee f.calls /\
    exists dev, ServiceTrace.Buffer WindowAdapter.ceiling f.calls dev /\
      forall i, Gnosis.Libraries.Memory.lookup dev.heap i = none

def Claims (p : Program) (ir : String) (t : EntryCase.Theory) :=
  Ground.Supported (t.meaning (fun f => f.Holds p /\ Execution p ir f)) t.claims

theorem Transfers.claims {p : Program} {ir : String} {t : EntryCase.Theory}
    (h : Transfers p ir) (ok : Ground.Supported (t.meaning (EntryCase.Family.Holds p)) t.claims) :
    Claims p ir t := strengthen ok (fun _ => h.family)

/-- Retain the original execution theorems and independently discharge
the same R conclusions with physical registry cleanup at every atom. -/
def WithRegistry (p : Program) (ir : String) (t : EntryCase.Theory) :=
  Claims p ir t /\ Ground.Supported (t.meaning fun f =>
    (f.Holds p /\ EntryCase.recovered f) /\ Execution p ir f) t.claims

theorem Transfers.withRegistry {p : Program} {ir : String} {t : EntryCase.Theory}
    {o : Ground.Outline} (h : Transfers p ir)
    (c : Ground.Certified t (EntryCase.Family.Holds p) o)
    (extra : Ground.Supported (t.meaning fun f => f.Holds p /\ EntryCase.recovered f) c.ctx) :
    WithRegistry p ir t :=
  .intro (h.claims c.sound) (strengthen (c.paired extra) (fun _ ok => h.family ok.1))

theorem checkedClaims {impl spec binding proof ir : String}
    (v : Executions.Verified impl spec binding proof) (out : v.emit = .ok ir) :
    Claims v.source ir v.contract.theory := by
  let .intro _ (.intro _ lookup) := v.entry
  exact (transfer out lookup).claims v.conclusions

end Gnosis.Verifier.Stream.File

namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language

theorem Emitted.transfers {impl spec binding proof : String} {provider : Option Cli.Library}
    {v : Verified impl spec binding proof provider} (e : Emitted v) :
    File.Transfers v.source e.ir := by
  have h := v.exactLoop
  unfold selected at h
  split at h
  . rename_i name arg body entry
    have f := List.find?_some entry
    change (name == "gnosis_main") = true at f
    have eq := eq_of_beq f
    subst name
    apply File.transfer e.emitted (x := arg) (body := body)
    rw [v.named.2]
    exact entry
  . contradiction

theorem Emitted.executionClaims {impl spec binding proof : String} {provider : Option Cli.Library}
    {v : Verified impl spec binding proof provider} (e : Emitted v) :
    File.Claims v.source e.ir v.examples.theory := e.transfers.claims v.examples.conclusions

open Gnosis.Prover.Reasoning

variable {impl spec binding proof : String} {lib : Cli.Library} {cmd : Cli.Command}
    {v : Verified impl spec binding proof (some lib)}

theorem Emitted.filePaths (e : Emitted v) {plan : Paths.Plan}
    (command : v.command = some cmd) (declared : v.contract.paths = some plan) :
    Ground.Supported (plan.theory.meaning
      (Paths.HoldsUsing (File.Both v.source e.ir) v.contract.spec plan spec lib cmd))
      plan.theory.claims := by
  rw [e.transfers.both]
  exact (e.pathClaims command declared).2.2.2

theorem Emitted.fileFold (e : Emitted v) {plan : Fold.Contract}
    (command : v.command = some cmd) (declared : v.contract.fold = some plan) :
    Ground.Supported (plan.theory.meaning
      (Fold.HoldsUsing (File.Both v.source e.ir) v.contract.spec spec lib cmd))
      plan.theory.claims := by
  rw [e.transfers.both]
  exact (e.foldClaims command declared).2.2.2

theorem Emitted.fileExits (e : Emitted v) {plan : Exits.Contract}
    (command : v.command = some cmd) (declared : v.contract.exits = some plan) :
    Ground.Supported (plan.meaning
      (Exits.HoldsUsing (File.Both v.source e.ir) spec lib cmd)) plan.claims := by
  rw [e.transfers.both]
  exact (e.exitClaims command declared).2.2

end Gnosis.Verifier.Stream.Scan

namespace Gnosis.Verifier.CliCopy
open Gnosis.Language Gnosis.Verifier.Stream Gnosis.Compiler.Machine
open Gnosis.Libraries.Arguments (View)

variable {li ls lb lp impl spec mapping proof : String}
  {v : Cli.Verified li ls lb lp} {deps : List String} {c : Checked v impl spec mapping proof deps}

theorem Emitted.transfers (e : Emitted c) : File.Transfers c.application e.ir :=
  File.transfer e.compiled c.route.driver

theorem Emitted.executionClaims (e : Emitted c) :
    File.Claims c.application e.ir c.examples.theory := e.transfers.claims c.examples.conclusions

theorem Emitted.fileExits (e : Emitted c) {cmd : Cli.Command} {plan : Exits.Contract}
    (command : c.inputs.command = some cmd) (declared : c.exits.plan = some plan) :
    Gnosis.Prover.Reasoning.Ground.Supported
      (plan.meaning (Exits.ViaSelectorUsing (File.Both c.application e.ir) c.program spec cmd))
      plan.claims := by
  rw [e.transfers.both]
  exact (e.exitClaims command declared).2.2

theorem Emitted.session (e : Emitted c) {argv : View} {reads cs : Calls} {first : Int32}
    {n : Nat} {r : Copy.Result} (ok : MainRun c.application argv reads first n cs r) :
    File.Included e.ir c.application.entry argv.words.length
      (events (reads ++ Cli.Driver.shift first (Int32.ofNat n) :: cs))
      (.w32 (Copy.status r.failed).toBitVec) :=
  e.transfers _ _ _ ok.2.2.exactTrace

end Gnosis.Verifier.CliCopy
