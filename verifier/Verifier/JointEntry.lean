import Verifier.PathWitness
import Verifier.EntryAgreement
import Verifier.StreamDescriptors

/-! The joint R statement has one session, one entry request and one
descriptor trace. The R existential in PathWitness.goal chooses a common
path for the two SL control queries. Lean supplies only the typed function
lookup and tables of independently checked local steps and states. -/
namespace Gnosis.Verifier.Stream.Copy.Joint
open Gnosis.Language Gnosis.Language.ProgramLogic Gnosis.Libraries
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (encode read)
open Execution.Evidence (Table)
open Flow.PathWitness (number separates)

def result : EvalResult -> Object.Data
  | .continued env => Object.taggedCode 0 (envCode env.locals)
  | .returned v => Object.taggedCode 1 (valueCode v)

def point (x : Point) : Object.Data := .fork (result x.1) (Embedded.calls x.2)

private theorem result_inj {a b} (h : result a = result b) : a = b := by
  cases a <;> cases b <;> simp [result, Object.taggedCode, ProgramMachine.tagEq] at h
  . exact congrArg _ (env_injective h)
  . exact congrArg _ (value_injective h)

theorem point_injective : _root_.Function.Injective point := by
  intro x y eq
  let .intro a b := Object.Data.fork.inj eq
  exact Prod.ext (result_inj a) (ApiCode.list_injective Primitive.call_injective b)

structure Request where
  entry : String
  count : Nat
  calls : Calls
  status : Int32
  rest : Calls

def Request.data (r : Request) : Object.Data :=
  .fork (stringCode r.entry) (.fork (Object.natCode r.count)
    (.fork (Embedded.calls r.calls) (.fork (ApiCode.int32 r.status) (Embedded.calls r.rest))))

theorem request_injective {a b : Request} (h : a.data = b.data) : a = b := by
  cases a; cases b
  simp only [Request.data, Object.Data.fork.injEq] at h
  rw [name_injective h.1, ApiCode.natCode_injective h.2.1,
    ApiCode.list_injective Primitive.call_injective h.2.2.1, ApiCode.int32_injective h.2.2.2.1,
    ApiCode.list_injective Primitive.call_injective h.2.2.2.2]

def expected (p : Program) (n : Nat) (cs : Calls) (r : Result) : Request :=
  .mk p.entry n cs (status r.failed) []

def Request.start (r : Request) : Point := (.continued (initial r.count), r.calls)
def Request.finish (r : Request) : Point := (.returned (.i32 r.status), r.rest)

def lookup (p : Program) (body : Stmt) :=
  lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body)

def Local (p : Program) (body : Stmt) (t : Table) :=
  Execution.Evidence.Valid (Step p) (number (script body)) point t

def control (body : Stmt) (t : Table) (r : Request) : Formula [] :=
  let s := script body
  Flow.PathWitness.goal t (s.code (number s)) (point r.start) (point r.finish)

def descriptors (cs : Calls) : Formula [] :=
  ApiEmbedding.sequent (Streams.theory stdinCode) Streams.traceSlot
    (Streams.packet .start (cs.map descriptorEvent) .done)

def link (a b : Request) : Formula [] :=
  .eq (encode (ApiEmbedding.bits a.data)) (encode (ApiEmbedding.bits b.data))

def statement (p : Program) (body : Stmt) (t : Table)
    (cap n : Nat) (cs : Calls) (r : Result) (call : Request) : Formula [] :=
  .conj (Protocol.query .session (encode (Protocol.Node.session cap n cs r).code))
    (.conj (link (expected p n cs r) call)
      (.conj (control body t call) (descriptors cs)))

def Checked (p : Program) (cap n : Nat) (cs : Calls) (r : Result) (call : Request) :=
  exists body t, lookup p body /\ Local p body t /\
    Protocol.Supported (statement p body t cap n cs r call)

variable {p : Program} {cap n : Nat} {cs : Calls} {r : Result} {call : Request}

theorem introduce (session : Protocol.Admitted cap n cs r)
    (path : EntryPath p n cs (status r.failed)) (desc : Descriptors cs) :
    Checked p cap n cs r (expected p n cs r) := by
  let .intro body (.intro entry run) := path
  let .intro t (.intro ok proof) := Flow.PathWitness.ofRun (number (script body)) point run
  let .intro H (.intro valid q) := session
  have trace : Derives .free [] (descriptors cs) := (ApiEmbedding.agreement ..).mpr desc
  refine .intro body (.intro t (.intro entry (.intro ok (.intro H (.intro valid ?_)))))
  exact .pair _ _ q (.pair _ _ (.same _ _) (.pair _ _
    (Inclusion.transport proof (fun m => nomatch m))
    (Inclusion.transport trace (fun m => nomatch m))))

def dataEq (a b : Object.Data) : Formula [] :=
  .eq (encode (ApiEmbedding.bits a)) (encode (ApiEmbedding.bits b))

theorem dataEq_sound {M : Model []} {w : World M} {a b : Object.Data}
    (h : Forces M w Subst.empty (dataEq a b)) : a = b := by
  have eq := congrArg Horn.observe (show value Subst.empty (encode (ApiEmbedding.bits a)) =
    value Subst.empty (encode (ApiEmbedding.bits b)) from h)
  change read (Subst.image Subst.empty (encode (ApiEmbedding.bits a))) =
    read (Subst.image Subst.empty (encode (ApiEmbedding.bits b))) at eq
  simp only [Horn.image_encode, Horn.read_encode] at eq
  simpa only [ApiEmbedding.roundTrip] using congrArg ApiEmbedding.unpack eq

private theorem linkEq {M : Model []} {w : World M} {a b : Request}
    (h : Forces M w Subst.empty (link a b)) : a = b :=
  request_injective (dataEq_sound (a := a.data) (b := b.data) h)

private theorem traceOf {M : Model []} {w : World M}
    (h : Forces M w Subst.empty (descriptors cs)) : Descriptors cs :=
  (ApiEmbedding.quoted_iff ..).mpr (Api.forward (ApiEmbedding.reflectGround h))

/-- Eliminate the actual R proof. The point of the link is that none of
the five fields of the entry request can be changed independently. -/
theorem Checked.project (h : Checked p cap n cs r call) :
    Protocol.Admitted cap n cs r /\ expected p n cs r = call /\
      EntryPath p n cs (status r.failed) /\ Descriptors cs := by
  let .intro body (.intro t (.intro entry (.intro ok proof))) := h
  let .intro H (.intro valid derivation) := proof
  have session : Protocol.Admitted cap n cs r :=
    .intro H (.intro valid (.first _ _ derivation))
  have rest : Protocol.Supported (.conj (link (expected p n cs r) call)
      (.conj (control body t call) (descriptors cs))) :=
    .intro H (.intro valid (.second _ _ derivation))
  let .intro M (.intro w (.intro eq (.intro path desc))) := rest.realize
  have same := linkEq eq
  rw [<- same] at path
  have run := Flow.PathWitness.toRun point_injective (separates (script body)) ok
    (start := (expected p n cs r).start) (finish := (expected p n cs r).finish) path
  exact .intro session (.intro same (.intro (.intro body (.intro entry run)) (traceOf desc)))

theorem checked_iff :
    Checked p cap n cs r call <->
      Protocol.Admitted cap n cs r /\ expected p n cs r = call /\
        EntryPath p n cs (status r.failed) /\ Descriptors cs := by
  refine .intro Checked.project ?_
  intro h
  rw [<- h.2.1]
  exact introduce h.1 h.2.2.1 h.2.2.2

/-- Compare with the interpreter separately. The descriptor trace
already follows from admission, so it need not be assumed here. -/
theorem interpreter_iff (supported : SupportedEntry p) :
    Checked p cap n cs r call <->
      Session cap n cs r /\ expected p n cs r = call /\ Executes p n cs (status r.failed) := by
  rw [checked_iff, Session.iff_proves, <- supported.exact]
  exact .intro (fun h => .intro h.1 (.intro h.2.1 h.2.2.1))
    (fun h => .intro h.1 (.intro h.2.1 (.intro h.2.2 (Protocol.Admitted.descriptors h.1))))

theorem Checked.allReturns (h : Checked p cap n cs r call) (supported : SupportedEntry p)
    (fuel : Nat) (v : Value) (t : RuntimeState)
    (run : executeWithFuel p [.i32 (Int32.ofNat n)] {} fuel cs = (.returned v, t)) :
    v = .i32 (status r.failed) /\ t = {} :=
  h.project.2.2.1.allReturns supported fuel v t run

end Gnosis.Verifier.Stream.Copy.Joint
