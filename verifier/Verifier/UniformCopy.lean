import Verifier.UniformAgreement
import Verifier.JointCopy

/-! One R proof per request, with the same local relations for every
schedule. Ground hypotheses can supply protocol edges, single instructions
or individual authorized resource steps. They cannot supply paths. -/
namespace Gnosis.Verifier.Stream.Copy

open Gnosis.Language Gnosis.Libraries
open Logic.Reasoning.Higher
open Horn (encode)

namespace Protocol

theorem conservative {extra : LocalEvidence.Facts} {a : Protocol.Node} :
    LocalEvidence.Supported (withFacts extra) (query a.layer (encode a.code)) <-> Proves a := by
  refine .intro ?_ (fun h => Supported.extendTo h extra)
  intro h
  have stable : Stable Proves :=
    { empty := fun e => e.proves
      blocked := fun e => e.proves
      emit := fun e => e.proves
      fault := fun e => e.proves
      join := fun e => e.proves }
  let .intro b (.intro eq ok) := inductWith h stable
  rw [Horn.read_encode] at eq
  rwa [code_injective eq]

end Protocol

namespace UniformCopy
open Joint (Request expected lookup point point_injective link descriptors accounting Accounted)
open Flow.Uniform (Row goal)
open Flow.PathWitness (number separates)

def rows (q : Check) (p : Program) (body : Stmt) (cap : Nat) : LocalEvidence.Facts
  | 11 => Row (Step p) (number (script body)) point
  | 12 => Row (Resource.Tick cap q) Resource.label Resource.point
  | _ => fun _ => False

def control (body : Stmt) (call : Request) : Formula [] :=
  let s := script body
  goal 11 (s.code (number s)) (point call.start) (point call.finish)

def resources (cs : Calls) (r : Result) : Formula [] :=
  goal 12 (Resource.script.code Resource.label) (Resource.point (.live .empty cs [] [] []))
    (Resource.point (.done r.received r.accepted))

def statement (p : Program) (body : Stmt) (cap n : Nat) (cs : Calls) (r : Result)
    (call : Request) : Formula [] :=
  .conj (Protocol.query .session (encode (Protocol.Node.session cap n cs r).code))
    (.conj (link (expected p n cs r) call)
      (.conj (control body call) (.conj (descriptors cs)
        (.conj (resources cs r) (accounting r)))))

def Checked (q : Check) (p : Program) (cap n : Nat) (cs : Calls) (r : Result) (call : Request) :=
  exists body, lookup p body /\ LocalEvidence.Supported (Protocol.withFacts (rows q p body cap))
    (statement p body cap n cs r call)

variable {q : Check} {p : Program} {cap n : Nat} {cs : Calls} {r : Result} {call : Request}

theorem introduce (h : Protocol.Admitted cap n cs r) (path : EntryPath p n cs (status r.failed))
    (desc : Descriptors cs) (travel : Resource.Travel cap q
      (.live .empty cs [] [] []) (.done r.received r.accepted)) (account : Accounted r) :
    Checked q p cap n cs r (expected p n cs r) := by
  let .intro body (.intro entry run) := path
  let f := Protocol.withFacts (rows q p body cap)
  have ctrl : LocalEvidence.Supported f (control body (expected p n cs r)) :=
    Flow.Uniform.introduce (label := number (script body)) (state := point) (n := 11)
      (fun _ hit => hit) run
  have res : LocalEvidence.Supported f (resources cs r) :=
    Flow.Uniform.introduce (label := Resource.label) (state := Resource.point) (n := 12)
      (fun _ hit => hit) travel
  have trace : Derives .free [] (descriptors cs) := (ApiEmbedding.agreement ..).mpr desc
  refine .intro body (.intro entry ?_)
  exact (Protocol.Supported.extendTo h (rows q p body cap)).pair
    (.pair (.closed (.same _ _)) (ctrl.pair (.pair (.closed trace) (res.pair (.closed account.prove)))))

theorem project (h : Checked q p cap n cs r call) :
    Protocol.Admitted cap n cs r /\ expected p n cs r = call /\
      EntryPath p n cs (status r.failed) /\ Descriptors cs /\ Safe cap .empty cs /\
      MemorySteps cap cs r.received r.accepted q /\ Accounted r := by
  let .intro body (.intro entry proof) := h
  have sessionProof : Protocol.Admitted cap n cs r := by
    apply (Protocol.conservative (extra := rows q p body cap)).mp
    let .intro H (.intro valid pf) := proof
    exact .intro H (.intro valid (.first _ _ pf))
  let .intro _ (.intro eq (.intro ctrl (.intro desc (.intro access account)))) :=
    proof.sound (fun _ _ fact => fact)
  have same : expected p n cs r = call :=
    Joint.request_injective (Joint.dataEq_sound (a := (expected p n cs r).data) (b := call.data) eq)
  rw [<- same] at ctrl
  have run := Flow.Uniform.reflect (step := Step p) point_injective (separates (script body))
    (n := 11) (x := (expected p n cs r).start) (y := (expected p n cs r).finish)
    (fun _ hit => hit) ctrl
  have travel := Flow.Uniform.reflect (step := Resource.Tick cap q) Resource.point_injective
    (label := Resource.label) (s := Resource.script) (fun _ _ => rfl) (n := 12)
    (x := .live .empty cs [] [] []) (y := .done r.received r.accepted) (fun _ hit => hit) access
  have mem := Resource.travel_iff.mp travel
  have trace : Descriptors cs :=
    (ApiEmbedding.quoted_iff ..).mpr (Api.forward (ApiEmbedding.reflectGround desc))
  exact .intro sessionProof (.intro same (.intro (.intro body (.intro entry run)) (.intro trace
    (.intro mem.1 (.intro mem.2 (Joint.reflectAccount account))))))

/-- No bound on the count or capacity and no program or interpreter
correctness hypothesis is needed to switch between presentations. -/
theorem combined_iff :
    Checked q p cap n cs r call <-> Joint.Combined q p cap n cs r call := by
  rw [Joint.combined_iff, Joint.checked_iff]
  constructor
  . intro h
    let .intro a (.intro eq (.intro path (.intro desc rest))) := project h
    exact .intro (.intro a (.intro eq (.intro path desc))) rest
  . intro h
    let .intro (.intro a (.intro eq (.intro path desc))) (.intro safe (.intro mem account)) := h
    rw [<- eq]
    exact introduce a path desc (Resource.travel_iff.mpr (.intro safe mem)) account

end UniformCopy
end Gnosis.Verifier.Stream.Copy
