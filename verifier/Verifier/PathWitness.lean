import Libraries.ExecutionEvidence
import Verifier.Control
import Language.ApiCode

/-! One existential in R binds the path shared by two SL queries.
One checks its locally justified leaves and one checks all state joins
against the chosen script. Neither query alone establishes execution. -/
namespace Gnosis.Verifier.Flow.PathWitness
open Gnosis.Libraries Gnosis.Libraries.Object
open Gnosis.Libraries.Execution (Proof)
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Subst
open Horn (dataTy Code encode read)
open Horn.Algebra (pair)
open ApiEmbedding (bits unpack)

variable {V W : List Ty}

private theorem image_pair (f : Subst V W) (a b : Code V) :
    image f (pair a b) = pair (image f a) (image f b) := rfl

private theorem read_pair (a b : Code []) :
    read (pair a b) = .pair (read a) (read b) := rfl

private theorem query_sub {S : Api.Slots} (d : Api.Program S) (i : ApiEmbedding.Label S)
    (f : Subst V W) (t : Code V) :
    (ApiEmbedding.query d i t).sub f = ApiEmbedding.query d i (image f t) := by
  simp only [ApiEmbedding.query, Formula.sub, ApiEmbedding.tag, image_pair, Horn.image_encode]

def packet (s x y : Data) (path : Code V) : Code V :=
  pair (encode (bits s)) (pair path (pair (encode (bits x)) (encode (bits y))))

def goal (t : Execution.Evidence.Table) (s x y : Data) : Formula [] :=
  let path : Code [dataTy] := .var (.head _)
  .ex dataTy (.conj
    (ApiEmbedding.query (Execution.Evidence.theory t) Execution.runSlot path)
    (ApiEmbedding.query Execution.theory Execution.runSlot (packet s x y path)))

variable {t : Execution.Evidence.Table} {s x y d : Data}

theorem introduce (leaf : Execution.Evidence.Has t d)
    (run : Api.Holds Execution.theory Execution.runSlot (Execution.query s d x y)) :
    Derives .free [] (goal t s x y) := by
  refine .exI _ _ (encode (bits d)) ?_
  simp only [Formula.openAt, Formula.sub, query_sub, packet, image_pair, Horn.image_encode]
  exact .pair _ _ ((ApiEmbedding.sequent_iff ..).mpr (Api.forward leaf))
    ((ApiEmbedding.sequent_iff ..).mpr (Api.forward run))

theorem extract {M : Model []} {w : World M} (h : Forces M w empty (goal t s x y)) :
    exists d, Execution.Evidence.Has t d /\
      Api.Holds Execution.theory Execution.runSlot (Execution.query s d x y) := by
  let .intro u (.intro a b) := h
  have leaf := ApiEmbedding.reflectAt (p := Execution.Evidence.theory t)
    (i := Execution.runSlot) (f := push u empty) (t := .var (.head _)) a
  have run := ApiEmbedding.reflectAt (p := Execution.theory) (i := Execution.runSlot)
    (f := push u empty) (t := packet s x y (.var (.head _))) b
  refine .intro (unpack (read u)) (.intro leaf ?_)
  simp only [packet, image_pair, Horn.image_encode, read_pair, Horn.read_encode, unpack,
    ApiEmbedding.roundTrip] at run
  exact run

variable {A X : Type} {step : A -> X -> X -> Prop} {script : Control.Script A}
  {label : A -> Data} {state : X -> Data} {start finish : X}

theorem ofRun (label : A -> Data) (state : X -> Data) (h : Run step script start finish) :
    exists t, Execution.Evidence.Valid step label state t /\
      Derives .free [] (goal t (script.code label) (state start) (state finish)) := by
  let .intro p linked := h
  let .intro table (.intro ok atoms) := Execution.Evidence.encode label state p
  have connect := Api.inverse ((ApiEmbedding.quoted_iff ..).mp (linked label state))
  exact .intro table (.intro ok (introduce atoms connect))

theorem toRun (states : Function.Injective state) (sep : Execution.Separates label script)
    (valid : Execution.Evidence.Valid step label state t) {M : Model []} {w : World M}
    (h : Forces M w empty (goal t (script.code label) (state start) (state finish))) :
    Run step script start finish := by
  let .intro d (.intro atoms linked) := extract h
  let .intro p eq := Execution.Evidence.decode valid d atoms
  rw [eq] at linked
  exact .intro p ((linked_iff ..).mpr ((Execution.selected states script p _ _ sep).mp linked))

theorem exact (step : A -> X -> X -> Prop) (states : Function.Injective state)
    (sep : Execution.Separates label script) (start finish : X) :
    (exists t, Execution.Evidence.Valid step label state t /\
      Derives .free [] (goal t (script.code label) (state start) (state finish))) <->
      Run step script start finish := by
  refine .intro ?_ (ofRun _ _)
  intro h
  let .intro table (.intro valid proof) := h
  exact toRun states sep valid (proof.soundness trivialModel () empty (by intro _ mem; cases mem))

/-- Number the instructions of the script itself. An instruction outside
the script has index length, so it cannot impersonate an instruction in it. -/
def ops : Control.Script A -> List A
  | .atom op => [op]
  | .seq s t | .alt s t => ops s ++ ops t
  | .loop s => ops s

variable [DecidableEq A]

def number (s : Control.Script A) (a : A) := natCode ((ops s).idxOf a)

theorem separates (s : Control.Script A) : Execution.Separates (number s) s := by
  suffices forall t : Control.Script A, (forall i, List.Mem i (ops t) -> List.Mem i (ops s)) ->
      Execution.Separates (number s) t from this s (fun _ h => h)
  intro t
  induction t with
  | atom i =>
    intro sub j eq
    have same := Gnosis.Language.ApiCode.natCode_injective eq
    have inside := List.idxOf_lt_length_of_mem (sub i (.head _))
    have ok : (ops s).idxOf j < (ops s).length := by rw [same]; exact inside
    have a := congrArg (fun n : Nat => (ops s)[n]?) same
    simpa only [List.getElem?_eq_getElem ok, List.getElem?_eq_getElem inside,
      List.getElem_idxOf, Option.some.injEq] using a
  | seq a b ha hb | alt a b ha hb =>
    intro sub
    exact .intro (ha (fun i h => sub i (List.mem_append_left _ h)))
      (hb (fun i h => sub i (List.mem_append_right _ h)))
  | loop _ ih => exact ih

end Gnosis.Verifier.Flow.PathWitness
