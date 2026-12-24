import Lucifer.FirstOrder.Certificate.Raw
import Lucifer.Certificate.Ascii
import Lean.Elab.Deriving.FromToJson

namespace Lucifer.FirstOrder.Certificate
open Lean

deriving instance ToJson, FromJson for Raw.Function
deriving instance ToJson, FromJson for Raw.Term
deriving instance ToJson, FromJson for Raw.Formula
deriving instance ToJson, FromJson for Raw.Sequent
deriving instance ToJson, FromJson for Raw.Rule
deriving instance ToJson, FromJson for Raw.Tree
deriving instance ToJson, FromJson for Raw.Entry

inductive Payload where
  | tree (proof : Raw.Tree)
  | references (entries : List Raw.Entry)
  deriving Repr, ToJson, FromJson

structure Document where
  version : Nat
  claim : Raw.Sequent
  proof : Payload
  deriving Repr, ToJson, FromJson

def Document.ofTree (expected : Sequent) (t : Tree) : Document :=
  .mk 1 (Raw.Sequent.encode expected) (.tree (Raw.Tree.encode t))

def Document.ofReferences (expected : Sequent) (es : List Entry) : Document :=
  .mk 1 (Raw.Sequent.encode expected) (.references (es.map Raw.Entry.encode))

/-- Raw scope and type checking precedes proof checking. The caller's typed
    expected sequent remains independent of the document's embedded claim. -/
def Payload.check (payload : Payload) (expected : Sequent) : Bool :=
  match payload with
  | .tree raw =>
    match raw.decode with
    | some t => accepts t expected
    | none => false
  | .references raw =>
    match raw.mapM Raw.Entry.decode with
    | some es => checkReferences es expected
    | none => false

def Document.check (d : Document) (expected : Sequent) : Bool :=
  decide (d.version = 1) && decide (d.claim.decode = some expected) && d.proof.check expected

def read (source : String) : Except String Document := Lucifer.Certificate.readAscii source

def write (d : Document) : String := (toJson d).compress

def readClaim (source : String) : Except String Sequent := do
  let raw <- Lucifer.Certificate.readAscii (a := Raw.Sequent) source
  match raw.decode with
  | some s => pure s
  | none => throw "ill-typed first-order sequent"

def writeClaim (s : Sequent) : String := (toJson (Raw.Sequent.encode s)).compress

def checkText (source : String) (expected : Sequent) : Bool :=
  match read source with
  | .ok d => d.check expected
  | .error _ => false

theorem Payload.sound {p : Payload} {expected : Sequent} (h : p.check expected = true) :
    expected.Provable := by
  cases p with
  | tree raw =>
    unfold Payload.check at h
    cases eq : raw.decode with
    | none => simp only [eq, Bool.false_eq_true] at h
    | some t => exact Certificate.sound (by simpa only [eq] using h)
  | references raw =>
    unfold Payload.check at h
    cases eq : raw.mapM Raw.Entry.decode with
    | none => simp only [eq, Bool.false_eq_true] at h
    | some es => exact referencesSound (by simpa only [eq] using h)

theorem Document.sound {d : Document} {expected : Sequent} (h : d.check expected = true) :
    expected.Provable := by
  simp only [Document.check, Bool.and_eq_true] at h
  exact Payload.sound h.2

theorem textSound {source expected} (h : checkText source expected = true) :
    expected.Provable := by
  unfold checkText at h
  cases eq : read source with
  | error message => simp only [eq, Bool.false_eq_true] at h
  | ok d => exact Document.sound (by simpa only [eq] using h)

theorem textCutFree {source expected} (h : checkText source expected = true) :
    FirstOrder.CutFree expected.assumptions expected.conclusion := cutElimination (textSound h)

end Lucifer.FirstOrder.Certificate
