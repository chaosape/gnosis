import Lucifer.Certificate.References
import Lucifer.Certificate.Ascii
import Lean.Elab.Deriving.FromToJson

namespace Lucifer.Certificate
open Lean

deriving instance ToJson, FromJson for Formula
deriving instance ToJson, FromJson for Rule
deriving instance ToJson, FromJson for Entry
deriving instance ToJson, FromJson for Tree

/-- The initial external format covers propositional certificates. -/
inductive Payload where
  | tree (proof : Tree)
  | references (entries : List Entry)
  deriving Repr, ToJson, FromJson

structure Document where
  version : Nat
  claim : Sequent
  proof : Payload
  deriving Repr, ToJson, FromJson

def Document.check (d : Document) (expected : Sequent) : Bool :=
  decide (d.version = 1) && decide (d.claim = expected) &&
    match d.proof with
    | .tree t => accepts t expected
    | .references es => checkReferences es expected

def read (source : String) : Except String Document := readAscii source

def write (d : Document) : String := (toJson d).compress

/-- The expected sequent is supplied independently of the untrusted document. -/
def checkText (source : String) (expected : Sequent) : Bool :=
  match read source with
  | .ok d => d.check expected
  | .error _ => false

theorem Document.sound {d : Document} {expected : Sequent} (h : d.check expected = true) :
    Provable expected.1 expected.2 := by
  unfold Document.check at h
  simp only [Bool.and_eq_true] at h
  have checks := h.2
  cases payload : d.proof with
  | tree t => exact Certificate.sound (by simpa only [payload] using checks)
  | references es => exact referencesSound (by simpa only [payload] using checks)

/-- Parsing supplies data only. Every successful input still passes the
    verified checker against the caller's independently specified claim. -/
theorem textSound {source expected} (h : checkText source expected = true) :
    Provable expected.1 expected.2 := by
  unfold checkText at h
  cases result : read source with
  | error message => simp only [result, Bool.false_eq_true] at h
  | ok d => exact Document.sound (by simpa only [result] using h)

theorem textCutFree {source expected} (h : checkText source expected = true) :
    CutFree expected.1 expected.2 := cutElimination (textSound h)

end Lucifer.Certificate
