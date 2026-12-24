import Lucifer.FirstOrder.Certificate.Format
import Lucifer.FirstOrder.Certificate.RoundTrip
import Lucifer.FirstOrder.Certificate.Linearize

namespace Lucifer.FirstOrder.Certificate

/-- Exporting to raw document data preserves the exact acceptance result,
    including rejection. JSON printing and parsing are separate operations. -/
theorem Document.ofTreeCheck (expected : Sequent) (t : Tree) :
    (Document.ofTree expected t).check expected = accepts t expected := by
  simp [Document.ofTree, Document.check, Payload.check,
    Raw.Sequent.decodeEncode, Raw.Tree.decodeEncode]

theorem Document.ofReferencesCheck (expected : Sequent) (es : List Entry) :
    (Document.ofReferences expected es).check expected = checkReferences es expected := by
  simp only [Document.ofReferences, Document.check, Payload.check,
    Raw.Sequent.decodeEncode, Raw.entriesRoundTrip, decide_true, Bool.true_and]

theorem existsDocument_iff (expected : Sequent) :
    (Exists fun d : Document => d.check expected = true) <-> expected.Provable := by
  constructor
  . intro h
    exact h.elim (fun _ yes => Document.sound yes)
  . intro p
    let .intro t ht := complete p
    exact .intro (Document.ofTree expected t) (by rw [Document.ofTreeCheck]; exact ht)

theorem exportedReferencesAccepted {t expected} (h : accepts t expected = true) :
    (Document.ofReferences expected t.entries).check expected = true := by
  rw [Document.ofReferencesCheck]
  exact linearizeAccepted h

end Lucifer.FirstOrder.Certificate
