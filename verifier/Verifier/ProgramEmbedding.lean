import Language.ProgramRuns
import Verifier.ApiEmbedding
import Logic.Reasoning.Adequacy.Quantified.Sequents

/-! Quotation of the SL machine's bounded run judgment in higher-order R.
Silent steps count in the bound but are absent from the observation list.
This uses the SL clauses, without an interpreter or execution oracle. -/
namespace Gnosis.Verifier.ApiEmbedding

open Gnosis.Libraries
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source (call)
open Logic.Reasoning.Adequacy.Quantified.Sequents (holds derives_iff)

variable {S : Api.Slots}

/-- The full sequent embedding of the same closed API call. -/
def quoted (p : Api.Program S) (i : Label S) (d : Object.Data) :=
  holds .free .empty [] (call p.equations i (Object.unarySubstitution (Object.quote d)))

theorem quoted_iff (p : Api.Program S) (i : Label S) (d : Object.Data) :
    quoted p i d <-> Api.Provable p i d :=
  derives_iff .free .empty [] _

theorem agreement (p : Api.Program S) (i : Label S) (d : Object.Data) :
    Proved (sequent p i d) <-> quoted p i d :=
  (sequent_iff p i d).trans (quoted_iff p i d).symm

end Gnosis.Verifier.ApiEmbedding

namespace Gnosis.Verifier.ProgramEmbedding
open Gnosis.Language Gnosis.Language.ProgramMachine
open Gnosis.Libraries.Object

def run (n : Nat) (a : Data) (es : List Event) (b : Data) :=
  ApiEmbedding.sequent runs runSlot
    (pack4Data (natCode n) a (ApiCode.list ProgramLogic.eventCode es) b)

theorem run_iff (n : Nat) (a : Data) (es : List Event) (b : Data) :
    Logic.Reasoning.Higher.Derives .free [] (run n a es b) <->
      Execution n a es b :=
  (ApiEmbedding.sequent_iff ..).trans (ProgramMachine.run_iff n a es b)

def quotedRun (n : Nat) (a : Data) (es : List Event) (b : Data) :=
  ApiEmbedding.quoted runs runSlot
    (pack4Data (natCode n) a (ApiCode.list ProgramLogic.eventCode es) b)

theorem quotedRun_iff (n : Nat) (a : Data) (es : List Event) (b : Data) :
    quotedRun n a es b <-> Execution n a es b :=
  (ApiEmbedding.quoted_iff ..).trans (ProgramMachine.run_iff n a es b)

end Gnosis.Verifier.ProgramEmbedding
