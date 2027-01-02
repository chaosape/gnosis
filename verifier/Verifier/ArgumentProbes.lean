import Verifier.EntryCase
import Verifier.ArgumentEffects

namespace Gnosis.Verifier.Stream.EntryCase
open Gnosis.Libraries
open Gnosis.Libraries.Arguments (View)

-- Unspecified suffixes can change an end-of-string reply. A read
-- beyond the specified bytes of an extensible word has no fixed value.
def Inputs.known (a : Inputs) (i k : Int) :=
  (i < 1 || k < 0) || a.extensible[i.toNat - 1]? != some true ||
    (Arguments.get a.sample i k).isSome

theorem Inputs.agree {a : Inputs} {v : View} {i k : Int} (covers : a.Matches v)
    (known : a.known i k = true) : Arguments.get a.sample i k = Arguments.get v i k := by
  by_cases bad : i < 1 \/ k < 0
  . simp [Arguments.get, bad]
  have ok : (i < 1 || k < 0) = false := by simp; omega
  cases covers.2 (i.toNat - 1) with
  | inl fixed => simp [Arguments.get, ok, fixed]
  | inr loose =>
    let .intro mark (.intro w (.intro tail (.intro sample actual))) := loose
    simp [Inputs.known, ok, mark, Arguments.get, sample] at known
    simp [Arguments.get, ok, sample, actual, List.getElem?_append_left known]

theorem Inputs.valid {a : Inputs} {v : View} (covers : a.Matches v)
    {i : Int32} {k : Int64} (known : a.known i.toInt k.toInt = true) :
    Statement.Argv.Valid v (Statement.Argv.read a.sample i k) := by
  refine .intro i (.intro k ?_)
  unfold Statement.Argv.read Statement.Argv.value Gnosis.Libraries.Arguments.result
  rw [agree covers known]

end Gnosis.Verifier.Stream.EntryCase
