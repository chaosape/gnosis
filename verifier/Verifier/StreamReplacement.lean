import Verifier.InterfaceReview
import Verifier.EnvironmentGuarantee

/-! Two providers can use different code and evidence. Matching reviewed
inputs fix the actual declarations used to check both submissions. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

structure Provides (p : Program) (b : Binding) (s : Specification) : Prop where
  signature : b.signature p = some ([.i32], .i32)
  contract : s.holds (b.target p)
  boundary : forall n es t, n < s.limit -> Environment.Run s.capacity (.start n) es t ->
    Environment.Boundary (b.target p) s.capacity n es t

theorem Verified.provider {impl spec mapping proof : String} {deps : List String}
    (v : Verified impl spec mapping proof deps) {b : Binding} {s : Specification}
    (exported : List.Mem (b,s) v.toInterface.exports) :
    Provides v.source b s := by
  let .intro sig ok := v.provides _ exported
  exact .mk sig ok.correct (fun _ _ _ small run => ok.boundary small run)

theorem Verified.replacement {a b c d w x y z text : String} {ds libs : List String}
    (old : Verified a b c d ds) (new : Verified w x y z libs)
    (left : old.toInterface.Matches text) (right : new.toInterface.Matches text) :
    old.toInterface.exports = new.toInterface.exports /\
      forall binding contract, List.Mem (binding,contract) old.toInterface.exports ->
        Provides old.source binding contract /\ Provides new.source binding contract := by
  have same := (left.same right).2.2.2
  exact .intro same (fun _ _ hit => .intro (old.provider hit) (new.provider (by rw [<- same]; exact hit)))

end Gnosis.Verifier.Stream.Copy
