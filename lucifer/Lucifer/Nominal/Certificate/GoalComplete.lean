import Lucifer.Nominal.Certificate.Goal
import Lucifer.FirstOrder.Certificate.Complete

namespace Lucifer.Nominal.Prefix.Certificate
open FirstOrder

/-- Each nominal rule is represented explicitly, with component certificates
    for its ordinary premises and separate finite freshness evidence. -/
theorem completeWithMode {k G m} {g : History k G} {D B} (p : Derivation m g D B) :
    Exists fun t : Tree g => accepts t (D,B) = true /\ (m = .free -> t.hasCut = false) := by
  induction p with
  | @fo G g D A p =>
    let .intro c hc := FirstOrder.Certificate.completeWithMode p
    exact .intro (.fo D A c) (.intro (by simpa [accepts, Tree.conclusion, Tree.check] using hc.1) hc.2)
  | @freshR G s g D n t e p =>
    let .intro evidence he := freshComplete e
    let .intro c hc := FirstOrder.Certificate.completeWithMode p
    refine .intro (.freshR D n t evidence c) (.intro ?_ hc.2)
    simp [accepts, Tree.conclusion, Tree.check, he, hc.1]
  | @reflR G s g D t p =>
    let .intro c hc := FirstOrder.Certificate.completeWithMode p
    exact .intro (.reflR D t c) (.intro (by simpa [accepts, Tree.conclusion, Tree.check] using hc.1) hc.2)
  | @nablaR G g D B p ih =>
    let .intro c hc := ih
    exact .intro (.nablaR D B c) (.intro (by simpa [accepts, Tree.conclusion, Tree.check] using hc.1) hc.2)
  | @cut G g V D A B full p q ih =>
    let .intro c hc := FirstOrder.Certificate.completeWithMode p
    let .intro e he := ih
    refine .intro (.cut V D A B c e) (.intro ?_ ?_)
    . simpa [accepts, Tree.conclusion, Tree.check, hc.1] using he.1
    . intro free; cases full.symm.trans free

theorem complete {k G m} {g : History k G} {D B} (p : Derivation m g D B) :
    Exists fun t : Tree g => accepts t (D,B) = true :=
  (completeWithMode p).elim (fun t h => .intro t h.1)

theorem existsCutFreeCertificate {k G} {g : History k G} {D B} (p : Derivation .full g D B) :
    Exists fun t : Tree g => accepts t (D,B) = true /\ t.hasCut = false :=
  (completeWithMode (cutElimination p)).elim (fun t h => .intro t (.intro h.1 (h.2 rfl)))

theorem existsCertificate_iff {k G} {g : History k G} {D B} :
    (Exists fun t : Tree g => accepts t (D,B) = true) <-> Derivation .full g D B :=
  .intro (fun h => h.elim (fun _ yes => sound yes)) complete

end Lucifer.Nominal.Prefix.Certificate
