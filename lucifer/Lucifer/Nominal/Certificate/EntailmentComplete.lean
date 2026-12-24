import Lucifer.Nominal.Certificate.Entailment
import Lucifer.Nominal.Certificate.GoalComplete

namespace Lucifer.Nominal.Prefix.Certificate
open FirstOrder

theorem useCompleteWithMode {k G m} {g : History k G} {A D B} (p : Entails m g A D B) :
    Exists fun t : UseTree g => t.accepts (A,D,B) = true /\ (m = .free -> t.hasCut = false) := by
  induction p with
  | @id G g A =>
    exact .intro (.identity A) (.intro (by simp [UseTree.accepts, UseTree.conclusion, UseTree.check]) (fun _ => rfl))
  | @foL G g A D B p =>
    let .intro c hc := completeWithMode p
    exact .intro (.foL A D B c) (.intro (by simpa [UseTree.accepts, UseTree.conclusion, UseTree.check] using hc.1) hc.2)
  | @freshL G s g n t D B p =>
    let .intro c hc := completeWithMode p
    exact .intro (.freshL n t D B c) (.intro (by simpa [UseTree.accepts, UseTree.conclusion, UseTree.check] using hc.1) hc.2)
  | @equalL G s g t u D B p =>
    let .intro c hc := completeWithMode p
    exact .intro (.equalL t u D B c) (.intro (by simpa [UseTree.accepts, UseTree.conclusion, UseTree.check] using hc.1) hc.2)
  | @rewriteL G s g t u A C D V B rep perm p =>
    let .intro c hc := completeWithMode p
    cases rep with
    | forward F =>
      exact .intro (.rewriteForward t u F D V B c)
        (.intro (by simpa [UseTree.accepts, UseTree.conclusion, UseTree.check, perm] using hc.1) hc.2)
    | backward F =>
      exact .intro (.rewriteBackward t u F D V B c)
        (.intro (by simpa [UseTree.accepts, UseTree.conclusion, UseTree.check, perm] using hc.1) hc.2)
  | @nablaL G g A D B p ih =>
    let .intro c hc := ih
    exact .intro (.nablaL A D B c)
      (.intro (by simpa [UseTree.accepts, UseTree.conclusion, UseTree.check] using hc.1) hc.2)
  | @generic G g A D B p ih =>
    let .intro c hc := ih
    exact .intro (.generic A B D c)
      (.intro (by simpa [UseTree.accepts, UseTree.conclusion, UseTree.check] using hc.1) hc.2)
  | @cut G g A V B D C full p q ih jh =>
    let .intro c hc := ih
    let .intro e he := jh
    refine .intro (.cut A B C V D c e) (.intro ?_ ?_)
    . simpa [UseTree.accepts, UseTree.conclusion, UseTree.check] using And.intro hc.1 he.1
    . intro free; cases full.symm.trans free

theorem useComplete {k G m} {g : History k G} {A D B} (p : Entails m g A D B) :
    Exists fun t : UseTree g => t.accepts (A,D,B) = true :=
  (useCompleteWithMode p).elim (fun t h => .intro t h.1)

theorem existsCutFreeUseCertificate {k G} {g : History k G} {A D B} (p : Entails .full g A D B) :
    Exists fun t : UseTree g => t.accepts (A,D,B) = true /\ t.hasCut = false :=
  (useCompleteWithMode p.cutElimination).elim (fun t h => .intro t (.intro h.1 (h.2 rfl)))

theorem existsUseCertificate_iff {k G} {g : History k G} {A D B} :
    (Exists fun t : UseTree g => t.accepts (A,D,B) = true) <-> Entails .full g A D B :=
  .intro (fun h => h.elim (fun _ yes => UseTree.acceptedSound yes)) useComplete

end Lucifer.Nominal.Prefix.Certificate
