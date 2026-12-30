import Verifier.WriterCaller

/-! Each quoted call contains the resolved body. Its instruction path
can be replayed without looking up a name. The linker must separately
check that the closed program binds that exact body. -/
namespace Gnosis.Verifier.Stream.Copy.Writer
open Gnosis.Language

variable {p q : Program} {block : Stmt} {cap n : Nat}

private theorem rebase {i x y} (h : Step p i x y) : Step q i x y := by
  induction h <;> constructor <;> assumption

private theorem programs (p q : Program) : Step p = Step q := by
  funext i x y
  exact propext (.intro rebase rebase)

structure Export (block : Stmt) : Prop where
  scope : Fragment false block
  implements : forall p, Contract p block

theorem exportOf (scope : Fragment false block) (h : Contract p block) : Export block := by
  refine .mk scope ?_
  intro q cap bs cs tail out pending le bound drain
  let .mk balance events control memory := h le bound drain
  unfold Iterates Runs at control
  rw [programs p q] at control
  exact .mk balance events control memory

theorem reference : Export writeBody := .mk writeFragment (fun p => provider (Strategy.reference p))

theorem certified {a : WriteCertificate.Proof} (ok : a.Valid) : Export a.block :=
  .mk a.supported (fun p => provider (WriteCertificate.Proof.laws ok p))

/-- All supported stream submissions admit an independent writer
and a link to the very block used by their entry. -/
theorem split (checked : ControlEvidence p cap) :
    exists block, Export block /\ Link p cap block := by
  cases checked with
  | @buffered d body peel ok scope entry same =>
    exact .intro d.block (.intro (exportOf scope (provider ok))
      (.mk scope (.intro body (.intro peel (.intro entry same)))))

def plug (block : Stmt) (cap : Nat) : Program :=
  { entry := "gnosis_main", functions :=
      [.mk "gnosis_main" [("count", .i32)] .i32 (mainWith block cap)] }

theorem Export.link (e : Export block) (cap : Nat) : Link (plug block cap) cap block :=
  .mk e.scope (.intro _ (.intro false (.intro rfl rfl)))

theorem Export.replace {other : Stmt} (a : Export block) (b : Export other)
    (bound : cap < 2^63) (indices : n < 2147483647) {es t}
    (run : Environment.Run cap (.start n) es t) :
    Environment.Boundary (plug block cap) cap n es t /\
    Environment.Boundary (plug other cap) cap n es t :=
  .intro ((a.link cap).boundary (a.implements _) bound indices run)
    ((b.link cap).boundary (b.implements _) bound indices run)

/-- A block that clears pending without writing cannot implement this
contract. Test it against one response, leaving no unread replies. -/
theorem rejectDiscard (p : Program) :
    Not (Contract p (.assign "pending" (.i64Lit 0))) := by
  intro ok
  let z := Frame.mk 1 0 0 1 false
  let cs := [send 0 1 1]
  have drain : Drain 0 [65] cs [] [65] [] :=
    .step (k := 1) (by decide) (by decide) (.done 1 [])
  let .intro cursor promised := (ok (cap := 1) (by decide) (by decide) drain.proves).control z 0 rfl
  have actual : Iterates p writeCond (.assign "pending" (.i64Lit 0))
      (z.writing 0 1 0 1) cs (z.writing 0 1 0 0) cs := by
    apply Iterates.step (pendingTest rfl) (mid := z.writing 0 1 0 0) (more := cs)
    . exact Runs.assign (v := .i64 0) .i64 rfl
    exact Iterates.done (pendingTest rfl)
  have eq := (actual.runs.unique promised.runs).2
  exact List.cons_ne_nil _ _ eq

end Gnosis.Verifier.Stream.Copy.Writer
