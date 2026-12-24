import Lucifer.FirstOrder.Certificate.Rule
import Lucifer.FirstOrder.Cut

namespace Lucifer.FirstOrder.Certificate

/-- Untrusted finite proof data. A node may supply the wrong premises,
    invalid context permutations, or an illegal promotion. -/
inductive Tree where
  | node {H : List Ty} (rule : Rule H) (children : List Tree)

def Tree.conclusion : Tree -> Sequent
  | .node r _ => r.conclusion

def Rule.isCut {H} : Rule H -> Bool
  | .cut _ _ _ _ => true
  | _ => false

def Tree.hasCut : Tree -> Bool
  | .node r cs => r.isCut || cs.any (fun c => c.hasCut)

def Tree.check : Tree -> Bool
  | .node r cs => r.allowed && decide (cs.map Tree.conclusion = r.premises) && cs.all (fun c => c.check)

/-- Bind acceptance to the sequent requested by the caller. -/
def accepts (certificate : Tree) (claim : Sequent) : Bool :=
  decide (certificate.conclusion = claim) && certificate.check

theorem Tree.sound (t : Tree) (h : t.check = true) :
    t.conclusion.Provable := by
  cases ht : t with
  | @node H r cs =>
    simp only [ht, Tree.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    apply r.sound h.1.1
    intro s hs
    rw [<- h.1.2] at hs
    let .intro c (.intro hc eq) := List.mem_map.mp hs
    rw [<- eq]
    exact c.sound (h.2 c hc)
termination_by sizeOf t
decreasing_by
  rw [ht]
  have lt := List.sizeOf_lt_of_mem hc
  simp only [Tree.node.sizeOf_spec]
  omega

theorem sound {t claim} (h : accepts t claim = true) : claim.Provable := by
  have both : t.conclusion = claim /\ t.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  have eq := both.1
  rw [<- eq]
  exact t.sound both.2

theorem cutFree {t claim} (h : accepts t claim = true) : FirstOrder.CutFree claim.assumptions claim.conclusion :=
  cutElimination (sound h)

end Lucifer.FirstOrder.Certificate
