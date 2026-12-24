import Lucifer.Nominal.Certificate.Reference.Rule

namespace Lucifer.Nominal.Prefix.Certificate.Reference

/-- Untrusted finite proof data. A node may supply the wrong premises,
    invalid context permutations, or an illegal promotion. -/
inductive Tree where
  | node (rule : Rule) (children : List Tree)

def Tree.conclusion : Tree -> Judgment
  | .node r _ => r.conclusion

def Tree.hasCut : Tree -> Bool
  | .node r cs => r.isCut || cs.any (fun c => c.hasCut)

def Tree.check : Tree -> Bool
  | .node r cs => r.allowed && decide (cs.map Tree.conclusion = r.premises) && cs.all (fun c => c.check)

/-- Bind acceptance to the sequent requested by the caller. -/
def accepts (certificate : Tree) (claim : Judgment) : Bool :=
  decide (certificate.conclusion = claim) && certificate.check

theorem Tree.sound (t : Tree) (h : t.check = true) :
    t.conclusion.Provable := by
  cases ht : t with
  | node r cs =>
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

end Lucifer.Nominal.Prefix.Certificate.Reference
