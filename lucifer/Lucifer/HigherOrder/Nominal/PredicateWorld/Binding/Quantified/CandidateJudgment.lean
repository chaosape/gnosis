import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateContext
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateAdmissibility

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {world : History S N P G}

theorem predicateEq {Q H} {k : History S N Q H} {x y : Predicate k} (eq : @Eq (Predicate k) x y)
    {R J} (l : History S N R J) (m : Action k l) (g) : x l m g = y l m g :=
  congrArg (fun p : Predicate k => p l m g) eq

def Realizes (world : History S N P G) (g : Context S N P G) (c : Formula S N P G) : Prop :=
  forall {Q H} {k : History S N Q H} (e : Assignment k P G), e.Admissible world -> e.Represented ->
    Included (context e g) ((interpretation c).eval e).predicate

theorem Realizes.identity (a : Formula S N P G) : Realizes world [a] a := by
  intro Q H k e ea he R J l m g hg
  rwa [predicateEq (contextSingleton e a)] at hg

theorem Realizes.exchange {g d : Context S N P G} {c} (p : g.Perm d) (h : Realizes world g c) : Realizes world d c := by
  intro Q H k e ea he R J l m g hg
  rw [<- predicateEq (contextPerm e p)] at hg
  exact h e ea he l m g hg

theorem Realizes.oneRight : Realizes world [] (.fixed .one) := by
  intro Q H k e ea he R J l m d hd
  exact hd

theorem Realizes.oneLeft {g : Context S N P G} {c} (h : Realizes world g c) : Realizes world (.fixed .one :: g) c := by
  intro Q H k e ea he R J l m d hd
  change tensor unit.predicate (context e g) l m d at hd
  rw [predicateEq (tensorUnit (contextClosed e g) (contextNatural e g))] at hd
  exact h e ea he l m d hd

theorem Realizes.tensorRight {g d : Context S N P G} {a b} (h : Realizes world g a) (j : Realizes world d b) :
    Realizes world (g ++ d) (.tensor a b) := by
  intro Q H k e ea he
  rw [contextAppend]
  exact tensorMono (h e ea he) (j e ea he)

theorem Realizes.tensorLeft {g : Context S N P G} {a b c} (h : Realizes world (a :: b :: g) c) :
    Realizes world (.tensor a b :: g) c := by
  intro Q H k e ea he R J l m d hd
  change tensor (tensor ((interpretation a).eval e).predicate ((interpretation b).eval e).predicate) (context e g) l m d at hd
  rw [predicateEq (tensorAssoc ((interpretation a).eval e).natural ((interpretation b).eval e).natural (contextNatural e g))] at hd
  exact h e ea he l m d hd

theorem Realizes.lolliRight {g : Context S N P G} {a b} (h : Realizes world (a :: g) b) : Realizes world g (.lolli a b) := by
  intro Q H k e ea he R J l m d hd
  apply enter (arrowNatural _ _)
  intro T L v n r hr
  exact h e ea he v _ _ (tensorIntro ((interpretation a).eval e).natural (contextNatural e g) hr (contextNatural e g m n d hd))

theorem Realizes.lolliLeft {g d : Context S N P G} {a b c} (h : Realizes world g a) (j : Realizes world (b :: d) c) :
    Realizes world (.lolli a b :: g ++ d) c := by
  intro Q H k e ea he R J l m r hr
  have perm : (.lolli a b :: g ++ d).Perm (g ++ .lolli a b :: d) := List.perm_middle.symm
  rw [predicateEq (contextPerm e perm), predicateEq (contextAppend e g (.lolli a b :: d))] at hr
  change tensor (context e g) (tensor (lolli ((interpretation a).eval e).predicate ((interpretation b).eval e).predicate) (context e d)) l m r at hr
  rw [<- predicateEq (tensorAssoc (contextNatural e g) (closeNatural _) (contextNatural e d))] at hr
  apply j e ea he l m r
  refine tensorMono ?_ (fun _ _ _ v => v) l m r hr
  apply tensorElim ((interpretation b).eval e).closed
  intro T L v n f q hf hq
  have fn : arrow ((interpretation a).eval e).predicate ((interpretation b).eval e).predicate v n q := arrowClosed ((interpretation a).eval e).natural ((interpretation b).eval e).natural
    ((interpretation b).eval e).closed v n q hq
  exact arrowHere fn (h e ea he v n f hf)

theorem Realizes.withRight {g : Context S N P G} {a b} (h : Realizes world g a) (j : Realizes world g b) : Realizes world g (.conj a b) :=
  by
    intro Q H k e ea he R J l m d hd
    exact .intro (h e ea he l m d hd) (j e ea he l m d hd)

theorem Realizes.withLeftOne {g : Context S N P G} {a b c} (h : Realizes world (a :: g) c) : Realizes world (.conj a b :: g) c := by
  intro Q H k e ea he R J l m d hd
  exact h e ea he l m d (tensorMono (fun _ _ _ v => v.1) (fun _ _ _ v => v) l m d hd)

theorem Realizes.withLeftTwo {g : Context S N P G} {a b c} (h : Realizes world (b :: g) c) : Realizes world (.conj a b :: g) c := by
  intro Q H k e ea he R J l m d hd
  exact h e ea he l m d (tensorMono (fun _ _ _ v => v.2) (fun _ _ _ v => v) l m d hd)

theorem Realizes.plusRightOne {g : Context S N P G} {a b} (h : Realizes world g a) : Realizes world g (.plus a b) := by
  intro Q H k e ea he R J l m d hd
  exact enter (unionNatural ((interpretation a).eval e).natural ((interpretation b).eval e).natural) l m d (.inl (h e ea he l m d hd))

theorem Realizes.plusRightTwo {g : Context S N P G} {a b} (h : Realizes world g b) : Realizes world g (.plus a b) := by
  intro Q H k e ea he R J l m d hd
  exact enter (unionNatural ((interpretation a).eval e).natural ((interpretation b).eval e).natural) l m d (.inr (h e ea he l m d hd))

theorem Realizes.plusLeft {g : Context S N P G} {a b c} (h : Realizes world (a :: g) c) (j : Realizes world (b :: g) c) :
    Realizes world (.plus a b :: g) c := by
  intro Q H k e ea he
  apply tensorElim ((interpretation c).eval e).closed
  intro R J l m d f hd hf
  apply appendLeft ((interpretation c).eval e).closed _ hd
  intro T L v n q hq
  have tail := contextNatural e g m n f hf
  cases hq with
  | inl ha => exact h e ea he v _ _ (tensorIntro ((interpretation a).eval e).natural (contextNatural e g) ha tail)
  | inr hb => exact j e ea he v _ _ (tensorIntro ((interpretation b).eval e).natural (contextNatural e g) hb tail)

theorem Realizes.topRight (g : Context S N P G) : Realizes world g (.fixed .top) := by
  intro Q H k e ea he R J l m d hd
  trivial

theorem Realizes.zeroLeft (g : Context S N P G) (c) : Realizes world (.fixed .zero :: g) c := by
  intro Q H k e ea he
  apply tensorElim ((interpretation c).eval e).closed
  intro R J l m d f hd hf
  apply appendLeft ((interpretation c).eval e).closed _ hd
  intro T L v n q no
  exact no.elim

theorem Realizes.derelict {g : Context S N P G} {a c} (h : Realizes world (a :: g) c) : Realizes world (.bang a :: g) c := by
  intro Q H k e ea he R J l m d hd
  exact h e ea he l m d (tensorMono (unbox ((interpretation a).eval e).closed) (fun _ _ _ v => v) l m d hd)

theorem Realizes.weaken {g : Context S N P G} {a c} (h : Realizes world g c) : Realizes world (.bang a :: g) c := by
  intro Q H k e ea he R J l m d hd
  have value : tensor unit.predicate (context e g) l m d := tensorMono (bangDrop ((interpretation a).eval e).predicate) (fun _ _ _ v => v) l m d hd
  rw [predicateEq (tensorUnit (contextClosed e g) (contextNatural e g))] at value
  exact h e ea he l m d value

theorem Realizes.contract {g : Context S N P G} {a c} (h : Realizes world (.bang a :: .bang a :: g) c) : Realizes world (.bang a :: g) c := by
  intro Q H k e ea he R J l m d hd
  have value : tensor (tensor (bang ((interpretation a).eval e).predicate) (bang ((interpretation a).eval e).predicate)) (context e g) l m d := tensorMono (bangCopy ((interpretation a).eval e).natural) (fun _ _ _ v => v) l m d hd
  rw [predicateEq (tensorAssoc (closeNatural _) (closeNatural _) (contextNatural e g))] at value
  exact h e ea he l m d value

theorem Realizes.promote {g : Context S N P G} {a} (reuse : Reusable g) (h : Realizes world g a) : Realizes world g (.bang a) := by
  intro Q H k e ea he R J l m d hd
  refine @closeMono S N Q H k (reusable (context e g)) (reusable ((interpretation a).eval e).predicate) ?_ R J l m d (contextReusable e reuse l m d hd)
  intro T L v n f hf
  exact .intro hf.1 (h e ea he v n f hf.2)

theorem Realizes.cut {g d : Context S N P G} {a c} (h : Realizes world g a) (j : Realizes world (a :: d) c) : Realizes world (g ++ d) c := by
  intro Q H k e ea he R J l m r hr
  rw [predicateEq (contextAppend e g d)] at hr
  exact j e ea he l m r (tensorMono (h e ea he) (fun _ _ _ v => v) l m r hr)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
