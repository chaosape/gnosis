import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SplitUse
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ExchangeMembership
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.AdditiveCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

namespace SharedUse
open Skeleton

/-- A shared additive continuation can acquire exchanges as producers are
    inserted. Both alternatives acquire the same exchange at each step. -/
private inductive Fork : Skeleton -> Skeleton -> Skeleton -> Prop where
  | pair (x y : Skeleton) : Fork (.withR x y) x y
  | exchange {p x y} (r : Route) : Fork p x y -> Fork (.exchange r p) (.exchange r x) (.exchange r y)

private theorem Fork.consume {p x y : Skeleton} (f : Fork p x y) (v : Skeleton) (i : Nat) :
    Fork (v.consume p i) (v.consume x i) (v.consume y i) := by
  induction f generalizing i with
  | pair x y => rw [Skeleton.consume.eq_def]; exact .pair _ _
  | exchange r f ih =>
    simp only [Skeleton.consume.eq_def (p := v) (t := .exchange r _) (i := i)]
    exact .exchange _ (ih _)

private theorem Fork.interact {p x y : Skeleton} (f : Fork p x y) (v : Skeleton) :
    Fork (v.interact p) (v.interact x) (v.interact y) := by
  by_cases id : v = .id
  . subst v; exact f
  have eq (t : Skeleton) : v.interact t = v.consume t 0 := by
    unfold Skeleton.interact; split <;> simp_all
  simp only [eq]
  exact f.consume _ _

private def Together (p l r : Skeleton) : Prop :=
  (forall x y, l.Evaluates x -> r.Evaluates y -> Exists fun z => p.Evaluates z /\ Fork z x y) /\
  (forall z, p.Evaluates z -> Exists fun x => Exists fun y => l.Evaluates x /\ r.Evaluates y /\ Fork z x y)

private theorem exchangeTogether {p l r} (pair : Together p l r) (s : Route) :
    Together (.exchange s p) (.exchange s l) (.exchange s r) := by
  constructor
  . intro x y ex ey
    let .intro a ha := ex.exchange_inv
    let .intro b hb := ey.exchange_inv
    let .intro z hz := pair.1 _ _ ha.1 hb.1
    rw [ha.2, hb.2]
    exact .intro _ (.intro (hz.1.exchange s) (.exchange s hz.2))
  . intro z ez
    let .intro w hw := ez.exchange_inv
    let .intro a (.intro b hab) := pair.2 _ hw.1
    rw [hw.2]
    exact .intro _ (.intro _ (.intro (hab.1.exchange s) (.intro (hab.2.1.exchange s) (.exchange s hab.2.2))))

private theorem forkTogether {p x y : Skeleton} (f : Fork p x y) : Together p x y := by
  induction f with
  | exchange s f ih => exact exchangeTogether ih s
  | pair l r =>
    have op : SweepPair withR := .mk (fun _ _ => rfl) (fun _ _ => rfl)
    constructor
    . intro x y ex ey
      exact .intro _ (.intro (op.eval ex ey) (.pair x y))
    . intro z ez
      let .intro x (.intro y pair) := op.invert ez
      rw [pair.2.2]
      exact .intro x (.intro y (.intro pair.1 (.intro pair.2.1 (.pair x y))))

/-- A cut distributes over both alternatives, even after earlier cuts have
    rearranged the assumptions. The producer can itself contain arbitrary cuts. -/
private theorem cutTogether {p l r : Skeleton} (pair : Together p l r) (v : Skeleton) :
    Together (.cut v p) (.cut v l) (.cut v r) := by
  constructor
  . intro x y ex ey
    let .intro v0 (.intro l0 il) := ex.cut_inputs
    let .intro _ (.intro r0 ir) := ey.cut_inputs
    let .intro p0 ip := pair.1 _ _ il.2 ir.2
    have lx := (evaluates_cut_iff il.1 il.2 x).mp ex
    have ry := (evaluates_cut_iff il.1 ir.2 y).mp ey
    let .intro z hz := (forkTogether (ip.2.interact v0)).1 x y lx ry
    exact .intro z (.intro ((evaluates_cut_iff il.1 ip.1 z).mpr hz.1) hz.2)
  . intro z ez
    let .intro v0 (.intro p0 ip) := ez.cut_inputs
    let .intro l0 (.intro r0 parts) := pair.2 _ ip.2
    have ev := (evaluates_cut_iff ip.1 ip.2 z).mp ez
    let .intro x (.intro y out) := (forkTogether (parts.2.2.interact v0)).2 _ ev
    exact .intro x (.intro y (.intro ((evaluates_cut_iff ip.1 parts.1 x).mpr out.1)
      (.intro ((evaluates_cut_iff ip.1 parts.2.1 y).mpr out.2.1) out.2.2)))

private theorem terminates_iff {g a b c}
    (p : Tree .full h g a) (l : Tree .full h g b) (r : Tree .full h g c)
    (ap : p.check = true) (al : l.check = true) (ar : r.check = true)
    (joined : Together p.shape l.shape r.shape) : Terminates p <-> Terminates l /\ Terminates r := by
  constructor
  . intro t
    let .intro z hz := p.evaluates_of_terminates ap t
    let .intro x (.intro y parts) := joined.2 z hz.1
    exact .intro (l.terminates_of_evaluates al parts.1) (r.terminates_of_evaluates ar parts.2.1)
  . intro t
    let .intro x hx := l.evaluates_of_terminates al t.1
    let .intro y hy := r.evaluates_of_terminates ar t.2
    let .intro z hz := joined.1 x y hx.1 hy.1
    exact p.terminates_of_evaluates ap hz.1

theorem cutWith_iff {g d a b c}
    (v : Tree .full h g a) (l : Tree .full h (a :: d) b) (r : Tree .full h (a :: d) c)
    (av : v.check = true) (al : l.check = true) (ar : r.check = true) :
    Terminates (.cut v (.withR l r)) <-> Terminates (.cut v l) /\ Terminates (.cut v r) := by
  apply terminates_iff <;> try simp [Tree.check, av, al, ar, fullMode]
  exact cutTogether (forkTogether (.pair _ _)) _

theorem twoUseWith_iff {g k d a b c}
    (u : Tree .full h g a) (v : Tree .full h k a)
    (l : Tree .full h (a :: a :: d) b) (r : Tree .full h (a :: a :: d) c)
    (au : u.check = true) (av : v.check = true) (al : l.check = true) (ar : r.check = true) :
    Terminates (twoUseInteraction u v (.withR l r)) <->
    Terminates (twoUseInteraction u v l) /\ Terminates (twoUseInteraction u v r) := by
  apply terminates_iff <;> try simp [twoUseInteraction, Tree.check, au, av, al, ar, fullMode]
  exact cutTogether (exchangeTogether (cutTogether (forkTogether (.pair _ _)) _) _) _

theorem contractWith_iff {g d a b c}
    (p : Tree .full h g a)
    (l : Tree .full h (.bang a :: .bang a :: d) b)
    (r : Tree .full h (.bang a :: .bang a :: d) c)
    (ap : (Tree.promote p).check = true) (al : l.check = true) (ar : r.check = true) :
    Terminates (.cut (.promote p) (.contract (.withR l r))) <->
      Terminates (.cut (.promote p) (.contract l)) /\ Terminates (.cut (.promote p) (.contract r)) := by
  rw [SplitUse.contractInteraction_iff p (.withR l r) ap (Bool.and_eq_true_iff.mpr (.intro al ar)),
    twoUseWith_iff _ _ l r ap ap al ar, SplitUse.contractInteraction_iff p l ap al,
    SplitUse.contractInteraction_iff p r ap ar]

/-- A finite sequence of explicit substitutions for assumptions. Exchange
    selects an occurrence and a cut supplies its proof. Producers may be open
    and later substitutions may act on assumptions introduced by earlier ones. -/
inductive Substitutions (h : History S N P G) (source : Context S N P G) :
    Context S N P G -> Type where
  | empty : Substitutions h source source
  | exchange {g k} (prior : Substitutions h source g) (s : Permutation g k) : Substitutions h source k
  | supply {a d g} (prior : Substitutions h source (a :: d)) (p : Tree .full h g a) :
      Substitutions h source (g ++ d)

def Substitutions.apply {source target} (s : Substitutions h source target) {c}
    (q : Tree .full h source c) : Tree .full h target c := match s with
  | .empty => q
  | .exchange prior perm => .exchange perm (prior.apply q)
  | .supply prior p => .cut p (prior.apply q)

def Substitutions.Accepted {source target} : Substitutions h source target -> Prop
  | .empty => True
  | .exchange prior _ => prior.Accepted
  | .supply prior p => prior.Accepted /\ p.check = true

theorem Substitutions.accepts {source target} (s : Substitutions h source target)
    (ok : s.Accepted) {c} (p : Tree .full h source c) (ap : p.check = true) :
    (s.apply p).check = true := by
  induction s with
  | empty => exact ap
  | exchange _ _ ih => exact ih ok
  | supply prior t ih => exact Bool.and_eq_true_iff.mpr (.intro ok.2 (ih ok.1))

private theorem Substitutions.together {source target b c} (s : Substitutions h source target)
    (l : Tree .full h source b) (r : Tree .full h source c) :
    Together (s.apply (.withR l r)).shape (s.apply l).shape (s.apply r).shape := by
  induction s with
  | empty => exact forkTogether (.pair _ _)
  | exchange prev route ih => exact exchangeTogether ih route.route
  | supply prev p ih => exact cutTogether ih p.shape

theorem Substitutions.with_iff {source target b c} (s : Substitutions h source target)
    (ok : s.Accepted) (l : Tree .full h source b) (r : Tree .full h source c)
    (al : l.check = true) (ar : r.check = true) :
    Terminates (s.apply (.withR l r)) <-> Terminates (s.apply l) /\ Terminates (s.apply r) :=
  terminates_iff _ _ _ (s.accepts ok _ (Bool.and_eq_true_iff.mpr (.intro al ar)))
    (s.accepts ok _ al) (s.accepts ok _ ar) (s.together l r)

private theorem stripWith {g c} (p : Tree .full h g c) {l r}
    (eq : p.shape = .withR l r) :
    Exists fun a => Exists fun b => Exists fun x : Tree .full h g a => Exists fun y : Tree .full h g b =>
      Exists fun goal : .conj a b = c =>
        p = goal.rec (Tree.withR x y) /\ x.shape = l /\ y.shape = r := by
  cases p <;> simp only [Tree.shape] at eq <;> try cases eq
  rename_i x y
  exact .intro _ (.intro _ (.intro x (.intro y (.intro rfl (.intro rfl (.intro rfl rfl))))))

private theorem copyMember {g k a} (x : Candidates.Saturated h a)
    (p : Tree .full h g a) (q : Tree .full h k a) (aq : q.check = true)
    (same : p.shape = q.shape) (member : x.predicate p) : x.predicate q :=
  (x.sameResultsMember_iff p q (x.membersTerminate _ member).1 aq (fun _ => by rw [same])).mp member

private theorem forkMember {z u v : Skeleton} (pair : Fork z u v) {a b}
    (x : Candidates.Saturated h a) (y : Candidates.Saturated h b) {g k d}
    (t : Tree .full h g (.conj a b)) (l : Tree .full h k a) (r : Tree .full h d b)
    (st : t.shape = z) (sl : l.shape = u) (sr : r.shape = v)
    (atree : t.check = true) (lx : x.predicate l) (ry : y.predicate r) :
    (Candidates.conjunction x y).predicate t := by
  induction pair generalizing g k d with
  | pair =>
    let .intro _ (.intro _ (.intro left (.intro right (.intro goal parts)))) := stripWith t st
    cases goal
    cases parts.1
    let .intro al ar := Bool.and_eq_true_iff.mp atree
    exact Candidates.conjunctionIntro x y _ _ (copyMember x l _ al (sl.trans parts.2.1.symm) lx)
      (copyMember y r _ ar (sr.trans parts.2.2.symm) ry)
  | exchange s f ih =>
    let .intro _ (.intro ps (.intro t' ht)) := Tree.stripExchange t st
    let .intro _ (.intro pl (.intro l' hl)) := Tree.stripExchange l sl
    let .intro _ (.intro pr (.intro r' hr)) := Tree.stripExchange r sr
    rw [ht.1] at atree |-
    rw [hl.1] at lx
    rw [hr.1] at ry
    exact ((Candidates.conjunction x y).exchangeMember_iff ps t').mpr
      (ih t' l' r' ht.2 hl.2 hr.2 atree ((x.exchangeMember_iff pl l').mp lx) ((y.exchangeMember_iff pr r').mp ry))

/-- Additive conjunction introduction under arbitrary explicit substitutions
    for the shared assumptions. The hypotheses are the two branch memberships
    after the identical substitutions, with arbitrary saturated candidates. -/
theorem Substitutions.withMember {g d a b} (s : Substitutions h g d) (ok : s.Accepted)
    (x : Candidates.Saturated h a) (y : Candidates.Saturated h b)
    (l : Tree .full h g a) (r : Tree .full h g b) (al : l.check = true) (ar : r.check = true)
    (lx : x.predicate (s.apply l)) (ry : y.predicate (s.apply r)) :
    (Candidates.conjunction x y).predicate (s.apply (.withR l r)) := by
  let left := s.apply l
  let right := s.apply r
  let tree := s.apply (.withR l r)
  have atree : tree.check = true := s.accepts ok _ (Bool.and_eq_true_iff.mpr (.intro al ar))
  let .intro n ln := (x.membersTerminate left lx).2
  let .intro m rm := (y.membersTerminate right ry).2
  have leftE : left.shape.Evaluates (left.reduce n).val.shape := .intro n
    (.intro (left.shape_reduce n (s.accepts ok _ al)).symm ((left.reduce n).val.shape_active.trans ln))
  have rightE : right.shape.Evaluates (right.reduce m).val.shape := .intro m
    (.intro (right.shape_reduce m (s.accepts ok _ ar)).symm ((right.reduce m).val.shape_active.trans rm))
  let .intro z (.intro e fork) := (s.together l r).1 _ _ leftE rightE
  let .intro fuel run := e
  have eq : (tree.reduce fuel).val.shape = z := (tree.shape_reduce fuel atree).trans run.1
  apply ((Candidates.conjunction x y).reduceMember_iff tree fuel atree).mp
  exact forkMember fork x y _ _ _ eq rfl rfl (tree.reduceAccepted fuel atree)
    ((x.reduceMember_iff left n (s.accepts ok _ al)).mpr lx)
    ((y.reduceMember_iff right m (s.accepts ok _ ar)).mpr ry)

end SharedUse
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
