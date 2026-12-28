import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
namespace Route

/-- Insert a gap at the index of a consumed occurrence. -/
def skipAt (i j : Nat) := if j < i then j else j + 1

private theorem skip_zero (j : Nat) : skipAt 0 j = j + 1 := by simp [skipAt]
private theorem skip_succ_zero (i : Nat) : skipAt (i+1) 0 = 0 := by simp [skipAt]
private theorem skip_succ_succ (i j : Nat) : skipAt (i+1) (j+1) = skipAt i j + 1 := by
  simp only [skipAt, Nat.add_lt_add_iff_right]; split <;> rfl

/-- The residual route agrees with the original on every unselected wire. -/
theorem residual_skip (s : Route) (i j : Nat) :
    skipAt (s.pull i).1 (((s.pull i).2.pull j).1) = (s.pull (skipAt i j)).1 := by
  induction s generalizing i j with
  | nil => rfl
  | cons r ih =>
    cases i with
    | zero => simp [Route.pull, skip_zero]
    | succ i =>
      cases j with
      | zero => simp [Route.pull, pull_keep_zero, skip_succ_zero]
      | succ j => simp [Route.pull, pull_keep_succ, skip_succ_succ, ih]
  | swap =>
    cases i with
    | zero =>
      cases j <;> simp [Route.pull, skip_zero, skip_succ_zero, skip_succ_succ]
    | succ i =>
      cases i with
      | zero => cases j <;> simp [Route.pull, skip_zero, skip_succ_zero, skip_succ_succ]
      | succ i =>
        cases j with
        | zero => simp [Route.pull, skip_succ_zero, skip_succ_succ]
        | succ j => cases j <;> simp [Route.pull, skip_succ_zero, skip_succ_succ]
  | trans r t ir it =>
    change skipAt (r.pull (t.pull i).1).1
      (((r.pull (t.pull i).1).2).pull (((t.pull i).2.pull j).1)).1 = _
    rw [ir, it]; rfl

def Same (s t : Route) := forall i, (s.pull i).1 = (t.pull i).1

theorem Same.residual {s t : Route} (eq : Same s t) (i : Nat) :
    Same (s.pull i).2 (t.pull i).2 := by
  intro j
  have same := (residual_skip s i j).trans ((eq _).trans (residual_skip t i j).symm)
  rw [eq i] at same
  unfold skipAt at same
  split at same <;> split at same <;> omega

theorem Same.keep {s t : Route} (eq : Same s t) : Same s.keep t.keep := by
  intro i
  cases i with
  | zero => simp [pull_keep_zero]
  | succ i => simpa only [pull_keep_succ, Nat.add_right_cancel_iff] using eq i

theorem Same.under {s t : Route} (eq : Same s t) (n : Nat) : Same (under n s) (under n t) := by
  induction n with
  | zero => exact eq
  | succ n ih => exact ih.keep


theorem reverse_cancel (s : Route) (i : Nat) : (s.reverse.pull (s.pull i).1).1 = i := by
  induction s generalizing i with
  | nil => rfl
  | cons s ih => cases i <;> simp [reverse, pull, ih]
  | swap => cases i with | zero => rfl | succ i => cases i <;> rfl
  | trans r t ir it => change (t.reverse.pull (r.reverse.pull (r.pull (t.pull i).1).1).1).1 = i; rw [ir,it]

theorem cancel_reverse (s : Route) (i : Nat) : (s.pull (s.reverse.pull i).1).1 = i := by
  induction s generalizing i with
  | nil => rfl
  | cons s ih => cases i <;> simp [reverse, pull, ih]
  | swap => cases i with | zero => rfl | succ i => cases i <;> rfl
  | trans r t ir it => change (r.pull (t.pull (t.reverse.pull (r.reverse.pull i).1).1).1).1 = i; rw [it,ir]

theorem front_residual (i : Nat) : Same ((front i).pull 0).2 .nil := by
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    change Same (.trans (((keep (front i)).pull 1).2) .nil) .nil
    rw [pull_keep_succ]
    exact ih.keep

end Route

namespace Contextual
open Skeleton SharedUse

private def wrap : List Route -> Skeleton -> Skeleton
  | [], q => q
  | r :: rs, q => exchange r (wrap rs q)

private def routing : List Route -> Route
  | [] => .nil
  | r :: rs => .trans (routing rs) r

private def remaining : List Route -> Nat -> List Route
  | [], _ => []
  | r :: rs, i => (r.pull i).2 :: remaining rs (r.pull i).1

private theorem remaining_route (rs : List Route) (i : Nat) :
    Route.Same (routing (remaining rs i)) (((routing rs).pull i).2) := by
  induction rs generalizing i with
  | nil => exact fun _ => rfl
  | cons r rs ih => exact fun j => ih (r.pull i).1 (((r.pull i).2.pull j).1)

private theorem under_route (n : Nat) (rs : List Route) :
    Route.Same (routing (rs.map (Route.under n))) (Route.under n (routing rs)) := by
  induction n with
  | zero => simp [Route.under]; exact fun _ => rfl
  | succ n ih =>
    have lift (ls : List Route) : Route.Same (routing (ls.map Route.keep)) (routing ls).keep := by
      induction ls with
      | nil => exact fun _ => rfl
      | cons r rs rec =>
        intro i
        cases i with
        | zero =>
          change ((routing (rs.map Route.keep)).pull (r.keep.pull 0).1).1 = _
          rw [Route.pull_keep_zero, rec, Route.pull_keep_zero, Route.pull_keep_zero]
        | succ i =>
          change ((routing (rs.map Route.keep)).pull (r.keep.pull (i+1)).1).1 = _
          rw [Route.pull_keep_succ, rec, Route.pull_keep_succ, Route.pull_keep_succ]
          rfl
    intro i
    rw [show rs.map (Route.under (n+1)) = (rs.map (Route.under n)).map Route.keep by rw [List.map_map]; rfl]
    exact (lift _ i).trans (ih.keep i)

private theorem consume_wrap (v q : Skeleton) (rs : List Route) (i : Nat) :
    v.consume (wrap rs q) i =
      wrap ((remaining rs i).map (Route.under v.width)) (v.consume q (((routing rs).pull i).1)) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    change v.consume (exchange r (wrap rs q)) i = _
    rw [consume.eq_def]
    change exchange _ (v.consume (wrap rs q) (r.pull i).1) = _
    rw [ih]; rfl

/-- The two exterior exchange sequences select identical occurrences in
    the same inner proof, including when adjacent formulas are equal. -/
private def Routed (p q : Skeleton) : Prop :=
  Exists fun ls => Exists fun rs => Exists fun core =>
    p = wrap ls core /\ q = wrap rs core /\ Route.Same (routing ls) (routing rs)

private theorem Routed.sym {p q : Skeleton} (r : Routed p q) : Routed q p := by
  let .intro ls (.intro rs (.intro z (.intro l (.intro t pos)))) := r
  exact .intro rs (.intro ls (.intro z (.intro t (.intro l (fun i => (pos i).symm)))))

private theorem Routed.exchange {p q : Skeleton} (rel : Routed p q) (r : Route) :
    Routed (exchange r p) (exchange r q) := by
  let .intro ls (.intro rs (.intro z (.intro hp (.intro hq pos)))) := rel
  rw [hp, hq]
  exact .intro (r :: ls) (.intro (r :: rs) (.intro z (.intro rfl (.intro rfl (fun i => pos (r.pull i).1)))))

private theorem Routed.interact {p q : Skeleton} (r : Routed p q) (v : Skeleton) :
    Routed (interact v p) (interact v q) := by
  by_cases id : v = .id
  . subst v; exact r
  have root (t : Skeleton) : Skeleton.interact v t = v.consume t 0 := by unfold Skeleton.interact; split <;> simp_all
  let .intro ls (.intro rs (.intro z (.intro hp (.intro hq pos)))) := r
  rw [hp, hq]
  rw [root, root, consume_wrap, consume_wrap, pos 0]
  refine .intro _ (.intro _ (.intro _ (.intro rfl (.intro rfl ?_))))
  intro i
  apply (under_route _ _ i).trans
  apply Eq.trans _ (under_route _ _ i).symm
  apply Route.Same.under _ v.width i
  intro j
  exact (remaining_route ls 0 j).trans (((pos.residual 0) j).trans (remaining_route rs 0 j).symm)

private def Forward (p q : Skeleton) := forall z, p.Evaluates z ->
  Exists fun w => q.Evaluates w /\ Routed z w

private theorem wrapper (rs : List Route) : SweepWrapper (wrap rs) := by
  induction rs with
  | nil => exact .mk (fun _ => rfl) (fun _ => rfl)
  | cons r rs ih => exact .mk ih.active (fun p => congrArg (exchange r) (ih.sweep p))

private theorem Routed.forward {p q : Skeleton} (rel : Routed p q) : Forward p q := by
  let .intro ls (.intro rs (.intro core (.intro hp (.intro hq pos)))) := rel
  rw [hp, hq]
  intro z ez
  let .intro v ev := (wrapper ls).invert ez
  exact .intro _ (.intro ((wrapper rs).eval ev.1) (.intro ls (.intro rs (.intro v (.intro ev.2 (.intro rfl pos))))))

private theorem Forward.exchange {p q : Skeleton} (rel : Forward p q) (r : Route) :
    Forward (.exchange r p) (.exchange r q) := by
  intro z ez
  let .intro _ ex := ez.exchange_inv
  let .intro _ w := rel _ ex.1
  rw [ex.2]
  exact .intro _ (.intro (w.1.exchange r) (Routed.exchange w.2 r))

private theorem Forward.supply {p q : Skeleton} (rel : Forward p q) (v : Skeleton) :
    Forward (.cut v p) (.cut v q) := by
  intro z ez
  let .intro v0 (.intro p0 inputs) := ez.cut_inputs
  let .intro q0 hq := rel _ inputs.2
  let .intro w done := (hq.2.interact v0).forward z ((evaluates_cut_iff inputs.1 inputs.2 z).mp ez)
  exact .intro w (.intro ((evaluates_cut_iff inputs.1 hq.1 w).mpr done.1) done.2)

variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private theorem Forward.substitutions {g k c} (s : Substitutions h g k) {p q : Tree .full h g c}
    (same : Forward p.shape q.shape) : Forward (s.apply p).shape (s.apply q).shape := by
  induction s with
  | empty => exact same
  | exchange _ r ih => exact ih.exchange r.route
  | supply _ p ih => exact ih.supply p.shape

private theorem insideMember {g a} (x : Candidates.Saturated h a) (t : Tree .full h g a)
    {ls z} (shape : t.shape = wrap ls z) (member : x.predicate t) :
    Exists fun g' => Exists fun base : Tree .full h g' a => base.shape = z /\ x.predicate base := by
  induction ls generalizing g with
  | nil => exact .intro _ (.intro t (.intro shape member))
  | cons r rs ih =>
    let .intro _ (.intro perm (.intro tail ht)) := t.stripExchange shape
    rw [ht.1] at member
    exact ih tail ht.2 ((x.exchangeMember_iff perm tail).mp member)

private theorem Routed.member {g k a} (x : Candidates.Saturated h a)
    (p : Tree .full h g a) (q : Tree .full h k a) (rel : Routed p.shape q.shape)
    (aq : q.check = true) (pm : x.predicate p) : x.predicate q := by
  let .intro ls (.intro rs (.intro z (.intro hp (.intro hq _)))) := rel
  let .intro _ (.intro base (.intro hb m)) := insideMember x p hp pm
  apply x.member_of_exchanges base q aq _ m
  rw [hb,hq]
  exact wrappedExchanges rs
where
  wrappedExchanges (ls : List Route) {v : Skeleton} : Candidates.Exchanges v (wrap ls v) := by
    induction ls with
    | nil => exact .same
    | cons r rs ih => exact .wrap r ih

private theorem Forward.member {g k a} (x : Candidates.Saturated h a)
    (p : Tree .full h g a) (q : Tree .full h k a) (rel : Forward p.shape q.shape)
    (aq : q.check = true) (pm : x.predicate p) : x.predicate q := by
  let .intro ap (.intro n done) := x.membersTerminate _ pm
  have ep : p.shape.Evaluates (p.reduce n).val.shape := .intro n
    (.intro (p.shape_reduce n ap).symm ((p.reduce n).val.shape_active.trans done))
  let .intro _ (.intro (.intro m (.intro out _)) r) := rel _ ep
  apply (x.reduceMember_iff q m aq).mp
  apply Routed.member x (p.reduce n).val (q.reduce m).val _ (q.reduceAccepted _ aq)
    ((x.reduceMember_iff p n ap).mpr pm)
  rwa [q.shape_reduce m aq, out]

private theorem Forward.valid (I : Assignment h) {g c} {p q : Tree .full h g c}
    (rel : Forward p.shape q.shape) (aq : q.check = true) (v : Valid I p) : Valid I q := by
  intro k s ok
  exact (rel.substitutions s).member (I c) _ _ (s.accepts (ok.accepted s) q aq) (v s ok)

/-- Removing an exchange preserves validity under every future reducible
    substitution, including substitutions at either of two equal occurrences. -/
theorem validExchange_iff (I : Assignment h) {g k a} (r : Permutation g k) (p : Tree .full h g a) :
    Valid I (.exchange r p) <-> Valid I p := by
  constructor
  . intro m
    have m' : Valid I (.exchange r.reverse (.exchange r p)) := valid_apply I _ m (.exchange .empty r.reverse) trivial
    have eq : Routed (Tree.exchange r.reverse (.exchange r p)).shape p.shape :=
      .intro [r.reverse.route,r.route] (.intro [] (.intro p.shape (.intro rfl (.intro rfl (by
        intro i
        change (r.route.pull (r.reverse.route.pull i).1).1 = i
        rw [Permutation.route_reverse, Route.cancel_reverse])))))
    intro _ s ok
    exact eq.forward.valid I ((I _).membersTerminate _ (m .empty trivial)).1 m' s ok
  . intro m
    intro _ s ok
    exact valid_apply I p m (.exchange .empty r) trivial s ok

private theorem focusedForward {g d rest a c} (p : Tree .full h g a) (q : Tree .full h d c)
    (i : Focus a d rest) (ap : p.check = true) (aq : q.check = true) (fp : p.hasCut = false)
    (fq : q.hasCut = false) (nonId : Not (p.shape = .id)) :
    Forward (Tree.cut p (.exchange i.front q)).shape (p.consumerCut q i).tree.shape := by
  rw [Tree.shape_consumerCut p q i ap aq fp fq]
  intro z ez
  have et := (evaluates_cut_iff (.done (p.shape_active.trans fp))
    (.done (show (exchange i.front.route q.shape).active = false from q.shape_active.trans fq)) z).mp ez
  have form : interact p.shape (exchange i.front.route q.shape) =
      exchange (Route.under p.shape.width ((Route.front i.index).pull 0).2)
        (p.shape.consume q.shape i.index) := by
    rw [show interact p.shape (exchange i.front.route q.shape) =
      p.shape.consume (exchange i.front.route q.shape) 0 from by unfold interact; split <;> simp_all]
    rw [consume.eq_def, Focus.route_front]
    change exchange _ (p.shape.consume q.shape (((Route.front i.index).pull 0).1)) = _
    rw [Route.front_at_zero]
  rw [form] at et
  let .intro w ew := et.exchange_inv
  refine .intro w (.intro ew.1 (.intro [_] (.intro [] (.intro w (.intro ew.2 (.intro rfl ?_))))))
  intro j
  have identity := (Route.front_residual i.index).under p.shape.width j
  have nils (n : Nat) : Route.under n .nil = .nil := by induction n <;> simp [Route.under, Route.keep, *]
  change ((Route.under p.shape.width ((Route.front i.index).pull 0).2).pull j).1 = j
  simpa only [nils, Route.pull] using identity

/-- After reducing both operands to cut-free trees, direct routing to an arbitrary
    occurrence preserves validity. The added front exchange leaves a route
    on the unselected slots. Its occurrence action is the identity. -/
theorem validFocused (I : Assignment h) {g d rest a c}
    (p : Tree .full h g a) (q : Tree .full h d c) (i : Focus a d rest)
    (pm : (I a).predicate p) (vq : Valid I q) (fp : p.hasCut = false) (fq : q.hasCut = false)
    (nonId : Not (p.shape = .id)) : Valid I (p.consumerCut q i).tree := by
  have ap := ((I a).membersTerminate _ pm).1
  have aq := ((I c).membersTerminate _ (vq .empty trivial)).1
  have expanded : Valid I (.cut p (.exchange i.front q)) := valid_apply I _ vq (.supply (.exchange .empty i.front) p) (.intro trivial pm)
  have obs := focusedForward p q i ap aq fp fq nonId
  intro _ s ok
  exact obs.valid I ((p.consumerCut q i).acceptance (Bool.and_eq_true_iff.mpr (.intro ap aq))) expanded s ok

theorem GeneratorValid.focused {I : Assignment h} {g d rest a c} {q : Tree .full h d c}
    (vq : GeneratorValid I q) (p : Tree .full h g a) (i : Focus a d rest)
    (pm : (I a).predicate p) (gen : AdmissibleInput p) (fp : p.hasCut = false) (fq : q.hasCut = false)
    (nonId : Not (p.shape = .id)) : GeneratorValid I (p.consumerCut q i).tree := by
  have ap := ((I a).membersTerminate _ pm).1
  have aq := ((I c).membersTerminate _ (vq .empty trivial trivial)).1
  have accepted := (p.consumerCut q i).acceptance (Bool.and_eq_true_iff.mpr (.intro ap aq))
  have expanded : GeneratorValid I (.cut p (.exchange i.front q)) := vq.apply (.supply (.exchange .empty i.front) p) (.intro trivial pm) (.intro trivial gen)
  intro k s ok gs
  exact ((focusedForward p q i ap aq fp fq nonId).substitutions s).member (I c) _ _
    (s.accepts (ok.accepted s) _ accepted) (expanded s ok gs)


private theorem thinPermutation {X : Type} {g d : List X} (r : Permutation g d)
    (thin : g.length <= 1) : g = d /\ Route.Same r.route .nil := by
  induction r with
  | nil => exact .intro rfl (fun _ => rfl)
  | cons a r ih =>
    let .intro ctx same := ih (by simp only [List.length_cons] at thin; omega)
    exact .intro (congrArg (a :: .) ctx) same.keep
  | swap => simp at thin
  | trans r t ir it =>
    let .intro ctx left := ir thin
    let .intro eq right := it (by rwa [<- ctx])
    refine .intro (ctx.trans eq) ?_
    intro i
    exact (left (t.route.pull i).1).trans (right i)

private theorem Routed.thinExchange {p q} (rel : Routed p q) (r : Route) (same : Route.Same r .nil) :
    Routed (.exchange r p) q := by
  let .intro ls (.intro rs (.intro z (.intro ep (.intro eq indices)))) := rel
  rw [ep]
  refine .intro (r :: ls) (.intro rs (.intro z (.intro rfl (.intro eq ?_))))
  intro i
  exact (congrArg (fun j => ((routing ls).pull j).1) (same i)).trans (indices i)

private theorem rightIdentityResults {v t} (finish : Skeleton.Evaluates v t) :
    Skeleton.SameResults (.cut v .id) v := by
  have hit : interact t .id = t := by cases t <;> rfl
  intro z
  rw [evaluates_cut_iff finish (.done rfl) z, hit]
  exact (finish.sameResults z).symm

private theorem Forward.generatorValid {I : Assignment h} {g k a} {p : Tree .full h g a} {q : Tree .full h k a}
    (rel : Forward p.shape q.shape) (ctx : g = k) (aq : q.check = true) (valid : GeneratorValid I p) :
    GeneratorValid I q := by
  subst k
  intro _ s ok gen
  exact (rel.substitutions s).member (I a) _ _ (s.accepts (ok.accepted s) q aq) (valid s ok gen)

private theorem sameResultsForward {p q} (same : Skeleton.SameResults p q) : Forward p q := by
  intro z ez
  exact .intro z (.intro ((same z).mp ez) (.intro [] (.intro [] (.intro z (.intro rfl (.intro rfl (fun _ => rfl)))))))

/-- The prefix before the identity assumption receives its first supplier. -/
def OnlyExchanges {g k} : Substitutions h g k -> Prop
  | .empty => True
  | .exchange s _ => OnlyExchanges s
  | .supply _ _ => False

private theorem waitingIdentity {a k} (s : Substitutions h [a] k) (waiting : OnlyExchanges s) :
    k = [a] /\ Routed (s.apply (.id : Tree .full h [a] a)).shape .id /\ s.Accepted := by
  induction s with
  | empty => exact .intro rfl (.intro (.intro [] (.intro [] (.intro .id (.intro rfl (.intro rfl (fun _ => rfl)))))) trivial)
  | exchange _ r ih =>
    let .intro eq (.intro run ok) := ih waiting
    have thin := thinPermutation r (by rw [eq]; exact Nat.le_refl 1)
    exact .intro (thin.1.symm.trans eq) (.intro (run.thinExchange r.route thin.2) ok)
  | supply => contradiction

private theorem plugIdentity {I : Assignment h} {g a} {q : Tree .full h [a] a}
    (waiting : Routed q.shape .id) (ok : q.check = true) (p : Tree .full h g a)
    (input : GeneratorValid I p) : GeneratorValid I (.cut p q) := by
  let id : Tree .full h [a] a := .id
  let .intro ap terminates := (I a).membersTerminate _ (input .empty trivial trivial)
  let .intro z ez := p.evaluates_of_terminates ap terminates
  have rel : Forward p.shape (Tree.cut p id).shape :=
    sameResultsForward (fun y => (rightIdentityResults ez.1 y).symm)
  have initial : GeneratorValid I (.cut p id) := by
    intro _ s good gs
    exact rel.generatorValid (List.append_nil _).symm (Bool.and_eq_true_iff.mpr (.intro ap rfl)) input s good gs
  have placed : Forward (Tree.cut p id).shape (Tree.cut p q).shape := waiting.sym.forward.supply p.shape
  intro _ s good gs
  exact placed.generatorValid rfl (Bool.and_eq_true_iff.mpr (.intro ap ok)) initial s good gs

/-- A contextual witness for the actual first supplier discharges the
    identity case. Its last rule is arbitrary, even at a reusable formula.
    Every subsequent generator schedule can act on the supplier's captures. -/
theorem identitySubstitution {I : Assignment h} {g a} (p : Tree .full h g a) (input : GeneratorValid I p)
    (s : Substitutions h [a] [a]) (before : OnlyExchanges s) :
    GeneratorValid I (.cut p (s.apply (.id : Tree .full h [a] a))) := by
  let .intro _ (.intro waiting ok) := waitingIdentity s before
  intro _ tail good gs
  exact plugIdentity waiting (s.accepts ok _ rfl) p input tail good gs

/-- Identity exposes exactly the open-input obligation. Once its single
    assumption has been supplied, every later test acts on that supplier.
    Arbitrary exchanges before the first supply are allowed. -/
theorem generatorValid_identity_iff (I : Assignment h) (a : Formula S N P G) :
    GeneratorValid I (.id : Tree .full h [a] a) <->
      forall {g} (p : Tree .full h g a), (I a).predicate p -> AdmissibleInput p -> GeneratorValid I p := by
  constructor
  . intro v g p mem gp
    have ok := ((I a).membersTerminate _ mem).1
    let .intro z ez := p.evaluates_of_terminates ok ((I a).membersTerminate _ mem).2
    have active : GeneratorValid I (.cut p (.id : Tree .full h [a] a)) :=
      v.apply (.supply .empty p) (.intro trivial mem) (.intro trivial gp)
    have rel : Forward (Tree.cut p (.id : Tree .full h [a] a)).shape p.shape :=
      sameResultsForward (rightIdentityResults ez.1)
    intro _ s good gen
    exact rel.generatorValid (List.append_nil _) ok active s good gen
  . intro inputs
    let id : Tree .full h [a] a := .id
    have steps {k} (s : Substitutions h [a] k) (ok : Reducible I s) (gen : GeneratorInputs s) :
        (k = [a] /\ Routed (s.apply id).shape .id) \/ GeneratorValid I (s.apply id) := by
      induction s with
      | empty =>
        exact .inl (.intro rfl (.intro [] (.intro [] (.intro .id (.intro rfl (.intro rfl (fun _ => rfl)))))))
      | exchange _ r ih =>
        cases ih ok gen with
        | inl prev =>
          have thin := thinPermutation r (by rw [prev.1]; exact Nat.le_refl 1)
          exact .inl (.intro (thin.1.symm.trans prev.1) (prev.2.thinExchange r.route thin.2))
        | inr done =>
          apply Or.inr
          intro _ tail good gs
          exact done.apply (.exchange .empty r) trivial trivial tail good gs
      | @supply b d g prev p ih =>
        cases ih ok.1 gen.1 with
        | inr done =>
          apply Or.inr
          intro _ tail good gs
          exact done.apply (.supply .empty p) (.intro trivial ok.2) (.intro trivial gen.2) tail good gs
        | inl before =>
          let .intro types tail := List.cons.inj before.1
          subst b; subst d
          apply Or.inr
          intro _ t good gs
          exact plugIdentity before.2 (prev.accepts (ok.1.accepted prev) id rfl) p (inputs p ok.2 gen.2) t good gs
    intro _ s ok gen
    cases steps s ok gen with
    | inr done => exact done .empty trivial trivial
    | inl pending =>
      exact pending.2.sym.member (I a) id _ (s.accepts (ok.accepted _) id rfl) ((I a).identityMember)

end Contextual
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
