import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CaptureSubstitution

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open Skeleton SharedUse
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Executing a schedule on a promotion and on its body leaves the same
    outer exchanges. The capture tags inside the box can change at each cut. -/
private inductive Boxed : Skeleton -> Skeleton -> Prop where
  | box (tags : List Bool) (p : Skeleton) : Boxed (.promote tags p) p
  | exchange {p q} (r : Route) : Boxed p q -> Boxed (.exchange r p) (.exchange r q)

private def Follows (p q : Skeleton) := forall y, q.Evaluates y ->
  Exists fun x => p.Evaluates x /\ Boxed x y

private theorem exchangeFollows {p q} (fs : Follows p q) (r : Route) :
    Follows (.exchange r p) (.exchange r q) := by
  intro z ez
  let .intro y (.intro ey eq) := ez.exchange_inv
  let .intro x (.intro ex box) := fs y ey
  rw [eq]
  exact .intro _ (.intro (ex.exchange r) (.exchange r box))

private theorem Boxed.follows {p q} (box : Boxed p q) : Follows p q := by
  induction box with
  | box tags q =>
    have wrap : SweepWrapper (Skeleton.promote tags) := .mk (fun _ => rfl) (fun _ => rfl)
    exact fun y ey => .intro _ (.intro (wrap.eval ey) (.box tags y))
  | exchange r _ ih => exact exchangeFollows ih r

private theorem Boxed.consume {p q} (box : Boxed p q) (v : Skeleton) {bs}
    (tags : v.reusableTags = some bs) (i : Nat) : Boxed (v.consume p i) (v.consume q i) := by
  induction box generalizing i with
  | box xs q =>
    rw [consume.eq_def (p := v) (t := .promote xs q), tags]
    exact .box _ _
  | exchange r _ ih =>
    simp only [consume.eq_def (p := v) (t := .exchange r _) (i := i)]
    exact .exchange _ (ih _)

private theorem Boxed.interact {p q} (box : Boxed p q) (v : Skeleton)
    (ready : v = .id \/ Exists fun bs => v.reusableTags = some bs) : Boxed (interact v p) (interact v q) := by
  by_cases id : v = .id
  . subst v; exact box
  let .intro bs tags := ready.resolve_left id
  have eq (t : Skeleton) : v.interact t = v.consume t 0 := by unfold Skeleton.interact; split <;> simp_all
  rw [eq, eq]
  exact box.consume v tags 0

private theorem cutFollows {v v0 p q} (ev : v.Evaluates v0)
    (ready : v0 = .id \/ Exists fun bs => v0.reusableTags = some bs)
    (fs : Follows p q) : Follows (.cut v p) (.cut v q) := by
  intro out eo
  let .intro _ (.intro y (.intro _ ey)) := eo.cut_inputs
  let .intro x (.intro ex box) := fs y ey
  let .intro z (.intro ez result) := (box.interact v0 ready).follows out ((evaluates_cut_iff ev ey out).mp eo)
  exact .intro z (.intro ((evaluates_cut_iff ev ex z).mpr ez) result)

private theorem permReusable {g d : Context S N P G} (r : Permutation g d) :
    reusable g = reusable d := by
  induction r with
  | nil => rfl
  | cons a r ih => exact congrArg (reusableFormula a && .) ih
  | swap => simp [reusable, Bool.and_left_comm]
  | trans _ _ ih ik => exact ih.trans ik

private theorem readySupply {g a} (p : Tree .full h g a) (reusableA : reusableFormula a = true)
    (checkedRun : Candidates.CheckedTerminating p) (gen : AdmissibleInput p) :
    reusable g = true /\ Exists fun v => p.shape.Evaluates v /\
      (v = .id \/ Exists fun bs => v.reusableTags = some bs) := by
  let .intro ok (.intro n done) := checkedRun
  let t := (p.reduce n).val
  have ev : p.shape.Evaluates t.shape := .intro n
    (.intro (p.shape_reduce n ok).symm (t.shape_active.trans done))
  cases gen n done with
  | inl id =>
    have ctx : forall {g a} (t : Tree .full h g a), t.shape = .id -> g = [a] := by
      intro g a t eq
      cases t <;> first | rfl | cases eq
    have legal : reusable g = true := by rw [ctx t id]; simpa [reusable] using reusableA
    exact .intro legal (.intro _ (.intro ev (.inl id)))
  | inr gen =>
    cases (reusableFormula_iff a).mp reusableA with
    | inl b =>
      let .intro b eb := b
      let .intro legal (.intro body shape) := gen.1 b eb
      exact .intro legal (.intro _ (.intro ev (.inr (.intro _ (by change t.shape.reusableTags = _; rw [shape]; rfl)))))
    | inr f =>
      let .intro f ef := f
      let .intro legal (.intro _ shape) := gen.2 f ef
      exact .intro legal (.intro _ (.intro ev (.inr (.intro _ (by change t.shape.reusableTags = _; rw [shape]; rfl)))))

private theorem promotionFollows {I : Assignment h} {g k a} (p : Tree .full h g a)
    (legal : reusable g = true) (s : Substitutions h g k) (good : Reducible I s) (gs : GeneratorInputs s) :
    reusable k = true /\ Follows (s.apply (.promote p)).shape (s.apply p).shape := by
  induction s with
  | empty => exact .intro legal (Boxed.box _ _).follows
  | exchange _ perm ih =>
    let .intro ok fs := ih good gs
    exact .intro ((permReusable perm).symm.trans ok) (exchangeFollows fs perm.route)
  | supply _ v ih =>
    let .intro head fs := ih good.1 gs.1
    let .intro can rest := Bool.and_eq_true_iff.mp head
    let .intro caps (.intro z (.intro ez ready)) := readySupply v can ((I _).membersTerminate _ good.2) gs.2
    refine .intro ?_ (cutFollows ez ready fs)
    simp only [reusable, List.all_append] at caps rest |-
    exact Bool.and_eq_true_iff.mpr (.intro caps rest)

private theorem stripPromotion {g c} (p : Tree .full h g c) {tags z}
    (shape : p.shape = .promote tags z) : Exists fun a => Exists fun body : Tree .full h g a =>
    Exists fun goal : .bang a = c => p = goal.rec (Tree.promote body) /\ body.shape = z := by
  cases p <;> simp only [Tree.shape] at shape <;> try cases shape
  exact .intro _ (.intro _ (.intro rfl (.intro rfl rfl)))

private theorem Boxed.member {z y} (box : Boxed z y) {a} (x : Candidates.Saturated h a)
    {g d} (p : Tree .full h g (.bang a)) (q : Tree .full h d a)
    (ep : p.shape = z) (eq : q.shape = y) (ok : p.check = true) (mem : x.predicate q) :
    (Candidates.exponential x).predicate p := by
  induction box generalizing g d with
  | box bs y =>
    let .intro _ (.intro b (.intro goal (.intro form eb))) := stripPromotion p ep
    cases goal
    cases form
    let .intro legal ab := Bool.and_eq_true_iff.mp ok
    apply Candidates.exponentialIntro x b legal
    exact (x.sameResultsMember_iff q b (x.membersTerminate _ mem).1 ab (fun _ => by rw [eq, eb])).mp mem
  | exchange r _ ih =>
    let .intro _ (.intro ps (.intro t et)) := p.stripExchange ep
    let .intro _ (.intro qs (.intro u eu)) := q.stripExchange eq
    rw [et.1] at ok |-
    rw [eu.1] at mem
    exact ((Candidates.exponential x).exchangeMember_iff ps t).mpr
      (ih t u et.2 eu.2 ok ((x.exchangeMember_iff qs u).mp mem))

/-- The actual substituted promotion is an exponential member whenever the
    identically substituted body is a member. Captures may depend on previous
    open substitutions, and the body may start with active cuts. -/
theorem promotionMember {I : Assignment h} {g k a} (x : Candidates.Saturated h a)
    (p : Tree .full h g a) (legal : reusable g = true) (ap : p.check = true)
    (s : Substitutions h g k) (good : Reducible I s) (gen : GeneratorInputs s)
    (mem : x.predicate (s.apply p)) : (Candidates.exponential x).predicate (s.apply (.promote p)) := by
  let body := s.apply p
  let boxed := s.apply (.promote p)
  have ab := (x.membersTerminate _ mem).1
  have ok := s.accepts (good.accepted s) (.promote p) (Bool.and_eq_true_iff.mpr (.intro legal ap))
  let .intro n done := (x.membersTerminate _ mem).2
  have eb : body.shape.Evaluates (body.reduce n).val.shape := .intro n
    (.intro (body.shape_reduce n ab).symm ((body.reduce n).val.shape_active.trans done))
  let .intro z (.intro (.intro fuel (.intro reached _)) pair) := (promotionFollows p legal s good gen).2 _ eb
  apply ((Candidates.exponential x).reduceMember_iff boxed fuel ok).mp
  exact pair.member x _ _ ((boxed.shape_reduce fuel ok).trans reached) rfl (boxed.reduceAccepted fuel ok)
    ((x.reduceMember_iff body n ab).mpr mem)

theorem GeneratorValid.promote {I : Assignment h} {g a} {p : Tree .full h g a}
    (v : GeneratorValid I p) (legal : reusable g = true) (box : I (.bang a) = Candidates.exponential (I a)) :
    GeneratorValid I (.promote p) := by
  intro _ s good gen
  rw [box]
  exact promotionMember (I a) p legal ((I a).membersTerminate _ (v .empty trivial trivial)).1 s good gen (v s good gen)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
