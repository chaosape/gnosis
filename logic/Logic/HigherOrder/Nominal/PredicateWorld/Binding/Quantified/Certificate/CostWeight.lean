import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostGain

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
open Value
variable {S : Signature} {N : List (Ty S.arity)}

def Safe : Skeleton -> Prop
  | .id | .oneR => True
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .allR p | .allL p
  | .exR p | .exL p | .exPredR p | .exPredL p | .allPredR p | .allPredL p | .derelict p | .weaken p
  | .contract p => Safe p
  | .promote bs p => bs.all id = true /\ Safe p
  | .cut p q | .tensorR p q | .lolliL p q => Safe p /\ Safe q
  | _ => False

/-- Exchange is free in the polynomial. A separate coordinate pays for
    the exchanges of a producer even when crossing a promotion adds an
    extra route on its consumer. -/
def weight : Skeleton -> Nat
  | .cut p q => (weight p + 4) * (weight q + 4)
  | .tensorR p q | .lolliL p q => (weight p + 10) * (weight q + 10)
  | .exchange _ p => weight p
  | .oneL p | .tensorL p | .lolliR p | .allR p | .allL p
  | .exR p | .exL p | .exPredR p | .exPredL p | .allPredR p | .allPredL p | .derelict p | .weaken p
  | .contract p | .promote _ p => weight p + 8
  | _ => 1

def routes : Skeleton -> Nat
  | .cut p q => 3 * routes p + routes q
  | .tensorR p q | .lolliL p q => routes p + routes q
  | .exchange _ p => routes p + 1
  | .oneL p | .tensorL p | .lolliR p | .allR p | .allL p
  | .exR p | .exL p | .exPredR p | .exPredL p | .allPredR p | .allPredL p | .derelict p | .weaken p
  | .contract p | .promote _ p => routes p
  | _ => 0

def Less (x y : Skeleton) :=
  weight x < weight y \/ (weight x = weight y /\ routes x < routes y)

/-- Exactly the two principal cases allowed to increase the polynomial. -/
def spend : Skeleton -> Skeleton -> Bool
  | .promote _ _, .contract _ | .promote _ _, .weaken _ => true
  | _, _ => false

def spends (p : Skeleton) : Skeleton -> Nat -> Bool
  | .exchange r q, i => spends p q (r.pull i).1
  | .lolliR q, i => spends p q (i+1)
  | .allR q, i | .allPredR q, i | .exR q, i | .exPredR q, i => spends p q i
  | .oneL q, i+1 | .weaken q, i+1 => spends p q i
  | .derelict q, i+1 | .allL q, i+1 | .allPredL q, i+1 | .exL q, i+1 | .exPredL q, i+1 => spends p q (i+1)
  | .tensorL q, i+1 | .contract q, i+1 => spends p q (i+2)
  | .tensorR q r, i => if i < q.width then spends p q i else spends p r (i-q.width)
  | .lolliL q r, i+1 => if i < q.width then spends p q i else spends p r (i-q.width+1)
  | .promote _ q, i => if p.reusableTags.isSome then spends p q i else false
  | q, _ => spend p q

private theorem safeContract {bs : List Bool} (h : bs.all id = true) {p} (a : Safe p) :
    Safe (Skeleton.contractList bs p) := by
  induction bs generalizing p with
  | nil => exact a
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, id_eq] at h
    rw [Skeleton.contractList, h.1, Safe]
    exact ih h.2 a

private theorem safeWeaken {bs : List Bool} (h : bs.all id = true) {p} (a : Safe p) :
    Safe (Skeleton.weakenList bs p) := by
  induction bs with
  | nil => exact a
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, id_eq] at h
    rw [h.1]; exact ih h.2

inductive Tag where
  | one | tensor | lolli | all | ex | allPred | exPred | box
  deriving DecidableEq

def introTag : Skeleton -> Option Tag
  | .oneR => some .one
  | .tensorR _ _ => some .tensor
  | .lolliR _ => some .lolli
  | .allR _ => some .all
  | .exPredR _ => some .exPred
  | .exR _ => some .ex
  | .allPredR _ => some .allPred
  | .promote _ _ => some .box
  | _ => none

def elimTag : Skeleton -> Option Tag
  | .oneL _ => some .one
  | .tensorL _ => some .tensor
  | .lolliL _ _ => some .lolli
  | .allL _ => some .all
  | .exPredL _ => some .exPred
  | .exL _ => some .ex
  | .allPredL _ => some .allPred
  | .derelict _ | .weaken _ | .contract _ => some .box
  | _ => none

def Matched (p q : Skeleton) := forall k, introTag p = some k -> elimTag q = some k

def Paid (p q t : Skeleton) (b : Bool) (R : Prop) :=
  Safe t /\ (b = false -> weight t <= weight (.cut p q) /\ (R -> Less t (.cut p q)))

local macro "arith_weight" : tactic => `(tactic|
  (simp only [weight, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] at * <;> omega))

private theorem principal (p q : Skeleton) (hp : Safe p) (hq : Safe q)
    (right : introTag p = none -> p = .id) :
    Paid p q (Skeleton.principal p q) (spend p q) (Matched p q) := by
  rw [Skeleton.principal.eq_def]
  split <;> simp only [Safe, Paid, spend, Bool.true_eq_false, false_implies, and_true] at *
  all_goals first
    | contradiction
    | solve | apply safeContract hp.1; exact And.intro hp (.intro hp hq)
    | solve | apply safeWeaken hp.1 hq
    | solve
      | refine .intro (by grind) ?_
        intros
        refine .intro ?_ (fun _ => Or.inl ?_) <;> arith_weight
    | skip
  refine .intro (.intro hp hq) (fun _ => .intro (Nat.le_refl _) ?_)
  intro matched
  exfalso
  cases p <;> first
    | solve | have bad := right rfl; grind only
    | specialize matched _ rfl
  all_goals cases q <;> first | solve | cases matched | grind only

private theorem produced (d : Demand) (p q : Skeleton) (hp : Safe p) (hq : Safe q)
    (free : p.active = false) :
    Paid p q (Skeleton.produce d p q) (spend p q) (Matched p q) := by
  cases p
  all_goals first
    | solve | simp only [Safe, Skeleton.active] at hp free <;> contradiction
    | exact principal _ q hp hq (by intro no; first | rfl | cases no)
    | skip
  all_goals simp only [Skeleton.produce, Paid, Safe, spend, Less, weight, routes] at *
  all_goals refine .intro (by grind) (fun _ => .intro ?_ (fun _ => ?_)) <;>
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at * <;>
      first | omega | grind only


private theorem fallback (p : Skeleton) (bs : List Bool) (q : Skeleton) (i) (hp : Safe p)
    (hq : Safe (.promote bs q)) (free : p.active = false) (none : p.reusableTags = Option.none) :
    Paid p (.promote bs q) (Skeleton.produce (Focus.reuseDemand bs[i]?) p
      (.exchange (.front i) (.promote bs q))) false
      (forall k, introTag p = some k -> k = .box) := by
  cases p <;> simp only [Safe, Skeleton.active, Skeleton.reusableTags, reduceCtorEq] at hp free none
  all_goals try contradiction
  all_goals simp only [Skeleton.produce, Skeleton.principal, Paid, Safe, introTag, Less, weight,
    routes, true_and, true_implies, Option.some.injEq, reduceCtorEq, forall_eq', false_implies] at *
  all_goals refine .intro (by grind) ?_ <;>
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] <;>
    grind only

def Ready (p : Skeleton) : Skeleton -> Nat -> Prop
  | .oneR, _ | .cut _ _, _ => False
  | .exchange r q, i => Ready p q (r.pull i).1
  | .promote _ _, _ => forall k, introTag p = some k -> k = .box
  | q@(.oneL _), i | q@(.tensorL _), i | q@(.lolliL _ _), i
  | q@(.derelict _), i | q@(.contract _), i | q@(.weaken _), i
  | q@(.exPredL _), i | q@(.allL _), i | q@(.exL _), i | q@(.allPredL _), i => i = 0 -> Matched p q
  | _, _ => True

private theorem principalReady (d) (p q : Skeleton) (hp : Safe p) (hq : Safe q)
    (free : p.active = false) (e : Ready p q 0 -> Matched p q) :
    Paid p q (Skeleton.produce d p q) (spend p q) (Ready p q 0) := by
  have v := produced d p q hp hq free
  exact .intro v.1 (fun h => .intro (v.2 h).1 (fun r => (v.2 h).2 (e r)))

private theorem safeAppend {bs ts : List Bool} (i : Nat)
    (h : bs.all id = true) (k : ts.all id = true) :
    (bs ++ ts.eraseIdx i).all id = true := by
  simp only [List.all_append, h, Bool.true_and]
  exact List.all_eq_true.mpr (fun b hb => List.all_eq_true.mp k b (List.mem_of_mem_eraseIdx hb))

set_option maxHeartbeats 1800000 in
theorem routed (p q : Skeleton) (i : Nat) (hp : Safe p) (hq : Safe q) (free : p.active = false) :
    Paid p q (p.consume q i) (spends p q i) (Ready p q i) := by
  induction q generalizing i <;> simp only [Safe] at hq <;> try contradiction
  case oneR => exact .intro (.intro hp hq) (fun _ => .intro (Nat.le_refl _) (fun h => False.elim h))
  case cut => exact .intro (.intro hp hq) (fun _ => .intro (Nat.le_refl _) (fun h => False.elim h))
  case exchange r q ih =>
    rw [Skeleton.consume.eq_def]
    have h := ih (r.pull i).1 hq
    simp only [spends, Ready, Paid, Safe, Less, weight, routes] at *
    grind only
  case promote bs q ih =>
    rw [Skeleton.consume.eq_def, spends]
    dsimp only
    cases tags : p.reusableTags with
    | none => exact fallback _ _ _ _ hp hq free tags
    | some ts =>
      have ht : ts.all id = true := by
        cases p <;> simp only [Skeleton.reusableTags, reduceCtorEq, Option.some.injEq] at tags
        all_goals first | contradiction | subst ts; exact hp.1
      have h := ih i hq.2
      refine .intro (.intro (safeAppend i ht hq.1) h.1) ?_
      intro light
      have le := (h.2 light).1
      simp only [Less, weight, Nat.mul_add, Nat.add_mul] at *
      omega
  case' tensorR a b ia ib =>
    have leftBound (j) (h : spends p a j = false) :=
      Nat.mul_le_mul_right (weight b) (((ia j hq.1).2 h).1)
    have rightBound (j) (h : spends p b j = false) :=
      Nat.mul_le_mul_right (weight a) (((ib j hq.2).2 h).1)
  case' lolliL a b ia ib =>
    have leftBound (j) (h : spends p a j = false) :=
      Nat.mul_le_mul_right (weight b) (((ia j hq.1).2 h).1)
    have rightBound (j) (h : spends p b j = false) :=
      Nat.mul_le_mul_right (weight a) (((ib j hq.2).2 h).1)
  all_goals rw [Skeleton.consume.eq_def]; try dsimp only
  all_goals repeat' split
  all_goals first
    | exact principalReady _ _ _ hp hq free (by simp [Ready])
    | skip
  all_goals simp only [spends, spend, Paid, Safe, Less, weight, routes] at *
  all_goals simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] at * <;> grind only


private def formulaTag {P G} : Formula S N P G -> Option Tag
  | .fixed .one => some .one
  | .tensor _ _ => some .tensor
  | .lolli _ _ => some .lolli
  | .all _ _ => some .all
  | .exPred _ _ => some .exPred
  | .ex _ _ => some .ex
  | .allPred _ _ => some .allPred
  | .bang _ => some .box
  | _ => none

private theorem introSound {P G} {h : History S N P G} {g a} (p : Tree .full h g a)
    (k : Tag) (eq : introTag p.shape = some k) : formulaTag a = some k := by
  cases p <;> simp_all [Tree.shape, introTag, formulaTag]

theorem typedReady {P G} {h : History S N P G} {g ds rest a c}
    (p : Tree .full h g a) (q : Tree .full h ds c)
    (i : Focus a ds rest) (ok : q.check = true) (free : q.hasCut = false) (safe : Safe q.shape) :
    Ready p.shape q.shape i.index := by
  induction q with
  | exchange r q ih =>
    rw [Tree.shape, Ready, Permutation.route_pull]
    exact ih p (r.pullback i).selected ok free safe
  | promote =>
    have legal := (Bool.and_eq_true_iff.mp ok).1
    have selected {g rest} (j : Focus a g rest) (hg : reusable g = true) : reusableFormula a = true := by
      induction j with
      | head => exact (Bool.and_eq_true_iff.mp hg).1
      | tail _ ih => exact ih (Bool.and_eq_true_iff.mp hg).2
    intro k hk
    have t := introSound p k hk
    cases (reusableFormula_iff a).mp (selected i legal) with
    | inl box =>
      let .intro _ eq := box
      rw [eq, formulaTag] at t
      exact (Option.some.inj t).symm
    | inr pure =>
      let .intro f eq := pure
      rw [eq] at t
      cases f <;> contradiction
  | oneR => cases i
  | cut => cases free
  | _ =>
    first
    | exact True.intro
    | simp only [Tree.shape, Safe] at safe; contradiction
    | cases i with
      | head => exact fun _ k => introSound p k
      | tail _ => exact fun bad => by cases bad

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
