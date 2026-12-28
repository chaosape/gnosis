import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CaptureSubstitution
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FunctionInteraction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateElimination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open Skeleton SharedUse
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Substitutions can either take every candidate member or use the
    cut-free shape condition of the structural rules. -/
inductive Inputs where
  | arbitrary
  | generators

def Inputs.allows (w : Inputs) {g a} (p : Tree .full h g a) : Prop :=
  match w with
  | .arbitrary => True
  | .generators => AdmissibleInput p

def Inputs.schedule (w : Inputs) {g k} (s : Substitutions h g k) : Prop :=
  match w with
  | .arbitrary => True
  | .generators => GeneratorInputs s

def Inputs.valid (w : Inputs) (I : Assignment h) {g a} (p : Tree .full h g a) : Prop :=
  match w with
  | .arbitrary => Valid I p
  | .generators => GeneratorValid I p

variable {w : Inputs} {I : Assignment h}

private theorem Inputs.valid.member {g a} {p : Tree .full h g a} (v : w.valid I p) : (I a).predicate p := by
  cases w with
  | arbitrary => exact (show Valid I p from v) .empty trivial
  | generators => exact (show GeneratorValid I p from v) .empty trivial trivial

private theorem Inputs.valid.accepted {g a} {p : Tree .full h g a} (v : w.valid I p) : p.check = true :=
  ((I _).membersTerminate _ v.member).1

private theorem Inputs.valid.transfer {g a} {p q : Tree .full h g a} (v : w.valid I p)
    (ok : q.check = true) (eq : SameResults p.shape q.shape) : w.valid I q := by
  cases w with
  | arbitrary => exact (valid_iff_of_results I p q ((I _).membersTerminate _ ((show Valid I p from v) .empty trivial)).1 ok eq).mp v
  | generators =>
    intro _ s good gs
    exact GeneratorValid.of_results v ok eq s good gs

private theorem Inputs.valid.reassociate {g d a} {p : Tree .full h g a} {q : Tree .full h d a}
    (v : w.valid I p) (eq : g = d) (ok : q.check = true) (results : SameResults p.shape q.shape) :
    w.valid I q := by
  cases eq
  exact v.transfer ok results

private theorem Inputs.valid.permute {g d a} {p : Tree .full h g a} (v : w.valid I p) (r : Permutation g d) :
    w.valid I (.exchange r p) := by
  cases w with
  | arbitrary => exact (validExchange_iff I r p).mpr v
  | generators =>
    intro _ s good gs
    exact GeneratorValid.apply v (.exchange .empty r) trivial trivial s good gs

private theorem Inputs.valid.plug {g d a b} {q : Tree .full h (a :: d) b} (v : w.valid I q)
    (p : Tree .full h g a) (pm : (I a).predicate p) (allow : w.allows p) : w.valid I (.cut p q) := by
  cases w with
  | arbitrary =>
    intro _ s good
    exact valid_apply I q v (.supply .empty p) (.intro trivial pm) s good
  | generators =>
    intro _ s good gs
    exact GeneratorValid.apply v (.supply .empty p) (.intro trivial pm) (.intro trivial allow) s good gs

private theorem Inputs.valid.focus {g d rest a c} {q : Tree .full h d c} (v : w.valid I q)
    (p : Tree .full h g a) (i : Focus a d rest) (pm : (I a).predicate p) (allow : w.allows p)
    (fp : p.hasCut = false) (fq : q.hasCut = false) (nonId : Not (p.shape = .id)) :
    w.valid I (p.consumerCut q i).tree := by
  cases w with
  | arbitrary =>
    intro _ s good
    exact validFocused I _ _ i pm v fp fq nonId s good
  | generators =>
    intro _ s good gs
    exact GeneratorValid.focused v _ i pm allow fp fq nonId s good gs

private theorem Inputs.allows.reduce {g a} {p : Tree .full h g a} (ok : w.allows p) (n : Nat) :
    w.allows (p.reduce n).val := by
  cases w with
  | arbitrary => trivial
  | generators =>
    intro m free
    rw [<- Tree.reduceAdd] at free |-
    exact (show AdmissibleInput p from ok) _ free

/-- Exterior exchanges permute the captures only. The first occurrence in
    the body is always the formal argument, even with repeated types. -/
private inductive Closure (w : Inputs) (I : Assignment h) (a b : Formula S N P G) :
    Context S N P G -> Skeleton -> Prop where
  | lambda {g} (p : Tree .full h (a :: g) b) (good : w.valid I p) : Closure w I a b g (.lolliR p.shape)
  | perm {g d z} (r : Permutation g d) (f : Closure w I a b g z) : Closure w I a b d (.exchange r.route z)

private def Reaches (w : Inputs) (I : Assignment h) (a b : Formula S N P G) (g : Context S N P G)
    (s : Skeleton) := Exists fun z => s.Evaluates z /\ Closure w I a b g z

private theorem closeBody {g a b} (p : Tree .full h (a :: g) b) (v : w.valid I p) :
    Reaches w I a b g (.lolliR p.shape) := by
  let .intro ok (.intro n done) := (I b).membersTerminate p v.member
  have run : p.shape.Evaluates (p.reduce n).val.shape := .intro n
    (.intro (p.shape_reduce n ok).symm ((p.reduce n).val.shape_active.trans done))
  have wrap : SweepWrapper lolliR := .mk (fun _ => rfl) (fun _ => rfl)
  exact .intro _ (.intro (wrap.eval run) (.lambda _ (v.transfer (p.reduceAccepted _ ok) run.sameResults)))

private theorem Closure.route {k g d z a b t} (f : Closure w I a b g z) (free : z.active = false)
    (p : Tree .full h k t) (i : Focus t g d) (mem : (I t).predicate p) (allow : w.allows p)
    (fp : p.hasCut = false) (nonId : Not (p.shape = .id)) :
    Reaches w I a b (k ++ d) (consume p.shape z i.index) := by
  induction f generalizing d with
  | lambda body good =>
    have fb : body.hasCut = false := body.shape_active.symm.trans free
    have ap := ((I t).membersTerminate _ mem).1
    let j := Focus.tail (b := a) i
    let moved := (p.consumerCut body j).tree
    let r := Permutation.pullFront a k d
    have v := (good.focus p j mem allow fp fb nonId).permute r
    have reached := closeBody (.exchange r moved) v
    rw [consume.eq_def]
    simp only [moved, r, Tree.shape, Tree.shape_consumerCut p body j ap good.accepted fp fb,
      Permutation.route_pullFront, Tree.shape_width, j, Focus.index] at reached |-
    exact reached
  | perm perm f ih =>
    let back := perm.pullback i
    let .intro y (.intro run closure) := ih free back.selected
    let r := back.exchange.appendLeft k
    rw [consume.eq_def]
    change Reaches _ _ _ _ _ (exchange (.under p.shape.width (perm.route.pull i.index).2)
      (consume p.shape _ (perm.route.pull i.index).1))
    rw [perm.route_pull i]
    refine .intro _ (.intro ?_ (.perm r closure))
    simpa only [r, Tree.shape_width, Permutation.route_left] using run.exchange r.route

private theorem idContext {k t} (p : Tree .full h k t) (eq : p.shape = .id) : k = [t] := by
  cases p <;> first | rfl | cases eq

private theorem reach {g a b d} (body : Tree .full h (a :: g) b) (v : w.valid I body)
    (s : Substitutions h g d) (ok : Reducible I s) (allowed : w.schedule s) :
    Reaches w I a b d (s.apply (.lolliR body)).shape := by
  induction s with
  | empty => exact closeBody body v
  | exchange prev r ih =>
    let .intro z (.intro run closure) := ih ok (by cases w <;> exact allowed)
    exact .intro _ (.intro (run.exchange r.route) (.perm r closure))
  | @supply a' d' k prev p ih =>
    have both : w.schedule prev /\ w.allows p := by
      cases w with
      | arbitrary => exact .intro trivial trivial
      | generators => exact allowed
    let .intro z (.intro run closure) := ih ok.1 both.1
    let .intro ap (.intro n free) := (I _).membersTerminate _ ok.2
    let u := (p.reduce n).val
    have eval : p.shape.Evaluates u.shape :=
      .intro n (.intro (p.shape_reduce n ap).symm (u.shape_active.trans free))
    have exec (out : Skeleton) := evaluates_cut_iff eval run out
    by_cases shortcut : u.shape = .id
    . refine .intro z (.intro ((exec z).mpr (by rw [shortcut]; exact .done run.free)) ?_)
      rw [idContext u shortcut]
      exact closure
    let .intro y (.intro ey next) := closure.route run.free u .head
      (((I _).reduceMember_iff p n ap).mpr ok.2) (both.2.reduce n) free shortcut
    exact .intro y (.intro ((exec y).mpr (by unfold interact; split; contradiction; exact ey)) next)

/-- A continuation may require the result's contextual witness. In
    particular it may make further substitutions into the returned proof. -/
def Receives (w : Inputs) (I : Assignment h) {e b c} (k : Tree .full h (b :: e) c) : Prop :=
  forall {g} (result : Tree .full h g b), w.valid I result -> w.valid I (.cut result k)

theorem Valid.receives {e b c} {k : Tree .full h (b :: e) c} (v : Valid I k) :
    Receives .arbitrary I k := by
  intro g result good
  exact Inputs.valid.plug (w := .arbitrary) (I := I) v result (Inputs.valid.member (w := .arbitrary) good) trivial

theorem GeneratorValid.receivesLinear {e b c} {k : Tree .full h (b :: e) c}
    (v : GeneratorValid I k) (linear : reusableFormula b = false) : Receives .generators I k := by
  intro g result good
  exact Inputs.valid.plug (w := .generators) (I := I) v result (Inputs.valid.member (w := .generators) good)
    (AdmissibleInput.linear result linear)

theorem receivesIdentity (I : Assignment h) (b : Formula S N P G) :
    Receives .generators I (.id : Tree .full h [b] b) := by
  intro g result good
  intro _ s ok gs
  exact identitySubstitution result good .empty trivial s ok gs

private theorem permuteApplication {p q r : Skeleton} (route : Route) (free : p.active = false)
    (eq : q.Evaluates q) (er : r.Evaluates r) :
    SameResults (.exchange route (.cut p (.lolliL q r))) (.cut (.exchange route p) (.lolliL q r)) := by
  have pair : (lolliL q r).Evaluates (lolliL q r) := .done (Bool.or_eq_false_iff.mpr (.intro eq.free er.free))
  intro z
  rw [evaluates_cut_iff (.done (show (exchange route p).active = false from free)) pair]
  exact Iff.rfl

private theorem exchangeCall {p q r : Skeleton} (route : Route) (free : p.active = false)
    (fq : Exists fun y => q.Evaluates y) (fr : Exists fun z => r.Evaluates z) :
    SameResults (.exchange route (.cut p (.lolliL q r))) (.cut (.exchange route p) (.lolliL q r)) := by
  let .intro y ey := fq
  let .intro z ez := fr
  have op : SweepPair lolliL := .mk (fun _ _ => rfl) (fun _ _ => rfl)
  have norm := (op.eval ey ez).sameResults
  have wrap : SweepWrapper (exchange route) := .mk (fun _ => rfl) (fun _ => rfl)
  intro out
  exact (wrap.congr (SameResults.cut (p := p) (p' := p) (fun _ => Iff.rfl) norm) out).trans
    ((permuteApplication route free (.done ey.free) (.done ez.free) out).trans
      (SameResults.cut (fun _ => Iff.rfl) norm out).symm)

private theorem runs {g a} {p : Tree .full h g a} (t : Candidates.CheckedTerminating p) :
    Exists fun z => p.shape.Evaluates z := by
  let .intro _ pair := p.evaluates_of_terminates t.1 t.2
  exact .intro _ pair.1

private theorem Closure.call {g d e a b c z} (f : Closure w I a b g z) (free : z.active = false)
    (arg : Tree .full h d a) (k : Tree .full h (b :: e) c)
    (am : (I a).predicate arg) (allow : w.allows arg) (continuation : Receives w I k) :
    Exists fun p : Tree .full h g (.lolli a b) =>
      p.shape = z /\ w.valid I (.cut p (.lolliL arg k)) := by
  have argumentRun := (I a).membersTerminate arg am
  induction f with
  | @lambda captures body good =>
    let result := Tree.cut arg body
    have step := continuation result (good.plug _ am allow)
    have legal := (Bool.and_eq_true_iff.mp step.accepted).2
    let perm := (Permutation.appendComm d captures).appendRight e
    refine .intro (.lolliR body) (.intro rfl ?_)
    apply (step.permute perm).reassociate (List.append_assoc captures d e)
    . exact Bool.and_eq_true_iff.mpr (.intro good.accepted
        (Bool.and_eq_true_iff.mpr (.intro argumentRun.1 legal)))
    . exact fun z => (FunctionInteraction.applicationResults body arg k good.accepted argumentRun.1 z).symm
  | perm r f ih =>
    let .intro p (.intro shape good) := ih free
    have ap := good.accepted
    let .intro _ checks := Bool.and_eq_true_iff.mp ap
    have tk := cutConsumerTerminates _ _ ((I _).membersTerminate _ good.member).2
    let .intro z run := (Tree.lolliL arg k).evaluates_of_terminates checks tk
    have op : SweepPair lolliL := .mk (fun _ _ => rfl) (fun _ _ => rfl)
    let .intro _ (.intro _ pair) := op.invert run.1
    refine .intro (.exchange r p) (.intro (congrArg (exchange r.route) shape) ?_)
    apply (good.permute (r.appendRight (d ++ e))).transfer ap
    simp only [Tree.shape, Permutation.route_right, shape]
    exact exchangeCall r.route free (runs argumentRun) (.intro _ pair.2.1)

/-- Substitute into any captures before application. The result can then
    feed a continuation with further cuts into the argument, the function's
    captures, or the continuation's own assumptions. -/
theorem openApplication {g d u e a b c} (body : Tree .full h (a :: g) b) (good : w.valid I body)
    (s : Substitutions h g u) (ok : Reducible I s) (allowed : w.schedule s)
    (arg : Tree .full h d a) (am : (I a).predicate arg) (allow : w.allows arg)
    (k : Tree .full h (b :: e) c) (continuation : Receives w I k) :
    w.valid I (.cut (s.apply (.lolliR body)) (.lolliL arg k)) := by
  let .intro z (.intro run closure) := reach body good s ok allowed
  let .intro p (.intro shape target) := closure.call run.free arg k am allow continuation
  apply target.transfer
  . exact Bool.and_eq_true_iff.mpr (.intro (s.accepts (ok.accepted s) _ good.accepted)
      (Bool.and_eq_true_iff.mp target.accepted).2)
  . refine SameResults.cut ?_ (fun _ => Iff.rfl)
    intro y
    rw [shape]
    exact (run.sameResults y).symm

private theorem Closure.member {g a b z} (f : Closure w I a b g z)
    (action : forall {k} (p : Tree .full h (a :: k) b), w.valid I p ->
      Candidates.FunctionBody (I a) (I b) p) :
    Exists fun p : Tree .full h g (.lolli a b) =>
      p.shape = z /\ (Candidates.implication (I a) (I b)).predicate p := by
  induction f with
  | lambda body v =>
    exact .intro (.lolliR body) (.intro rfl (Candidates.implicationIntro _ _ _ (action body v)))
  | perm r f ih =>
    let .intro p (.intro shape mem) := ih
    exact .intro (.exchange r p) (.intro (congrArg (exchange r.route) shape)
      (((Candidates.implication _ _).exchangeMember_iff r p).mpr mem))

private theorem Inputs.valid.abstractBy {g a b} {body : Tree .full h (a :: g) b} (good : w.valid I body)
    (arrow : I (.lolli a b) = Candidates.implication (I a) (I b))
    (action : forall {k} (p : Tree .full h (a :: k) b), w.valid I p ->
      Candidates.FunctionBody (I a) (I b) p) :
    w.valid I (.lolliR body) := by
  have instanceMem {u} (s : Substitutions h g u) (ok : Reducible I s) (allowed : w.schedule s) :
      (I (.lolli a b)).predicate (s.apply (.lolliR body)) := by
    let .intro z (.intro run closure) := reach body good s ok allowed
    let .intro p (.intro shape mem) := closure.member action
    rw [arrow]
    apply ((Candidates.implication (I a) (I b)).sameResultsMember_iff _ p
      (s.accepts (ok.accepted s) _ good.accepted)
      ((Candidates.implication _ _).membersTerminate _ mem).1 ?_).mpr mem
    rw [shape]
    exact run.sameResults
  cases w with
  | arbitrary => intro _ s ok; exact instanceMem s ok trivial
  | generators => intro _ s ok gs; exact instanceMem s ok gs

theorem Inputs.valid.abstract {g a b} {body : Tree .full h (a :: g) b} (good : w.valid I body)
    (arrow : I (.lolli a b) = Candidates.implication (I a) (I b))
    (all : forall {d} (arg : Tree .full h d a), (I a).predicate arg -> w.allows arg) :
    w.valid I (.lolliR body) := by
  apply good.abstractBy arrow
  intro k p v
  exact .intro v.accepted (fun arg am => (v.plug arg am (all arg am)).member)

/-- For a fact argument and a fact or unit result, the function must
    still act on *all* domain members. Single-cut closure supplies that
    action, including for non-generator proofs of the input fact. -/
theorem GeneratorValid.lolliRFact {g b} (f : Equational.Fact S N G)
    {body : Tree .full h (.fact f :: g) b} (good : GeneratorValid I body)
    (arrow : I (.lolli (.fact f) b) = Candidates.implication (I (.fact f)) (I b))
    (result : b = .fixed .one \/ Exists fun j => b = Formula.fact j) :
    GeneratorValid I (.lolliR body) := by
  have action {k} (p : Tree .full h (.fact f :: k) b) (v : Inputs.generators.valid I p) :
      Candidates.FunctionBody (I (.fact f)) (I b) p := by
    refine .intro v.accepted ?_
    intro d arg am
    have ha := (I _).membersTerminate arg am
    have hp := (I _).membersTerminate p v.member
    have call : Candidates.CheckedTerminating (.cut arg p) :=
      .intro (Bool.and_eq_true_iff.mpr (.intro ha.1 hp.1)) (FactTermination.cutTerminates f arg p ha hp)
    rcases result with eq | pair
    . subst b
      exact (UnitTermination.member_iff _ _).mpr call
    . let .intro j eq := pair
      subst b
      exact (FactTermination.member_iff j _ _).mpr call
  intro _ s ok gs
  exact Inputs.valid.abstractBy (w := .generators) (I := I) good arrow action s ok gs

theorem Valid.lolliR {g a b} {body : Tree .full h (a :: g) b} (good : Valid I body)
    (arrow : I (.lolli a b) = Candidates.implication (I a) (I b)) : Valid I (.lolliR body) := by
  intro _ s ok
  exact Inputs.valid.abstract (w := .arbitrary) (I := I) good arrow (fun _ _ => trivial) s ok

theorem GeneratorValid.lolliR {g a b} {body : Tree .full h (a :: g) b} (good : GeneratorValid I body)
    (arrow : I (.lolli a b) = Candidates.implication (I a) (I b))
    (linear : reusableFormula a = false) : GeneratorValid I (.lolliR body) := by
  intro _ s ok gen
  exact Inputs.valid.abstract (w := .generators) (I := I) good arrow
    (fun arg _ => AdmissibleInput.linear arg linear) s ok gen

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
