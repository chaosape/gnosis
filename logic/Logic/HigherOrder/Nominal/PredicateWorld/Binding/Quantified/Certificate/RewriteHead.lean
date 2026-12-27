import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactRewrite
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Instances

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Quantified (composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

structure InstanceResult {P G} (h : History S N P G) (fs : List (Equational.Fact S N G))
    (a b : Formula S N P G) (accepted : Bool) where
  evidence : InstanceTree h fs a b
  acceptance : accepted = true -> evidence.check = true

def InstanceTree.reverse {P G h fs a b}
    (e : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b) :
    InstanceResult h fs b a e.check := by
  cases e with
  | substitute body sigma tau labels equal =>
    exact .mk (.substitute body tau sigma labels (fun v => .symm (equal v))) (fun accepted => accepted)

def InstanceResult.reverse {P G h fs a b ok}
    (e : InstanceResult (S := S) (N := N) (P := P) (G := G) h fs a b ok) : InstanceResult h fs b a ok :=
  .mk e.evidence.reverse.evidence (fun accepted => e.evidence.reverse.acceptance (e.acceptance accepted))

/-- A directly substituted body is an existing instance certificate with
    identity predicate replacement. Captures have already been supplied. -/
def InstanceResult.direct {P G H} {h : History S N P G} {fs} (ok : Bool)
    (body : Formula S N P H) (sigma tau : Substitution S H G)
    (related : {s : Ty S.arity} -> (v : Var H s) -> FactTree h.terms fs (.equal (sigma v) (tau v)))
    (valid : ok = true -> forall {s} (v : Var H s), (related v).check = true) :
    InstanceResult h fs (body.substitute sigma) (body.substitute tau) ok := by
  have out : InstanceResult h fs ((body.substitute sigma).replace (Replacement.identity P G))
      ((body.substitute tau).replace (Replacement.identity P G)) ok :=
    .mk (.substitute body sigma tau _ related) (fun accepted => (allVars_iff _ _).mpr (valid accepted))
  simpa only [Formula.replaceIdentity] using out

def InstanceResult.termInstance {P G s} {h : History S N P G} {fs a b ok}
    (e : InstanceResult (.ordinary s h) (fs.map (Equational.Fact.substitute (weakeningSubstitution s))) a b ok)
    (t : Term S G s) : InstanceResult h fs (a.instantiateTerm t) (b.instantiateTerm t) ok := by
  have result := e.evidence.world (.assignTerm t (.identity h))
  rw [termAssignmentApply, termAssignmentApply] at result
  have law (f : Equational.Fact S N G) :
      (f.substitute (weakeningSubstitution s)).substitute (WorldMap.assignTerm t (.identity h)).terms = f := by
    rw [Equational.Fact.substituteComposition]
    exact f.substituteIdentity
  have context : (fs.map (Equational.Fact.substitute (weakeningSubstitution s))).map
      (Equational.Fact.substitute (WorldMap.assignTerm t (.identity h)).terms) = fs := by
    simp only [List.map_map, Function.comp_def, law, List.map_id']
  rw [context] at result
  exact .mk result.val (fun accepted => result.property (e.acceptance accepted))

def InstanceResult.predicateInstance {P G K} {h : History S N P G} {fs a b ok}
    (e : InstanceResult (.predicate K h) fs a b ok) (value : Formula S N P (K ++ G)) :
    InstanceResult h fs (a.instantiatePredicate value) (b.instantiatePredicate value) ok := by
  have result := e.evidence.world (.assignPredicate value (.identity h))
  rw [predicateAssignmentApply, predicateAssignmentApply] at result
  have context : fs.map (Equational.Fact.substitute (WorldMap.assignPredicate value (.identity h)).terms) = fs :=
    List.map_id'' (fun f => f.substituteIdentity) fs
  rw [context] at result
  exact .mk result.val (fun accepted => result.property (e.acceptance accepted))

/-- Lift finite equality evidence across one legal ordinary or fresh history
    extension. The newly bound term variable is related to itself. -/
def liftEquality {P G H s} {h : History S N P G} {k : History S N P (s :: G)} {fs}
    (m : WorldMap h k) (terms : @Eq (Substitution S G (s :: G)) m.terms (weakeningSubstitution s)) (ok : Bool)
    (sigma tau : Substitution S H G)
    (related : {t : Ty S.arity} -> (v : Var H t) -> FactTree h.terms fs (.equal (sigma v) (tau v)))
    (valid : ok = true -> forall {t} (v : Var H t), (related v).check = true)
    {t} (v : Var (s :: H) t) :
    {out : FactTree k.terms (fs.map (Equational.Fact.substitute (weakeningSubstitution s)))
      (.equal (liftSubstitution s sigma v) (liftSubstitution s tau v)) // ok = true -> out.check = true} := by
  cases v with
  | here => exact .mk (.convert _ _) (fun _ => (checkBetaEta_iff _ _).mpr (.refl _))
  | there v =>
    have out := (related v).world m
    rw [terms] at out
    simp only [Equational.Fact.substitute] at out
    rw [Logic.HigherOrder.Quantified.substituteByWeakening s (sigma v),
      Logic.HigherOrder.Quantified.substituteByWeakening s (tau v)] at out
    exact .mk out.val (fun accepted => out.property (valid accepted v))

/-- One exposed propositional layer. This is certificate data, not a new
    formula congruence rule. Binder and fixed leaves are left explicit. -/
inductive RewriteHead {P G} (h : History S N P G) (fs : List (Equational.Fact S N G)) (ok : Bool) :
    Formula S N P G -> Formula S N P G -> Type where
  | fact {a b} : FactRewrite h.terms fs a b ok -> RewriteHead h fs ok (.fact a) (.fact b)
  | same {a} : RewriteHead h fs ok a a
  | bang {a b} : InstanceResult h fs a b ok -> RewriteHead h fs ok (.bang a) (.bang b)
  | tensor {a b c d} : InstanceResult h fs a b ok -> InstanceResult h fs c d ok ->
      RewriteHead h fs ok (.tensor a c) (.tensor b d)
  | lolli {a b c d} : InstanceResult h fs a b ok -> InstanceResult h fs c d ok ->
      RewriteHead h fs ok (.lolli a c) (.lolli b d)
  | conj {a b c d} : InstanceResult h fs a b ok -> InstanceResult h fs c d ok ->
      RewriteHead h fs ok (.conj a c) (.conj b d)
  | plus {a b c d} : InstanceResult h fs a b ok -> InstanceResult h fs c d ok ->
      RewriteHead h fs ok (.plus a c) (.plus b d)
  | all {s a b} :
      InstanceResult (.ordinary s h) (fs.map (Equational.Fact.substitute (weakeningSubstitution s))) a b ok ->
      RewriteHead h fs ok (.all s a) (.all s b)
  | ex {s a b} :
      InstanceResult (.ordinary s h) (fs.map (Equational.Fact.substitute (weakeningSubstitution s))) a b ok ->
      RewriteHead h fs ok (.ex s a) (.ex s b)
  | exPred {K a b} : InstanceResult (.predicate K h) fs a b ok ->
      RewriteHead h fs ok (.exPred K a) (.exPred K b)
  | nabla {s a b} (allowed : List.Mem s N) :
      InstanceResult (.fresh s allowed h) (fs.map (Equational.Fact.substitute (weakeningSubstitution s))) a b ok ->
      RewriteHead h fs ok (.nabla s allowed a) (.nabla s allowed b)
  | allPred {K a b} : InstanceResult (.predicate K h) fs a b ok ->
      RewriteHead h fs ok (.allPred K a) (.allPred K b)
  | other {a b} : RewriteHead h fs ok a b

def substitutionHead {P G H} {h : History S N P G} {fs} (ok : Bool)
    (body : Formula S N P H) (sigma tau : Substitution S H G)
    (related : {s : Ty S.arity} -> (v : Var H s) -> FactTree h.terms fs (.equal (sigma v) (tau v)))
    (valid : ok = true -> forall {s} (v : Var H s), (related v).check = true) :
    RewriteHead h fs ok (body.substitute sigma) (body.substitute tau) := by
  match body with
  | .fixed (.equal t u) =>
    exact .fact (.equal (FactTree.termSubstitution ok sigma tau t related valid)
      (FactTree.termSubstitution ok sigma tau u related valid))
  | .fixed (.fresh _ _ n v) =>
    exact .fact (.fresh (FactTree.termSubstitution ok sigma tau n related valid)
      (FactTree.termSubstitution ok sigma tau v related valid))
  | .fixed .one | .fixed .top | .fixed .zero => exact .same
  | .bang a => exact .bang (InstanceResult.direct ok a sigma tau related valid)
  | .tensor a b => exact .tensor (InstanceResult.direct ok a sigma tau related valid) (InstanceResult.direct ok b sigma tau related valid)
  | .lolli a b => exact .lolli (InstanceResult.direct ok a sigma tau related valid) (InstanceResult.direct ok b sigma tau related valid)
  | .conj a b => exact .conj (InstanceResult.direct ok a sigma tau related valid) (InstanceResult.direct ok b sigma tau related valid)
  | .plus a b => exact .plus (InstanceResult.direct ok a sigma tau related valid) (InstanceResult.direct ok b sigma tau related valid)
  | .all s a =>
    let lifted := fun {t} (v : Var _ t) => liftEquality (.dropOrdinary h s) rfl ok sigma tau related valid v
    exact .all (InstanceResult.direct ok a (liftSubstitution s sigma) (liftSubstitution s tau)
      (fun v => (lifted v).val) (fun accepted {_} v => (lifted v).property accepted))
  | .ex s a =>
    let lifted := fun {t} (v : Var _ t) => liftEquality (.dropOrdinary h s) rfl ok sigma tau related valid v
    exact .ex (InstanceResult.direct ok a (liftSubstitution s sigma) (liftSubstitution s tau)
      (fun v => (lifted v).val) (fun accepted {_} v => (lifted v).property accepted))
  | .nabla s allowed a =>
    let lifted := fun {t} (v : Var _ t) => liftEquality (.dropFresh h s allowed) rfl ok sigma tau related valid v
    exact .nabla allowed (InstanceResult.direct ok a (liftSubstitution s sigma) (liftSubstitution s tau)
      (fun v => (lifted v).val) (fun accepted {_} v => (lifted v).property accepted))
  | .allPred _ a => exact .allPred (InstanceResult.direct ok a sigma tau related valid)
  | .exPred _ a => exact .exPred (InstanceResult.direct ok a sigma tau related valid)
  | _ => exact .other

/-- The formal arguments vary; every captured variable has the same image
    on both sides. The output stores a finite certificate at each position. -/
def appendEquality {G K} {hist : Scoped.History S N G} {fs} (ok : Bool)
    (left right : Substitution S K G)
    (related : {s : Ty S.arity} -> (v : Var K s) -> FactTree hist fs (.equal (left v) (right v)))
    (valid : ok = true -> forall {s} (v : Var K s), (related v).check = true)
    {s} (v : Var (K ++ G) s) :
    {out : FactTree hist fs (.equal (appendSubstitution left Term.var v) (appendSubstitution right Term.var v)) //
      ok = true -> out.check = true} := by
  match K with
  | [] => exact .mk (.convert _ _) (fun _ => (checkBetaEta_iff _ _).mpr (.refl _))
  | _ :: _ =>
    match v with
    | .here => exact .mk (related .here) (fun accepted => valid accepted .here)
    | .there v =>
      exact appendEquality ok (fun i => left (.there i)) (fun i => right (.there i))
        (fun i => related (.there i)) (fun accepted {_} i => valid accepted (.there i)) v
termination_by structural K

/-- Expose a connective even when it originates in an arbitrary captured
    predicate replacement. Equal argument terms are computed by congruence. -/
def InstanceTree.head {P G h fs a b} (e : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b) :
    RewriteHead h fs e.check a b := by
  cases e with
  | substitute body sigma tau labels equal =>
    let valid : allVars _ (fun v => (equal v).check) = true -> forall {s} (v : Var _ s), (equal v).check = true :=
      fun accepted => (allVars_iff _ _).mp accepted
    match body with
    | .fixed (.equal t u) =>
      exact .fact (.equal (FactTree.termSubstitution _ sigma tau t equal valid)
        (FactTree.termSubstitution _ sigma tau u equal valid))
    | .fixed (.fresh _ _ n v) =>
      exact .fact (.fresh (FactTree.termSubstitution _ sigma tau n equal valid)
        (FactTree.termSubstitution _ sigma tau v equal valid))
    | .fixed .one | .fixed .top | .fixed .zero => exact .same
    | .bang a => exact .bang (.mk (.substitute a sigma tau labels equal) (fun ok => ok))
    | .tensor a b =>
      exact .tensor (.mk (.substitute a sigma tau labels equal) (fun ok => ok))
        (.mk (.substitute b sigma tau labels equal) (fun ok => ok))
    | .lolli a b =>
      exact .lolli (.mk (.substitute a sigma tau labels equal) (fun ok => ok))
        (.mk (.substitute b sigma tau labels equal) (fun ok => ok))
    | .conj a b =>
      exact .conj (.mk (.substitute a sigma tau labels equal) (fun ok => ok))
        (.mk (.substitute b sigma tau labels equal) (fun ok => ok))
    | .plus a b =>
      exact .plus (.mk (.substitute a sigma tau labels equal) (fun ok => ok))
        (.mk (.substitute b sigma tau labels equal) (fun ok => ok))
    | .all s a =>
      let lifted := fun {t} (v : Var _ t) => liftEquality (.dropOrdinary h s) rfl _ sigma tau equal valid v
      exact .all (.mk (.substitute a (liftSubstitution s sigma) (liftSubstitution s tau)
        (labels.mapTerms (weakeningSubstitution s)) (fun v => (lifted v).val))
        (fun accepted => (allVars_iff _ _).mpr (fun v => (lifted v).property accepted)))
    | .ex s a =>
      let lifted := fun {t} (v : Var _ t) => liftEquality (.dropOrdinary h s) rfl _ sigma tau equal valid v
      exact .ex (.mk (.substitute a (liftSubstitution s sigma) (liftSubstitution s tau)
        (labels.mapTerms (weakeningSubstitution s)) (fun v => (lifted v).val))
        (fun accepted => (allVars_iff _ _).mpr (fun v => (lifted v).property accepted)))
    | .nabla s allowed a =>
      let lifted := fun {t} (v : Var _ t) => liftEquality (.dropFresh h s allowed) rfl _ sigma tau equal valid v
      exact .nabla allowed (.mk (.substitute a (liftSubstitution s sigma) (liftSubstitution s tau)
        (labels.mapTerms (weakeningSubstitution s)) (fun v => (lifted v).val))
        (fun accepted => (allVars_iff _ _).mpr (fun v => (lifted v).property accepted)))
    | .allPred K a =>
      exact .allPred (.mk (.substitute a sigma tau (labels.lift K) equal) (fun accepted => accepted))
    | .exPred K a =>
      exact .exPred (.mk (.substitute a sigma tau (labels.lift K) equal) (fun accepted => accepted))
    | .pred i args =>
      let terms := fun {s} (v : Var _ s) => FactTree.termSubstitution _ sigma tau (args v) equal valid
      let combined := fun {s} (v : Var _ s) => appendEquality _ (composeSubstitution args sigma)
        (composeSubstitution args tau) (fun v => (terms v).val) (fun accepted {_} v => (terms v).property accepted) v
      exact substitutionHead _ (labels i) (appendSubstitution (composeSubstitution args sigma) Term.var)
        (appendSubstitution (composeSubstitution args tau) Term.var) (fun v => (combined v).val)
        (fun accepted {_} v => (combined v).property accepted)
    | _ => exact .other

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
