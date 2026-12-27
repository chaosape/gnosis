import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Structural
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.InstanceEquality

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Freshness evidence records the generating declaration and every legal
    history map. It carries no proof of Apart. -/
inductive ApartTree : {G : List (Ty S.arity)} -> Scoped.History S N G ->
    {s : Ty S.arity} -> (allowed : List.Mem s N) -> Term S G s ->
    {t : Ty S.arity} -> Term S G t -> Type where
  | newest {G s t} (allowed : List.Mem s N) (g : Scoped.History S N G) (value : Term S G t) :
      ApartTree (.fresh s allowed g) allowed (.var .here) (weaken s value)
  | transport {G H s t} {g : Scoped.History S N G} {h : Scoped.History S N H}
      {allowed : List.Mem s N} {name : Term S G s} {value : Term S G t}
      (m : Scoped.History.Map g h) : ApartTree g allowed name value ->
      ApartTree h allowed (subst m.terms name) (subst m.terms value)

theorem ApartTree.sound {G s t} {g : Scoped.History S N G} {allowed : List.Mem s N}
    {n : Term S G s} {v : Term S G t} (p : ApartTree g allowed n v) : Scoped.Apart g allowed n v := by
  induction p with
  | newest allowed g value => exact .newest allowed g value
  | transport m _ ih => exact .transport m ih

theorem ApartTree.complete {G s t} {g : Scoped.History S N G} {allowed : List.Mem s N}
    {n : Term S G s} {v : Term S G t} (p : Scoped.Apart g allowed n v) :
    Nonempty (ApartTree g allowed n v) := by
  induction p with
  | newest allowed g value => exact .intro (.newest allowed g value)
  | transport m _ ih => exact ih.elim (fun q => .intro (.transport m q))

/-- Typed evidence for the complete finite equational theory. An unchecked
    conversion claim is data: only its beta/eta test can authorize acceptance. -/
inductive FactTree {G} (hist : Scoped.History S N G) (fs : List (Equational.Fact S N G)) :
    Equational.Fact S N G -> Type where
  | hyp {f} (position : Member f fs) : FactTree hist fs f
  | convert {s} (t u : Term S G s) : FactTree hist fs (.equal t u)
  | symm {s} {t u : Term S G s} : FactTree hist fs (.equal t u) -> FactTree hist fs (.equal u t)
  | trans {s} {t u v : Term S G s} : FactTree hist fs (.equal t u) ->
      FactTree hist fs (.equal u v) -> FactTree hist fs (.equal t v)
  | congr {s t} (body : Term S (s :: G) t) {x y : Term S G s} :
      FactTree hist fs (.equal x y) -> FactTree hist fs (.equal (instantiate body x) (instantiate body y))
  | history {s t} {allowed : List.Mem s N} {n : Term S G s} {v : Term S G t} :
      ApartTree hist allowed n v -> FactTree hist fs (.fresh allowed n v)
  | freshCongr {s t} {allowed : List.Mem s N} {n n' : Term S G s} {v v' : Term S G t} :
      FactTree hist fs (.equal n n') -> FactTree hist fs (.equal v v') ->
      FactTree hist fs (.fresh allowed n v) -> FactTree hist fs (.fresh allowed n' v')

def FactTree.check {G hist fs f} : FactTree (S := S) (N := N) (G := G) hist fs f -> Bool
  | .hyp _ => true
  | .convert t u => checkBetaEta t u
  | .symm p => p.check
  | .trans p q => p.check && q.check
  | .congr _ p => p.check
  | .history _ => true
  | .freshCongr p q r => p.check && q.check && r.check

theorem FactTree.sound {G hist fs f} (p : FactTree (S := S) (N := N) (G := G) hist fs f)
    (h : p.check = true) : Equational.Entails hist fs f := by
  induction p with
  | hyp pos => exact .hyp pos.sound
  | convert t u => exact .convert (checkBetaEtaSound h)
  | symm p ih => exact .symm (ih h)
  | trans p q ih jh =>
    simp only [check, Bool.and_eq_true] at h
    exact .trans (ih h.1) (jh h.2)
  | congr body p ih => exact .congr body (ih h)
  | history p => exact .history p.sound
  | freshCongr p q r ih jh kh =>
    simp only [check, Bool.and_eq_true] at h
    exact .freshCongr (ih h.1.1) (jh h.1.2) (kh h.2)

theorem FactTree.complete {G hist fs f} (p : Equational.Entails (S := S) (N := N) (G := G) hist fs f) :
    Exists fun q : FactTree hist fs f => q.check = true := by
  induction p with
  | hyp mem =>
    let .intro pos := Member.complete mem
    exact .intro (.hyp pos) rfl
  | convert eq => exact .intro (.convert _ _) ((checkBetaEta_iff _ _).mpr eq)
  | symm p ih =>
    let .intro q hq := ih
    exact .intro (.symm q) hq
  | trans p q ih jh =>
    let .intro a ha := ih
    let .intro b hb := jh
    exact .intro (.trans a b) (by simp only [check, ha, hb, Bool.and_self])
  | congr body p ih =>
    let .intro q hq := ih
    exact .intro (.congr body q) hq
  | history p =>
    let .intro q := ApartTree.complete p
    exact .intro (.history q) rfl
  | freshCongr p q r ih jh kh =>
    let .intro a ha := ih
    let .intro b hb := jh
    let .intro c hc := kh
    exact .intro (.freshCongr a b c) (by simp only [check, ha, hb, hc, Bool.and_self])

structure ConflictTree {G} (hist : Scoped.History S N G) (fs : List (Equational.Fact S N G)) where
  sort : Ty S.arity
  allowed : List.Mem sort N
  term : Term S G sort
  evidence : FactTree hist fs (.fresh allowed term term)

def ConflictTree.check {G hist fs} (p : ConflictTree (S := S) (N := N) (G := G) hist fs) : Bool :=
  p.evidence.check

theorem ConflictTree.sound {G hist fs} (p : ConflictTree (S := S) (N := N) (G := G) hist fs)
    (h : p.check = true) : Equational.Inconsistent hist fs :=
  .intro p.sort (.intro p.allowed (.intro p.term (p.evidence.sound h)))

theorem ConflictTree.complete {G hist fs} (p : Equational.Inconsistent (S := S) (N := N) (G := G) hist fs) :
    Exists fun q : ConflictTree hist fs => q.check = true := by
  let .intro s (.intro allowed (.intro t h)) := p
  let .intro q hq := FactTree.complete h
  exact .intro (ConflictTree.mk s allowed t q) hq

/-- The source body and both substitutions are explicit; equal arguments
    have one finite certificate per source variable. Predicate captures are
    shared literally, as required by InstanceEquality. -/
inductive InstanceTree {P G} (h : History S N P G) (fs : List (Equational.Fact S N G)) :
    Formula S N P G -> Formula S N P G -> Type where
  | substitute {Q H} (body : Formula S N Q H) (sigma tau : Substitution S H G)
      (labels : Replacement S N Q P G)
      (equal : {s : Ty S.arity} -> (v : Var H s) -> FactTree h.terms fs (.equal (sigma v) (tau v))) :
      InstanceTree h fs ((body.substitute sigma).replace labels) ((body.substitute tau).replace labels)

def InstanceTree.check {P G h fs a b} : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b -> Bool
  | .substitute (H := H) _ _ _ _ equal => allVars H (fun v => (equal v).check)

theorem InstanceTree.sound {P G h fs a b} (p : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b)
    (ok : p.check = true) : InstanceEquality h fs a b := by
  cases p with
  | substitute body sigma tau labels equal =>
    exact .substitute body sigma tau labels (fun v => (equal v).sound ((allVars_iff _ _).mp ok v))

theorem InstanceTree.complete {P G h fs a b}
    (p : InstanceEquality (S := S) (N := N) (P := P) (G := G) h fs a b) :
    Exists fun q : InstanceTree h fs a b => q.check = true := by
  cases p with
  | substitute body sigma tau labels equal =>
    let .intro values hv := chooseVars _ (fun v => FactTree h.terms fs (.equal (sigma v) (tau v)))
      (fun _ p => p.check = true) (fun v => FactTree.complete (equal v))
    exact .intro (.substitute body sigma tau labels values) ((allVars_iff _ _).mpr hv)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
