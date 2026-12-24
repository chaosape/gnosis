import Lucifer.Nominal.Sets.Resource

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M)

private def unary (op : M.pcm.Pred -> M.pcm.Pred)
    (natural : forall p P, op (R.rename p P) = R.rename p (op P))
    (stable : forall P, M.Stable P -> M.Stable (op P)) : Map R.assertions R.assertions where
  toFun := fun P => {
    predicate := {
      toFun := op P.predicate.toFun
      finite := by
        let .intro S hs := P.predicate.finite
        refine .intro S (fun p hp => ?_)
        change R.rename p (op P.predicate.toFun) = op P.predicate.toFun
        rw [<- natural]
        exact congrArg op (hs p hp) }
    stable := stable P.predicate.toFun P.stable }
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ P
    exact Assertion.ext R (natural p P.predicate.toFun)

private def binary (op : M.pcm.Pred -> M.pcm.Pred -> M.pcm.Pred)
    (natural : forall p P Q, op (R.rename p P) (R.rename p Q) = R.rename p (op P Q))
    (stable : forall P Q, M.Stable P -> M.Stable Q -> M.Stable (op P Q)) :
    Map (R.assertions.product R.assertions) R.assertions where
  toFun := fun PQ => {
    predicate := {
      toFun := op PQ.1.predicate.toFun PQ.2.predicate.toFun
      finite := by
        let .intro S hs := PQ.1.predicate.finite
        let .intro T ht := PQ.2.predicate.finite
        refine .intro (S ++ T) (fun p hp => ?_)
        have both := Permutation.fixesAppend.mp hp
        change R.rename p (op PQ.1.predicate.toFun PQ.2.predicate.toFun) = _
        rw [<- natural]
        rw [show R.rename p PQ.1.predicate.toFun = PQ.1.predicate.toFun from hs p both.1,
          show R.rename p PQ.2.predicate.toFun = PQ.2.predicate.toFun from ht p both.2] }
    stable := stable _ _ PQ.1.stable PQ.2.stable }
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ PQ
    exact Assertion.ext R (natural p PQ.1.predicate.toFun PQ.2.predicate.toFun)

def tensor : Map (R.assertions.product R.assertions) R.assertions :=
  R.binary M.pcm.star R.starRename (fun _ _ stable _ => M.stableStar stable)

def lolli : Map (R.assertions.product R.assertions) R.assertions :=
  R.binary M.pcm.wand R.wandRename (fun _ _ _ stable => M.stableWand stable)

def conj : Map (R.assertions.product R.assertions) R.assertions :=
  R.binary (fun P Q r => P r /\ Q r) (fun _ _ _ => rfl)
    (fun _ _ hp hq {_ _ _} j d h => .intro (hp j d h.1) (hq j d h.2))

def plus : Map (R.assertions.product R.assertions) R.assertions :=
  R.binary (fun P Q r => P r \/ Q r) (fun _ _ _ => rfl)
    (fun _ _ hp hq {_ _ _} j d h => h.elim (fun h => .inl (hp j d h)) (fun h => .inr (hq j d h)))

def bang : Map R.assertions R.assertions :=
  R.unary M.bang R.bangRename (fun _ _ => (M.bangPersistent _).stable)

def one : R.Assertion where
  predicate := {
    toFun := M.discard
    finite := .intro [] (functionSupport.mpr (fun p _ r => propext (R.discard p r))) }
  stable := M.discardPersistent.stable

def top : R.Assertion where
  predicate := Map.constant R.space True
  stable := fun _ _ _ => True.intro

def zero : R.Assertion where
  predicate := Map.constant R.space False
  stable := fun _ _ h => h.elim

/-- Evaluation of an assertion is equivariant jointly in the assertion and
    its resource. -/
def observe : Map (R.assertions.product R.space) Truth where
  toFun := fun Pr => Pr.1.predicate.toFun Pr.2
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ Pr
    change Pr.1.predicate.toFun (R.action.act p.inverse (R.action.act p Pr.2)) = _
    rw [R.action.cancelLeft]

/-- Turn a family of assertions into a family of truth-valued predicates
    indexed by the resource at which it is tested. -/
def familyTruth {X : Space} (F : Map X R.assertions) : Map R.space (X.arrow Truth) :=
  Map.curry (R.observe.compose
    ((F.compose (Map.second _ _)).pair (Map.first _ _)))

def all {X : Space} (F : Map X R.assertions) : R.Assertion where
  predicate := (universal X).compose (R.familyTruth F)
  stable := fun j d h x => (F.toFun x).stable j d (h x)

def ex {X : Space} (F : Map X R.assertions) : R.Assertion where
  predicate := (existential X).compose (R.familyTruth F)
  stable := by
    intro x y r j d h
    let .intro v hv := h
    exact .intro v ((F.toFun v).stable j d hv)

def nabla (F : Map Space.names R.assertions) : R.Assertion where
  predicate := generic.compose (R.familyTruth F)
  stable := by
    intro x y r j d h
    let .intro E he := h
    exact .intro E (fun a ha => (F.toFun a).stable j d (he a ha))

theorem allRename {X : Space} (p : Permutation) (F : Map X R.assertions) :
    R.all (Map.rename p F) = Assertion.rename R p (R.all F) := by
  apply Assertion.ext R
  funext r
  apply propext
  constructor
  . intro h x
    have hx := h (X.action.act p x)
    change (F.toFun (X.action.act p.inverse (X.action.act p x))).predicate.toFun
      (R.action.act p.inverse r) at hx
    rw [X.action.cancelLeft] at hx
    exact hx
  . intro h x
    exact h (X.action.act p.inverse x)

theorem exRename {X : Space} (p : Permutation) (F : Map X R.assertions) :
    R.ex (Map.rename p F) = Assertion.rename R p (R.ex F) := by
  apply Assertion.ext R
  funext r
  apply propext
  constructor
  . intro h
    let .intro x hx := h
    exact .intro (X.action.act p.inverse x) hx
  . intro h
    let .intro x hx := h
    refine .intro (X.action.act p x) ?_
    change (F.toFun (X.action.act p.inverse (X.action.act p x))).predicate.toFun
      (R.action.act p.inverse r)
    rw [X.action.cancelLeft]
    exact hx

theorem nablaRename (p : Permutation) (F : Map Space.names R.assertions) :
    R.nabla (Map.rename p F) = Assertion.rename R p (R.nabla F) := by
  apply Assertion.ext R
  funext r
  exact propext (cofinitePermutation p (fun a => (F.toFun a).predicate.toFun (R.action.act p.inverse r)))

def universal (X : Space) : Map (X.arrow R.assertions) R.assertions where
  toFun := R.all
  finite := .intro [] (functionSupport.mpr (fun p _ F => R.allRename p F))

def existential (X : Space) : Map (X.arrow R.assertions) R.assertions where
  toFun := R.ex
  finite := .intro [] (functionSupport.mpr (fun p _ F => R.exRename p F))

def generic : Map (Space.names.arrow R.assertions) R.assertions where
  toFun := R.nabla
  finite := .intro [] (functionSupport.mpr (fun p _ F => R.nablaRename p F))

/-- A cofinite assertion can be checked at a name fresh for the supported
    predicate obtained after fixing the resource. -/
theorem nablaAtFresh (F : Map Space.names R.assertions) (r : M.pcm.Resource)
    {E : List Name} (supported : (functionAction Space.names Truth).Supports E
      ((R.familyTruth F).toFun r).toFun) {a : Name} (fresh : Outside a E) :
    (R.nabla F).predicate.toFun r <-> (F.toFun a).predicate.toFun r :=
  genericAtFresh ((R.familyTruth F).toFun r) supported fresh

end Lucifer.Nominal.Sets.ResourceAction
