import Lucifer.Nominal.Sets.FixedPoint

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M)

/-- A positive semantic operator language. A recursive occurrence can be
    in an implication's codomain, but not in its domain. Constants may be
    arbitrary supported assertions, including interpretations of formulas. -/
inductive Positive where
  | recur
  | constant (P : R.Assertion)
  | tensor (a b : Positive)
  | conj (a b : Positive)
  | plus (a b : Positive)
  | bang (a : Positive)
  | lolli (domain : R.Assertion) (codomain : Positive)

namespace Positive

def operator : R.Positive -> Map R.assertions R.assertions
  | .recur => Map.identity R.assertions
  | .constant P => Map.constant _ P
  | .tensor A B => R.tensor.compose ((A.operator).pair (B.operator))
  | .conj A B => R.conj.compose ((A.operator).pair (B.operator))
  | .plus A B => R.plus.compose ((A.operator).pair (B.operator))
  | .bang A => R.bang.compose A.operator
  | .lolli P A => R.lolli.compose ((Map.constant _ P).pair A.operator)

theorem monotone (A : R.Positive) : R.Monotone A.operator := by
  induction A with
  | recur => exact fun _ _ h => h
  | constant P => exact fun _ _ _ _ h => h
  | tensor A B ih jh =>
    intro P Q below r h
    exact M.pcm.starCases h (fun x y join hx hy =>
      M.pcm.starIntro join (ih P Q below x hx) (jh P Q below y hy))
  | conj A B ih jh => exact fun P Q below r h => .intro (ih P Q below r h.1) (jh P Q below r h.2)
  | plus A B ih jh =>
    exact fun P Q below r h => h.elim
      (fun h => .inl (ih P Q below r h)) (fun h => .inr (jh P Q below r h))
  | bang A ih =>
    intro P Q below r h
    let .intro T (.intro persistent (.intro sub hr)) := h
    exact .intro T (.intro persistent (.intro (fun x hx => ih P Q below x (sub x hx)) hr))
  | lolli P A ih =>
    intro X Y below r h x result join px
    exact ih X Y below result (h x result join px)

def least (A : R.Positive) : R.Assertion := R.leastPreFixed A.operator

theorem fold (A : R.Positive) : R.Below (A.operator.toFun A.least) A.least :=
  R.leastPreFixedFold A.operator A.monotone

theorem unfold (A : R.Positive) : R.Below A.least (A.operator.toFun A.least) :=
  R.leastPreFixedUnfold A.operator A.monotone

theorem induction (A : R.Positive) {I : R.Assertion} (step : R.Below (A.operator.toFun I) I) :
    R.Below A.least I := R.leastPreFixedLeast A.operator step

end Positive

/-- Finite sequences of a resource predicate. The unit is the empty sequence
    and tensor adds one resource-bearing element. -/
def iteration (P : R.Assertion) : R.Positive := .plus (.constant R.one) (.tensor (.constant P) .recur)

theorem iterationNil (P : R.Assertion) : R.Below R.one (R.iteration P).least :=
  fun r h => Positive.fold R (R.iteration P) r (.inl h)

theorem iterationCons (P : R.Assertion) :
    R.Below (R.tensor.toFun (P,(R.iteration P).least)) (R.iteration P).least :=
  fun r h => Positive.fold R (R.iteration P) r (.inr h)

theorem iterationInduction (P I : R.Assertion) (nil : R.Below R.one I)
    (cons : R.Below (R.tensor.toFun (P,I)) I) : R.Below (R.iteration P).least I :=
  Positive.induction R (R.iteration P) (fun r h => h.elim (nil r) (cons r))

end Lucifer.Nominal.Sets.ResourceAction
