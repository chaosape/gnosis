import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostGraph

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value

abbrev Env := Nat -> Value

def push (v : Value) (e : Env) : Env
  | 0 => v
  | i+1 => e i

def skip (n : Nat) (e : Env) : Env := fun i => e (i+n)
def route (r : Route) (e : Env) : Env := fun i => e (r.reverse.pull i).1

def total : Nat -> Env -> Value
  | 0, _ => empty
  | n+1, e => pay (e 0) (total n (skip 1 e))

/-- Each available finite witness sample supplies one test to the
    continuation. The empty test remains available for a neutral package. -/
def pack (x : Value) : Value where
  has
    | .tick n => x.has (.tick n)
    | .witness s => fits s x
    | _ => False
  base := x.base

def observe (v : Value) (F : Value -> Value) : Value where
  has t := (F empty).has t \/ Exists fun s => v.has (.witness s) /\ (F (sample s)).has t
  base := .inl (F empty).base

def unpack (v : Value) (F : Value -> Value) := pay v (observe v F)

theorem observe_pack {F} (h : Continuous F) (x) : observe (pack x) F = F x := by
  apply Value.ext
  . rintro t (a | b)
    . exact h.mono (bottom _) _ a
    let .intro s (.intro hs y) := b
    exact h.mono (sample_le hs) _ y
  . exact fun t a => .inr (h.finite x t a)

theorem pack_mono {x y : Value} (h : x <= y) : pack x <= pack y := by
  intro t a
  cases t with
  | tick _ => exact h _ a
  | witness _ => exact fun _ b => h _ (a _ b)
  | _ => contradiction

theorem observe_mono {x y : Value} {F G : Value -> Value} (h : x <= y)
    (k : forall z, F z <= G z) : observe x F <= observe y G := by
  rintro t (a | b)
  . exact .inl (k _ _ a)
  let .intro s (.intro hs z) := b
  exact .inr (.intro s (.intro (h _ hs) (k _ _ z)))

/-- This is a mathematical interpretation of the operational projection.
    Costs include the work under binders at a neutral input. A function
    additionally records its behavior at every finite sample. A cut is
    substitution, including when its consumer is itself a cut. -/
def eval : Skeleton -> Env -> Value
  | .id, e => e 0
  | .exchange r p, e => eval p (route r e)
  | .oneR, _ => empty
  | .oneL p, e | .weaken p, e | .factL p, e => pay (e 0) (eval p (skip 1 e))
  | .tensorR p q, e => pair (eval p e) (eval q (skip p.width e))
  | .tensorL p, e => pay (e 0) (eval p (push (project .left (e 0))
      (push (project .right (e 0)) (skip 1 e))))
  | .lolliR p, e => lam (fun x => eval p (push x e))
  | .lolliL p q, e =>
    let v := eval p (skip 1 e)
    pay (e 0) (pay v (eval q (push (app (e 0) v) (skip (p.width+1) e))))
  | .withR p q, e => pair (eval p e) (eval q e)
  | .withL1 p, e => pay (e 0) (eval p (push (project .left (e 0)) (skip 1 e)))
  | .withL2 p, e => pay (e 0) (eval p (push (project .right (e 0)) (skip 1 e)))
  | .plusR1 p, e => pair (eval p e) empty
  | .plusR2 p, e => pair empty (eval p e)
  | .plusL p q, e => pay (e 0) (join
      (eval p (push (project .left (e 0)) (skip 1 e)))
      (eval q (push (project .right (e 0)) (skip 1 e))))
  | .topR n, e | .facts n, e => total n e
  | .zeroL n, e => total (n+1) e
  | .absurdFacts n m, e => total (n+m) e
  | .promote _ p, e => pay unit (eval p e)
  | .derelict p, e | .allR p, e | .allL p, e | .exR p, e | .exL p, e
  | .allPredR p, e | .allPredL p, e | .blockR _ p, e | .blockL _ p, e
  | .factR p, e => eval p e
  | .contract p, e | .contractFact p, e => pay (e 0) (eval p (push (e 0) e))
  | .exPredR p, e => pack (eval p e)
  | .exPredL p, e => unpack (e 0) (fun x => eval p (push x (skip 1 e)))
  | .cut p q, e => eval q (push (eval p e) (skip p.width e))
  | .rewrite n p, e => pay (total n e) (eval p (skip n e))

def Varies (E : Value -> Env) := forall i, Continuous (fun x => E x i)

theorem Varies.pushHead {v E} (h : Continuous v) (e : Varies E) :
    Varies (fun x => push (v x) (E x)) := by
  intro i
  cases i with
  | zero => exact h
  | succ i => exact e i

theorem Varies.offset {E} (e : Varies E) (n) : Varies (fun x => skip n (E x)) :=
  fun i => e (i+n)

theorem Varies.sum {E} (e : Varies E) (n) : Continuous (fun x => total n (E x)) := by
  induction n generalizing E with
  | zero => exact .const _
  | succ n ih => exact (e 0).charge (ih (e.offset 1))

theorem pack_continuous {v} (h : Continuous v) : Continuous (fun x => pack (v x)) where
  mono k := pack_mono (h.mono k)
  finite := by
    intro x t a
    cases t with
    | tick n => exact h.finite x (.tick n) a
    | witness s => exact h.list a
    | _ => contradiction

theorem unpack_continuous {v} {F : Value -> Value -> Value} (h : Continuous v)
    (k : forall y, Continuous (fun x => F x y)) :
    Continuous (fun x => unpack (v x) (F x)) := by
  apply h.charge
  constructor
  . intro x y a
    exact observe_mono (h.mono a) (fun z => (k z).mono a)
  . rintro x t (a | b)
    . let .intro s (.intro hs z) := (k empty).finite x t a
      exact .intro s (.intro hs (.inl z))
    let .intro s (.intro hs z) := b
    let .intro u (.intro hu l) := h.finite x _ hs
    let .intro w (.intro hw r) := (k (sample s)).finite x _ z
    let .intro i (.intro j m) := Continuous.combine hu hw
    exact .intro _ (.intro i (.inr (.intro s (.intro (h.mono j _ l)
      ((k _).mono m _ r)))))

theorem continuous (p : Skeleton) {E : Value -> Env} (h : Varies E) :
    Continuous (fun x => eval p (E x)) := by
  induction p generalizing E with
  | id => exact h 0
  | exchange r _ ih => exact ih (fun i => h (r.reverse.pull i).1)
  | oneR => exact .const _
  | oneL _ ih | weaken _ ih | factL _ ih => exact (h 0).charge (ih (h.offset 1))
  | tensorR p _ ih jh => exact (ih h).both (jh (h.offset p.width))
  | tensorL _ ih => exact (h 0).charge (ih (.pushHead ((h 0).proj .left)
      (.pushHead ((h 0).proj .right) (h.offset 1))))
  | lolliR _ ih => exact .abstractBody (fun y => ih (.pushHead (.const y) h))
  | lolliL p _ ih jh =>
    have a := ih (h.offset 1)
    exact (h 0).charge (a.charge (jh (.pushHead ((h 0).apply a) (h.offset (p.width+1)))))
  | withR _ _ ih jh => exact (ih h).both (jh h)
  | withL1 _ ih => exact (h 0).charge (ih (.pushHead ((h 0).proj .left) (h.offset 1)))
  | withL2 _ ih => exact (h 0).charge (ih (.pushHead ((h 0).proj .right) (h.offset 1)))
  | plusR1 _ ih => exact (ih h).both (.const _)
  | plusR2 _ ih => exact (Continuous.const empty).both (ih h)
  | plusL _ _ ih jh =>
    exact (h 0).charge
      ((ih (.pushHead ((h 0).proj .left) (h.offset 1))).either
       (jh (.pushHead ((h 0).proj .right) (h.offset 1))))
  | topR n | facts n => exact h.sum n
  | zeroL n => exact h.sum (n+1)
  | absurdFacts n m => exact h.sum (n+m)
  | promote _ _ ih => exact (Continuous.const unit).charge (ih h)
  | derelict _ ih | allR _ ih | allL _ ih | exR _ ih | exL _ ih
  | allPredR _ ih | allPredL _ ih | blockR _ _ ih | blockL _ _ ih
  | factR _ ih => exact ih h
  | contract _ ih | contractFact _ ih => exact (h 0).charge (ih (.pushHead (h 0) h))
  | exPredR _ ih => exact pack_continuous (ih h)
  | exPredL _ ih =>
    exact unpack_continuous (h 0) (fun y => ih (.pushHead (.const y) (h.offset 1)))
  | cut p _ ih jh => exact jh (.pushHead (ih h) (h.offset p.width))
  | rewrite n _ ih => exact (h.sum n).charge (ih (h.offset n))

theorem continuous_body (p : Skeleton) (e : Env) : Continuous (fun x => eval p (push x e)) :=
  continuous p (.pushHead .identity (fun _ => .const _))

theorem apply_body (p : Skeleton) (e : Env) (x : Value) :
    app (eval (.lolliR p) e) x = eval p (push x e) :=
  beta (continuous_body p e) x

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
