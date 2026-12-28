import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Skeleton

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost

/-- A call observes only finitely many properties of its argument. No
    recursive equation between a type and its own function space is needed. -/
inductive Token where
  | tick : Nat -> Token
  | call : List Token -> Token -> Token
  | left : Token -> Token
  | right : Token -> Token
  | witness : List Token -> Token

structure Value where
  has : Token -> Prop
  base : has (.tick 0)

namespace Value

instance : LE Value := .mk (fun x y => forall t, x.has t -> y.has t)
theorem refl (x : Value) : x <= x := fun _ h => h
theorem trans {x y z : Value} (h : x <= y) (k : y <= z) : x <= z := fun t a => k t (h t a)
theorem ext {x y : Value} (h : x <= y) (k : y <= x) : x = y := by
  have e : x.has = y.has := funext fun t => propext (.intro (h t) (k t))
  cases x; cases y; cases e; rfl

def fits (s : List Token) (x : Value) := forall t, Membership.mem s t -> x.has t
def sample (s : List Token) : Value := .mk (fun t => t = .tick 0 \/ Membership.mem s t) (.inl rfl)
def empty := sample []
def unit : Value := .mk (fun t => t = .tick 0 \/ t = .tick 1) (.inl rfl)

theorem bottom (x : Value) : empty <= x := by
  rintro _ (rfl | h)
  . exact x.base
  . cases h

theorem sample_le {s x} (h : fits s x) : sample s <= x := by
  rintro t (rfl | a)
  . exact x.base
  . exact h t a

theorem fits_self (s) : fits s (sample s) := fun _ a => .inr a

def join (x y : Value) : Value :=
  .mk (fun t => x.has t \/ y.has t) (.inl x.base)

def pay (x y : Value) : Value where
  has
    | .tick n => Exists fun i => Exists fun j => x.has (.tick i) /\ y.has (.tick j) /\ n = i+j
    | t => y.has t
  base := .intro 0 (.intro 0 (.intro x.base (.intro y.base rfl)))

def pair (x y : Value) : Value where
  has
    | .left t => x.has t
    | .right t => y.has t
    | .tick n => (pay x y).has (.tick n)
    | _ => False
  base := (pay x y).base

def project (tag : Token -> Token) (x : Value) : Value :=
  .mk (fun t => t = .tick 0 \/ x.has (tag t)) (.inl rfl)

def lam (f : Value -> Value) : Value where
  has
    | .call s t => (f (sample s)).has t
    | .tick n => (pay unit (f empty)).has (.tick n)
    | _ => False
  base := (pay unit (f empty)).base

def app (v x : Value) : Value where
  has t := t = .tick 0 \/ Exists fun s => fits s x /\ v.has (.call s t)
  base := .inl rfl

def Mono (f : Value -> Value) := forall {x y : Value}, x <= y -> f x <= f y

/-- Finite observations are sufficient even when the body uses its input
    in both operator and operand position or underneath another binder. -/
structure Continuous (f : Value -> Value) : Prop where
  mono : Mono f
  finite : forall x t, (f x).has t -> Exists fun s => fits s x /\ (f (sample s)).has t

theorem beta {f} (hf : Continuous f) (x : Value) : app (lam f) x = f x := by
  apply ext
  . rintro t (rfl | h)
    . exact (f x).base
    . let .intro s (.intro hs a) := h
      exact hf.mono (sample_le hs) t a
  . intro t ht
    exact .inr (hf.finite x t ht)

theorem app_mono {f g x y : Value} (h : f <= g) (k : x <= y) : app f x <= app g y := by
  rintro t (rfl | h')
  . exact (app g y).base
  . let .intro s (.intro hs a) := h'
    exact .inr (.intro s (.intro (fun u hu => k _ (hs u hu)) (h _ a)))

namespace Continuous

theorem identity : Continuous (fun x => x) where
  mono h := h
  finite x t h := .intro [t] (.intro (by simpa [fits] using h) (.inr (by simp)))

theorem const (v) : Continuous (fun _ => v) where
  mono _ := refl _
  finite _ _ h := .intro [] (.intro (by simp [fits]) h)

theorem combine {x : Value} {s r} (hs : fits s x) (hr : fits r x) :
    fits (s ++ r) x /\ sample s <= sample (s ++ r) /\ sample r <= sample (s ++ r) := by
  refine .intro (fun t a => ?_) (.intro (sample_le ?_) (sample_le ?_))
  . exact (List.mem_append.mp a).elim (hs t) (hr t)
  . exact fun _ h => .inr (List.mem_append.mpr (.inl h))
  . exact fun _ h => .inr (List.mem_append.mpr (.inr h))

variable {f g : Value -> Value}

theorem list (hf : Continuous f) {x s} (hs : fits s (f x)) :
    Exists fun r => fits r x /\ fits s (f (sample r)) := by
  induction s with
  | nil => exact .intro [] (by simp [fits])
  | cons t s ih =>
    let .intro u (.intro hu a) := hf.finite _ _ (hs t (.head _))
    let .intro v (.intro hv b) := ih (fun _ m => hs _ (.tail _ m))
    let .intro w (.intro l r) := combine hu hv
    refine .intro _ (.intro w ?_)
    intro z hz
    cases hz with
    | head => exact hf.mono l _ a
    | tail _ m => exact hf.mono r _ (b _ m)

theorem apply (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => app (f x) (g x)) where
  mono h := app_mono (hf.mono h) (hg.mono h)
  finite := by
    rintro x t (rfl | ht)
    . exact .intro [] (.intro (by simp [fits]) (Value.base _))
    let .intro s (.intro hs h) := ht
    let .intro u (.intro hu a) := hf.finite x _ h
    let .intro v (.intro hv b) := hg.list hs
    let .intro w (.intro l r) := combine hu hv
    exact .intro _ (.intro w (.inr (.intro s (.intro (fun _ m => hg.mono r _ (b _ m))
      (hf.mono l _ a)))))

theorem charge (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pay (f x) (g x)) where
  mono := by
    intro x y h t ht
    cases t with
    | tick n =>
      let .intro i (.intro j (.intro a (.intro b e))) := ht
      exact .intro i (.intro j (.intro (hf.mono h _ a) (.intro (hg.mono h _ b) e)))
    | _ => exact hg.mono h _ ht
  finite := by
    intro x t ht
    cases t with
    | tick n =>
      let .intro i (.intro j (.intro a (.intro b e))) := ht
      let .intro u (.intro hu ha) := hf.finite x _ a
      let .intro v (.intro hv hb) := hg.finite x _ b
      let .intro w (.intro l r) := combine hu hv
      exact .intro _ (.intro w (.intro i (.intro j
        (.intro (hf.mono l _ ha) (.intro (hg.mono r _ hb) e)))))
    | _ => exact hg.finite x _ ht

theorem both (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pair (f x) (g x)) where
  mono := by
    intro x y h t
    cases t with
    | tick n => exact (hf.charge hg).mono h (.tick n)
    | left t => exact hf.mono h t
    | right t => exact hg.mono h t
    | call _ _ | witness _ => exact id
  finite := by
    intro x t
    cases t with
    | tick n => exact (hf.charge hg).finite x (.tick n)
    | left t => exact hf.finite x t
    | right t => exact hg.finite x t
    | call _ _ | witness _ => exact False.elim

theorem proj (hf : Continuous f) (tag) :
    Continuous (fun x => project tag (f x)) where
  mono h _ a := a.imp_right (hf.mono h _)
  finite := by
    rintro x t (rfl | a)
    . exact .intro [] (.intro (by simp [fits]) (Value.base _))
    let .intro s (.intro hs b) := hf.finite x _ a
    exact .intro s (.intro hs (.inr b))

theorem either (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => join (f x) (g x)) where
  mono h _ a := a.imp (hf.mono h _) (hg.mono h _)
  finite := by
    rintro x t (a | a)
    . let .intro s (.intro hs b) := hf.finite x t a
      exact .intro s (.intro hs (.inl b))
    . let .intro s (.intro hs b) := hg.finite x t a
      exact .intro s (.intro hs (.inr b))

theorem abstractBody {F : Value -> Value -> Value} (h : forall y, Continuous (fun x => F x y)) :
    Continuous (fun x => lam (F x)) where
  mono := by
    intro x y l t
    cases t with
    | tick n => exact ((const unit).charge (h empty)).mono l (.tick n)
    | call s t => exact (h (sample s)).mono l t
    | _ => exact id
  finite := by
    intro x t
    cases t with
    | tick n => exact ((const unit).charge (h empty)).finite x (.tick n)
    | call s t => exact (h (sample s)).finite x t
    | _ => exact False.elim

end Continuous
end Value
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
