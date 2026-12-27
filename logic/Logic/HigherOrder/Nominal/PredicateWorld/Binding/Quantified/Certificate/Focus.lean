import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Exchange

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate

/-- One marked occurrence, with the remaining context in its original order.
    Equal formulas at different positions remain different selections. -/
inductive Focus {X : Type} (a : X) : List X -> List X -> Type where
  | head {xs} : Focus a (a :: xs) xs
  | tail {b xs rest} : Focus a xs rest -> Focus a (b :: xs) (b :: rest)

def Focus.front {X : Type} {a : X} {xs rest} (f : Focus a xs rest) :
    Permutation xs (a :: rest) :=
  match f with
  | .head => .reflexive _
  | .tail (b := b) f => .trans (.cons b f.front) (.swap a b _)

def Focus.map {X Y : Type} {a : X} {xs rest} (f : Focus a xs rest) (fn : X -> Y) :
    Focus (fn a) (xs.map fn) (rest.map fn) :=
  match f with
  | .head => .head
  | .tail f => .tail (f.map fn)

def Focus.appendLeft {X : Type} {a : X} (xs : List X) {ys rest} (f : Focus a ys rest) :
    Focus a (xs ++ ys) (xs ++ rest) :=
  match xs with
  | [] => f
  | _ :: xs => .tail (f.appendLeft xs)

def Focus.appendRight {X : Type} {a : X} {xs rest} (f : Focus a xs rest) (ys : List X) :
    Focus a (xs ++ ys) (rest ++ ys) :=
  match f with
  | .head => .head
  | .tail f => .tail (f.appendRight ys)

/-- Recover the original selected entry from a mapped list. The equality
    records its image without assuming injectivity or comparing elements. -/
inductive Focus.Mapped {X Y : Type} (fn : X -> Y) (a : Y) (xs : List X) : List Y -> Type where
  | found {b rest} : Focus b xs rest -> fn b = a -> Mapped fn a xs (rest.map fn)

def Focus.unmap {X Y : Type} {a : Y} (fn : X -> Y) (xs : List X) {rest}
    (f : Focus a (xs.map fn) rest) : Mapped fn a xs rest :=
  match xs, f with
  | _ :: _, .head => .found .head rfl
  | _ :: xs, .tail f =>
    match f.unmap fn xs with
    | .found p eq => .found (.tail p) eq

theorem Focus.length {X : Type} {a : X} {xs rest} (f : Focus a xs rest) :
    xs.length = rest.length + 1 := by
  induction f with
  | head => rfl
  | tail f ih => simpa only [List.length_cons, Nat.add_right_cancel_iff] using ih

theorem Focus.allRest {X : Type} {a : X} {xs rest} (f : Focus a xs rest)
    (test : X -> Bool) (ok : xs.all test = true) : rest.all test = true := by
  induction f with
  | head => exact (Bool.and_eq_true_iff.mp ok).2
  | tail f ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok |-
    exact .intro ok.1 (ih ok.2)

inductive Focus.Split {X : Type} (a : X) (xs ys : List X) : List X -> Type where
  | left {rest} : Focus a xs rest -> Split a xs ys (rest ++ ys)
  | right {rest} : Focus a ys rest -> Split a xs ys (xs ++ rest)

def Focus.split {X : Type} {a : X} (xs ys : List X) {rest}
    (f : Focus a (xs ++ ys) rest) : Split a xs ys rest :=
  match xs, f with
  | [], f => .right f
  | _ :: _, .head => .left .head
  | _ :: xs, .tail f =>
    match f.split xs ys with
    | .left f => .left (.tail f)
    | .right f => .right f

structure Focus.Pullback {X : Type} (a : X) (xs rest : List X) where
  remainder : List X
  selected : Focus a xs remainder
  exchange : Permutation remainder rest

/-- Pull a marked occurrence back through exchange, retaining an explicit
    permutation on every unselected occurrence. No formula comparison is used. -/
def Permutation.pullback {X : Type} {a : X} {xs ys rest}
    (p : Permutation xs ys) (f : Focus a ys rest) : Focus.Pullback a xs rest :=
  match p, f with
  | .cons _ p, .head => .mk _ .head p
  | .cons b p, .tail f =>
    let r := p.pullback f
    .mk _ (.tail r.selected) (.cons b r.exchange)
  | .swap _ b xs, .head => .mk _ (.tail .head) (.reflexive (b :: xs))
  | .swap b _ xs, .tail .head => .mk _ .head (.reflexive (b :: xs))
  | .swap b c _, .tail (.tail f) => .mk _ (.tail (.tail f)) (.swap b c _)
  | .trans p q, f =>
    let rq := q.pullback f
    let rp := p.pullback rq.selected
    .mk _ rp.selected (.trans rp.exchange rq.exchange)
termination_by structural p

def Permutation.reverse {X : Type} {xs ys : List X} (p : Permutation xs ys) :
    Permutation ys xs :=
  match p with
  | .nil => .nil
  | .cons a p => .cons a p.reverse
  | .swap a b xs => .swap b a xs
  | .trans p q => .trans q.reverse p.reverse

def Permutation.appendLeft {X : Type} (xs : List X) {ys zs} (p : Permutation ys zs) :
    Permutation (xs ++ ys) (xs ++ zs) :=
  match xs with
  | [] => p
  | a :: xs => .cons a (p.appendLeft xs)

def Permutation.swapPrefix {X : Type} (xs ys zs : List X) :
    Permutation (xs ++ (ys ++ zs)) (ys ++ (xs ++ zs)) := by
  simpa only [List.append_assoc] using (Permutation.appendComm xs ys).appendRight zs

/-- Exchange the middle two blocks while preserving each block's order. -/
def Permutation.interleave {X : Type} (xs ys zs ws : List X) :
    Permutation ((xs ++ ys) ++ (zs ++ ws)) ((xs ++ zs) ++ (ys ++ ws)) := by
  simpa only [List.append_assoc] using (Permutation.swapPrefix ys zs ws).appendLeft xs

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
