import Libraries.Api.Rule
import Libraries.Api.Composition
import Libraries.Word

/-! Convert the unary magnitudes of language values to bounded words
inside SL. The sign is separate from the magnitude. Negative zero and
out-of-range magnitudes have no encoding. -/
namespace Gnosis.Libraries.Scalar
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (pack3 v0)

abbrev slots : Slots := [U] :: [U] :: [U] :: [U] :: Word.slots
def doubleSlot : Slot slots [U] := .here
def unsignedSlot : Slot slots [U] := .there .here
def signedSlot : Slot slots [U] := .there (.there .here)
def orderSlot : Slot slots [U] := .there (.there (.there .here))
def includeWord : Labels Word.slots slots := fun i => .there (.there (.there (.there i)))
def addSlot := includeWord Word.addSlot

private def succ {G : Scope} (x : Expr G) := Expr.fork .leaf x

private def doubleBody : Body slots [U] :=
  .either (.equal v0 (.fork .leaf .leaf))
    (ruleFor q with a b => .both (.equal q (.fork (succ a) (succ (succ b))))
      (.call doubleSlot (.fork a b)))

private def unsignedBody : Body slots [U] :=
  .either (.equal v0 (pack3 .leaf .leaf .leaf))
    (ruleFor q with n x y bits =>
      .both (.either (.equal q (pack3 (succ n) y (.fork .leaf bits)))
        (.equal q (pack3 (succ n) (succ y) (.fork (succ .leaf) bits))))
        (.both (.call doubleSlot (.fork x y)) (.call unsignedSlot (pack3 n x bits))))

/- n is the number of magnitude bits in the positive range. A negative
value has magnitude 1+x with x fitting in n bits. Its full word added
to the magnitude must yield zero modulo 2^(n+1). -/
private def signedBody : Body slots [U] :=
  .either (ruleFor q with n x bits small =>
    .both (.equal q (pack3 n (.fork .leaf x) bits))
      (.both (.call unsignedSlot (pack3 n x small))
        (.call unsignedSlot (pack3 (succ n) x bits))))
    (ruleFor q with n x bits small mag raw zero =>
      .both (.equal q (pack3 n (.fork (succ .leaf) (succ x)) bits))
        (.both (.call unsignedSlot (pack3 n x small))
          (.both (.call unsignedSlot (pack3 (succ n) (succ x) mag))
            (.both (.call unsignedSlot (pack3 (succ n) raw bits))
              (.both (.call unsignedSlot (pack3 (succ n) .leaf zero))
                (.call addSlot (.fork mag (.fork bits (.fork .leaf zero)))))))))

private def orderBody : Body slots [U] :=
  .either (ruleFor q with y => .equal q (.fork .leaf y))
    (ruleFor q with x y =>
      .both (.equal q (.fork (succ x) (succ y))) (.call orderSlot (.fork x y)))

def theory : Program slots where
  body := fun {G} i => match G, i with
    | _, .here => doubleBody
    | _, .there .here => unsignedBody
    | _, .there (.there .here) => signedBody
    | _, .there (.there (.there .here)) => orderBody
    | _, .there (.there (.there (.there j))) => (Word.theory.body j).map includeWord

def Double (x y : Data) := Holds theory doubleSlot (.fork x y)
def Unsigned (n : Nat) (x b : Data) := Holds theory unsignedSlot (.fork (natCode n) (.fork x b))
def Signed (n : Nat) (x b : Data) := Holds theory signedSlot (.fork (natCode n) (.fork x b))
def Add (a b z : Data) := Holds theory addSlot (Word.packet a b false z)
def Le (a b : Data) := Holds theory orderSlot (.fork a b)

local macro "peelScalar" : tactic => `(tactic|
  simp only [Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke, pack3, Services.pair,
    Services.fork, succ, v0, Expr.get, single, Api.bind, Data.fork.injEq, and_assoc,
    exists_and_left, exists_eq_left, exists_eq_left', true_and, and_true,
    and_false, false_and, true_or, or_true, false_or, or_false])

theorem add (n x y z : Nat) :
    Add (Word.bits n x) (Word.bits n y) (Word.bits n z) <->
      z % 2^n = (x + y) % 2^n := by
  unfold Add addSlot
  rw [<- adequate, transport (p := Word.theory) (f := @includeWord) (by
    intro K j; cases j with
    | here => rfl
    | there i => nomatch i), Word.exact, Bool.toNat_false, Nat.add_zero]

theorem le (x y : Nat) : Le (natCode x) (natCode y) <-> x <= y := by
  induction x generalizing y with
  | zero =>
    change Run _ (single _) orderBody <-> _
    unfold orderBody
    rw [natCode]
    peelScalar
    simp
  | succ x ih =>
    cases y <;> change Run _ (single _) orderBody <-> _
    all_goals unfold orderBody; simp only [natCode]; peelScalar
    . simp
    . simpa [Le] using ih _

theorem double (x : Nat) (y : Data) : Double (natCode x) y <-> y = natCode (2*x) := by
  induction x generalizing y with
  | zero =>
    change Run _ (single _) doubleBody <-> _
    unfold doubleBody
    simp only [natCode]
    peelScalar
    simp
  | succ x ih =>
    change Run _ (single _) doubleBody <-> _
    unfold doubleBody Double at *
    rw [Nat.mul_succ]
    simp only [natCode]
    peelScalar
    simp [ih]

private theorem unsignedZero (x b : Data) :
    Unsigned 0 x b <-> x = .leaf /\ b = .leaf := by
  change Run _ (single _) unsignedBody <-> _
  unfold unsignedBody
  rw [natCode]
  peelScalar
  simp

private theorem unsignedStep (n : Nat) (x b : Data) :
    Unsigned (n+1) x b <->
      exists a y t, ((x = y /\ b = .fork .leaf t) \/
        (x = .fork .leaf y /\ b = .fork (.fork .leaf .leaf) t)) /\
        Double a y /\ Unsigned n a t := by
  change Run _ (single _) unsignedBody <-> _
  unfold unsignedBody Unsigned Double
  rw [natCode]
  peelScalar
  simp [<- and_or_left, and_assoc]

private theorem bitsDouble (n i : Nat) :
    Word.bits (n+1) (2*i) = .fork .leaf (Word.bits n i) /\
    Word.bits (n+1) (2*i+1) = .fork (.fork .leaf .leaf) (Word.bits n i) := by
  simp [Word.bits, Word.low, Word.bit, show (2*i+1)/2 = i by omega]

theorem unsigned (n : Nat) (x b : Data) :
    Unsigned n x b <-> exists i, i < 2^n /\ x = natCode i /\ b = Word.bits n i := by
  induction n generalizing x b with
  | zero =>
    rw [unsignedZero]
    simp [natCode, Word.bits]
  | succ n ih =>
    rw [unsignedStep, Nat.pow_succ]
    constructor
    . intro h
      let .intro a (.intro y (.intro t (.intro parts (.intro twice tail)))) := h
      let .intro i (.intro small (.intro val bits)) := (ih a t).mp tail
      rw [val, double] at twice
      subst t y
      rcases parts with even | odd
      . exact .intro (2*i) (.intro (by omega) (.intro even.1
          (even.2.trans (bitsDouble n i).1.symm)))
      . exact .intro (2*i+1) (.intro (by omega) (.intro odd.1
          (odd.2.trans (bitsDouble n i).2.symm)))
    . intro h
      let .intro i (.intro small (.intro val bits)) := h
      subst x b
      let k := i / 2
      refine .intro (natCode k) (.intro (natCode (2*k)) (.intro (Word.bits n k)
        (.intro ?_ (.intro ((double ..).mpr rfl)
          ((ih ..).mpr (.intro k (.intro (by unfold k; omega) (.intro rfl rfl))))))))
      have split : i = 2*k \/ i = 2*k+1 := by unfold k; omega
      rcases split with eq | eq
      . exact .inl (.intro (congrArg natCode eq)
          ((congrArg (Word.bits _) eq).trans (bitsDouble n k).1))
      . exact .inr (.intro (congrArg natCode eq)
          ((congrArg (Word.bits _) eq).trans (bitsDouble n k).2))

private theorem peelSigned (n : Nat) (x b : Data) :
    Signed n x b <->
      (exists m small, x = .fork .leaf m /\ Unsigned n m small /\ Unsigned (n+1) m b) \/
      (exists m small mag raw zero, x = .fork (.fork .leaf .leaf) (.fork .leaf m) /\
        Unsigned n m small /\ Unsigned (n+1) (.fork .leaf m) mag /\
        Unsigned (n+1) raw b /\ Unsigned (n+1) .leaf zero /\ Add mag b zero) := by
  change Run _ (single _) signedBody <-> _
  unfold signedBody Unsigned Add Word.packet
  simp only [natCode, Word.bit]
  peelScalar

theorem code_inj {x y : Nat} (h : natCode x = natCode y) : x = y := by
  induction x generalizing y with
  | zero => cases y <;> simp_all [natCode]
  | succ x ih =>
    cases y with
    | zero => cases h
    | succ y => exact congrArg Nat.succ (ih (Data.fork.inj h).2)

private theorem atCode (n i : Nat) (b : Data) :
    Unsigned n (natCode i) b <-> i < 2^n /\ b = Word.bits n i := by
  rw [unsigned]
  constructor
  . intro h
    let .intro j (.intro bound (.intro eq val)) := h
    rw [code_inj eq]
    exact .intro bound val
  . exact fun h => .intro i (.intro h.1 (.intro rfl h.2))

def signedCode (i : Int) : Data :=
  .fork (if i < 0 then .fork .leaf .leaf else .leaf) (natCode i.natAbs)

def asUnsigned (n : Nat) (i : Int) := if i < 0 then 2^(n+1) - i.natAbs else i.natAbs

private theorem wrap (n m raw : Nat) (small : m < 2^n) (bound : raw < 2^(n+1)) :
    Add (Word.bits (n+1) (m+1)) (Word.bits (n+1) raw) (Word.bits (n+1) 0) <->
      raw = 2^(n+1) - (m+1) := by
  rw [add, Nat.zero_mod, Nat.pow_succ]
  rw [Nat.pow_succ] at bound
  by_cases lt : m+1+raw < 2^n*2
  . rw [Nat.mod_eq_of_lt lt]; omega
  . rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem signed (n : Nat) (x b : Data) :
    Signed n x b <->
    exists i : Int, -(2^n) <= i /\ i < 2^n /\ x = signedCode i /\
      b = Word.bits (n+1) (asUnsigned n i) := by
  rw [peelSigned]
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  have cast : (2 : Int)^n = ((2^n : Nat) : Int) := by simp
  rw [cast]
  constructor
  . intro h
    rcases h with plus | minus
    . let .intro m (.intro small (.intro eq (.intro check full))) := plus
      let .intro i (.intro lt (.intro val _)) := (unsigned ..).mp check
      rw [val, atCode] at full
      refine .intro (i : Int) (.intro (by omega) (.intro (by omega) ?_))
      rw [eq, val]
      exact .intro rfl full.2
    . let .intro m (.intro small (.intro mag (.intro raw (.intro zero facts)))) := minus
      let .intro eq (.intro check (.intro size (.intro value (.intro z addition)))) := facts
      let .intro i (.intro lt (.intro val _)) := (unsigned ..).mp check
      let .intro r (.intro bound (.intro _ bits)) := (unsigned ..).mp value
      rw [val] at size eq
      have magEq := ((atCode (n+1) (i+1) mag).mp size).2
      have zEq := ((atCode (n+1) 0 zero).mp z).2
      rw [magEq, zEq, bits, wrap n i r lt bound] at addition
      refine .intro (Int.negSucc i) (.intro (by omega) (.intro (by omega) ?_))
      rw [eq, bits, addition]
      simp [signedCode, asUnsigned, natCode]
  . intro h
    let .intro i (.intro lo (.intro hi (.intro eq val))) := h
    subst x b
    cases i with
    | ofNat i =>
      change (i : Int) < _ at hi
      exact .inl (.intro (natCode i) (.intro (Word.bits n i) (.intro rfl
        (.intro ((atCode ..).mpr (.intro (by omega) rfl))
          ((atCode (n+1) i _).mpr (.intro (by rw [Nat.pow_succ]; omega) rfl))))))
    | negSucc i =>
      have lt : i < 2^n := by omega
      let raw := 2^(n+1) - (i+1)
      have bound : raw < 2^(n+1) := by unfold raw; rw [Nat.pow_succ]; omega
      refine .inr (.intro (natCode i) (.intro (Word.bits n i)
        (.intro (Word.bits (n+1) (i+1)) (.intro (natCode raw)
          (.intro (Word.bits (n+1) 0) (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_))))))))))
      . simp [signedCode, natCode]
      . exact (atCode ..).mpr (.intro lt rfl)
      . exact (atCode (n+1) (i+1) _).mpr (.intro (by rw [Nat.pow_succ]; omega) rfl)
      . exact (atCode ..).mpr (.intro bound (by simp [asUnsigned, raw]))
      . exact (atCode (n+1) 0 _).mpr (.intro (by rw [Nat.pow_succ]; omega) rfl)
      . simpa [asUnsigned, raw] using (wrap n i raw lt bound).mpr rfl

theorem natural (d : Data) :
    (exists y, Double d y) <-> exists n, d = natCode n := by
  constructor
  . induction d with
    | leaf => exact fun _ => .intro 0 rfl
    | fork l r _ ih =>
      intro h
      let .intro y p := h
      change Run _ (single _) doubleBody at p
      unfold doubleBody at p
      simp [Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke, succ,
        v0, Expr.get, single, Api.bind, and_assoc] at p
      let .intro eq (.intro b (.intro _ sub)) := p
      let .intro n val := ih (.intro b sub)
      exact .intro (n+1) (by rw [natCode, eq, val])
  . intro h
    let .intro n eq := h
    rw [eq]
    exact .intro _ ((double ..).mpr rfl)

theorem atWord {n i : Nat} (bound : i < 2^n) (d : Data) :
    Unsigned n d (Word.bits n i) <-> d = natCode i := by
  constructor
  . intro h
    let .intro j (.intro lt (.intro val eq)) := (unsigned ..).mp h
    have sum := (add n i 0 i).mpr (by simp)
    have typed : Add (Word.bits n i) (Word.bits n 0) (Word.bits n j) := by
      rw [<- eq]
      exact sum
    rw [add, Nat.add_zero, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt bound] at typed
    rw [val, typed]
  . intro eq
    rw [eq, atCode]
    exact .intro bound rfl

end Gnosis.Libraries.Scalar
