import Libraries.Arguments

/-! One-shot argument selection as positive SL definitions. The raw and
selected vectors have distinct tags. Skipping past the end is an error.
Skipping exactly the length succeeds and returns a selected empty vector. -/
namespace Gnosis.Libraries.InputView
open Api Object Arguments
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (event pack3 vector)

abbrev slots : Slots := [U] :: [U] :: [U] :: Scalar.slots
def stepSlot : Slot slots [U] := .here
def pickSlot : Slot slots [U] := .there .here
def lengthSlot : Slot slots [U] := .there (.there .here)
def inject : Labels Scalar.slots slots := fun i => .there (.there (.there i))

private def next {G : Scope} (x : Expr G) := Expr.fork .leaf x
private def used {G : Scope} (x : Expr G) := Expr.fork (next .leaf) x

private def lengthBody : Body slots [U] :=
  .either (.equal Services.v0 (.fork .leaf .leaf))
    (ruleFor q with x xs n =>
      .both (.equal q (.fork (.fork x xs) (next n))) (.call lengthSlot (.fork xs n)))

-- The result is either a failure leaf or a wrapped suffix.
private def pickBody : Body slots [U] :=
  .either (ruleFor q with xs i => .equal q (pack3 (used xs) i .leaf))
    (.either (ruleFor q with xs n => .equal q (pack3 (next xs) (used n) .leaf))
      (.either (ruleFor q with xs => .equal q (pack3 (next xs) (next .leaf) .leaf))
        (.either (ruleFor q with xs => .equal q (pack3 (next xs) (next (next .leaf)) (next xs)))
          (.either (ruleFor q with n =>
              .equal q (pack3 (next .leaf) (next (next (next n))) .leaf))
            (ruleFor q with x xs n out =>
              .both (.equal q (pack3 (next (.fork x xs)) (next (next (next n))) out))
                (.call pickSlot (pack3 (next xs) (next (next n)) out)))))))

private def signed {G : Scope} (i x : Expr G) : Body slots G :=
  .call (inject Scalar.signedSlot) (pack3 (.lit (natCode 31)) i x)

private def request {G : Scope} (i r : Expr G) :=
  Expr.fork (event 11 (.fork (event 2 i) .leaf)) (event 2 r)

private def stepBody : Body slots [U] :=
  .either (ruleFor q with s i x =>
    .both (.equal q (pack3 s (request i (.lit (Scalar.signedCode (-1)))) s))
      (.both (signed i x) (.call pickSlot (pack3 s i .leaf))))
    (ruleFor q with s i x ys n =>
      .both (.equal q (pack3 s (request i (next n)) (used ys)))
        (.both (signed i x) (.both (.call pickSlot (pack3 s i (next ys)))
          (.call lengthSlot (.fork ys n)))))

def theory : Program slots where
  body := fun i => match i with
    | .here => stepBody
    | .there .here => pickBody
    | .there (.there .here) => lengthBody
    | .there (.there (.there j)) => (Scalar.theory.body j).map inject

def code (selected : Bool) (xs : List Arg) :=
  Data.fork (if selected then .fork .leaf .leaf else .leaf) (vector word xs)

def call (i r : Data) :=
  Data.fork (taggedCode 11 (.fork (taggedCode 2 i) .leaf)) (taggedCode 2 r)

def Pick (s i out : Data) := Holds theory pickSlot (.fork s (.fork i out))
def Length (xs n : Data) := Holds theory lengthSlot (.fork xs n)

private theorem imported (i : Slot Scalar.slots [U]) (d : Data) :
    Holds theory (inject i) d <-> Holds Scalar.theory i d := by
  rw [<- adequate, <- adequate]
  apply transport (f := @inject)
  intro K j
  cases j <;> repeat' first | rfl | (rename_i i; cases i)

local macro "peelView" : tactic => `(tactic|
  simp only [Run.choice, Run.test, Run.pair, Run.existsValue, Run.invoke, imported,
    request, signed, pack3, next, used, event, Services.tagTerm, Services.quote,
    Services.pair, Services.fork, Services.v0, Expr.get, Expr.getLit, single, Api.bind,
    Data.fork.injEq, and_assoc, exists_and_left, exists_eq_left, exists_eq_left',
    true_and, and_true, false_and, and_false, false_or, or_false, true_or, or_true])

theorem length (xs : List Arg) (n : Data) :
    Length (vector word xs) n <-> n = natCode xs.length := by
  induction xs generalizing n with
  | nil =>
    change Run _ (single _) lengthBody <-> _
    unfold lengthBody
    simp only [vector]
    peelView
    simp [natCode]
  | cons x xs ih =>
    change Run _ (single _) lengthBody <-> _
    unfold lengthBody
    simp only [vector]
    peelView
    simp
    change (exists m, n = .fork .leaf m /\ Length (vector word xs) m) <-> _
    simp [ih, natCode]

theorem skip (xs : List Arg) (k : Nat) (out : Data) :
    Pick (code false xs) (.fork .leaf (natCode (k+1))) out <->
    out = if k <= xs.length then .fork .leaf (vector word (xs.drop k)) else .leaf := by
  induction k generalizing xs with
  | zero =>
    change Run _ (single _) pickBody <-> _
    unfold pickBody
    simp only [code, Bool.false_eq_true, ite_false, natCode]
    peelView
    simp
  | succ k ih =>
    cases xs <;> change Run _ (single _) pickBody <-> _
    all_goals
      unfold pickBody
      simp only [code, Bool.false_eq_true, ite_false, vector, natCode]
      peelView
    . simp
    . rename_i x xs
      simpa [Pick, code, natCode] using ih xs

def select (selected : Bool) (xs : List Arg) (i : Int) : Option (List Arg) :=
  if selected || i < 1 || (xs.length : Int) + 1 < i then none
  else some (xs.drop (i.toNat - 1))

def encode : Option (List Arg) -> Data
  | none => .leaf
  | some xs => .fork .leaf (vector word xs)

theorem pick (selected : Bool) (xs : List Arg) (i : Int) (out : Data) :
    Pick (code selected xs) (Scalar.signedCode i) out <->
      out = encode (select selected xs i) := by
  cases selected
  case true =>
    change Run _ (single _) pickBody <-> _
    unfold pickBody
    simp only [code, ite_true]
    peelView
    simp [select, encode]
  by_cases low : i < 0
  . change Run _ (single _) pickBody <-> _
    unfold pickBody
    simp only [code, Bool.false_eq_true, ite_false, Scalar.signedCode, low, ite_true]
    peelView
    simp [select, show i < 1 by omega, encode]
  by_cases zero : i = 0
  . subst i
    change Run _ (single _) pickBody <-> _
    unfold pickBody
    simp only [code, Bool.false_eq_true, ite_false, show Scalar.signedCode 0 = .fork .leaf .leaf from rfl]
    peelView
    simp [select, encode]
  have form : Scalar.signedCode i = .fork .leaf (natCode (i.toNat - 1 + 1)) := by
    simp only [Scalar.signedCode, ite_eq_right low]
    rw [show i.natAbs = i.toNat - 1 + 1 by omega]
  rw [form, skip]
  simp [select, show Not (i < 1) by omega]
  split <;> split <;> first | rfl | omega

theorem peel (s e t : Data) :
    Provable theory stepSlot (.fork s (.fork e t)) <->
    (exists i x, e = call i (Scalar.signedCode (-1)) /\ t = s /\
      Scalar.Signed 31 i x /\ Pick s i .leaf) \/
    (exists i x ys n, e = call i (.fork .leaf n) /\ t = .fork (.fork .leaf .leaf) ys /\
      Scalar.Signed 31 i x /\ Pick s i (.fork .leaf ys) /\ Length ys n) := by
  rw [adequate]
  change Run _ (single _) stepBody <-> _
  unfold stepBody Pick Length Scalar.Signed call taggedCode
  peelView

def answer : Option (List Arg) -> Data
  | none => Scalar.signedCode (-1)
  | some ys => .fork .leaf (natCode ys.length)

def after (s : Data) : Option (List Arg) -> Data
  | none => s
  | some ys => code true ys

/-- Invert an arbitrary call and successor. The signed argument, exact
suffix and return count all come from the same instance of the rules. -/
theorem exact (chosen : Bool) (xs : List Arg) (e t : Data) :
    Provable theory stepSlot (.fork (code chosen xs) (.fork e t)) <->
    exists i : Int32, let result := select chosen xs i.toInt
                      e = call (Scalar.signedCode i.toInt) (answer result) /\
                      t = after (code chosen xs) result := by
  rw [peel]
  constructor
  . rintro (bad | good)
    . let .intro a (.intro x (.intro eq (.intro same (.intro sign h)))) := bad
      let .intro i (.intro lo (.intro hi (.intro val _))) := (Scalar.signed ..).mp sign
      subst a
      refine .intro (Int32.ofInt i) ?_
      rw [Int32.toInt_ofInt_of_le lo hi]
      have result := (pick ..).mp h
      cases sel : select chosen xs i with
      | none => exact .intro eq same
      | some => rw [sel] at result; cases result
    . let .intro a (.intro x (.intro ys (.intro n (.intro eq
        (.intro same (.intro sign (.intro h count))))))) := good
      let .intro i (.intro lo (.intro hi (.intro val _))) := (Scalar.signed ..).mp sign
      subst a
      refine .intro (Int32.ofInt i) ?_
      rw [Int32.toInt_ofInt_of_le lo hi]
      have result := (pick ..).mp h
      cases sel : select chosen xs i with
      | none => rw [sel] at result; cases result
      | some zs =>
        rw [sel] at result
        cases result
        rw [(length ..).mp count] at eq
        exact .intro eq same
  . intro w
    let .intro i h := w
    dsimp only at h
    have sign := (Scalar.signed 31 _ _).mpr (.intro i.toInt (.intro i.le_toInt
      (.intro i.toInt_lt (.intro rfl rfl))))
    cases sel : select chosen xs i.toInt with
    | none =>
      rw [sel] at h
      exact .inl (.intro _ (.intro _ (.intro h.1 (.intro h.2 (.intro sign
        ((pick ..).mpr (by rw [sel]; rfl)))))))
    | some ys =>
      rw [sel] at h
      exact .inr (.intro _ (.intro _ (.intro _ (.intro _ (.intro h.1 (.intro h.2
        (.intro sign (.intro ((pick ..).mpr (by rw [sel]; rfl)) ((length ..).mpr rfl)))))))))

end Gnosis.Libraries.InputView
