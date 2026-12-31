import Libraries.Scalar

/-! The immutable argument vector excludes the program name. Its encoded
slot zero is empty. An empty argument and a missing argument both answer
-1 at every byte offset. Offsets start at zero. -/
namespace Gnosis.Libraries.Arguments
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (event pack3 vector)

abbrev Arg := List UInt8

structure View where
  words : List Arg
  clean : forall word, List.Mem word words -> Not (List.Mem 0 word)

def get (argv : View) (i k : Int) : Option UInt8 := do
  if i < 1 || k < 0 then none else
    let word <- argv.words[i.toNat - 1]?
    word[k.toNat]?

def result (argv : View) (i k : Int) : Int :=
  match get argv i k with
  | none => -1
  | some b => b.toNat

def byte (b : UInt8) := Data.fork .leaf (natCode b.toNat)
def word (bs : Arg) := vector byte bs
def code (argv : View) := Data.fork .leaf (vector word argv.words)

private theorem vector_inj {X : Type} {f : X -> Data} {xs ys : List X}
    (inj : forall {x y}, f x = f y -> x = y) (eq : vector f xs = vector f ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      simp only [vector, Data.fork.injEq] at eq
      rw [inj eq.1, ih eq.2]

theorem code_inj {s t : View} (h : code s = code t) : s = t := by
  have b {x y : UInt8} (e : byte x = byte y) : x = y :=
    UInt8.toNat_inj.mp (Scalar.code_inj (Data.fork.inj e).2)
  cases s; cases t
  congr 1
  exact vector_inj (fun e => vector_inj b e) (Data.fork.inj h).2

abbrev slots : Slots := [U] :: [U] :: Scalar.slots
def stepSlot : Slot slots [U] := .here
def lookupSlot : Slot slots [U] := .there .here
def inject : Labels Scalar.slots slots := fun i => .there (.there i)

private def lookupBody : Body slots [U] :=
  .either (ruleFor q with xs n => .equal q (pack3 xs (.fork (.fork .leaf .leaf) n) .leaf))
    (.either (ruleFor q with n => .equal q (pack3 .leaf (.fork .leaf n) .leaf))
      (.either (ruleFor q with x xs => .equal q (pack3 (.fork x xs) (.fork .leaf .leaf) x))
        (ruleFor q with x xs n v =>
          .both (.equal q (pack3 (.fork x xs) (.fork .leaf (.fork .leaf n)) v))
            (.call lookupSlot (pack3 xs (.fork .leaf n) v)))))

private def signed {G : Scope} (n : Nat) (x bits : Expr G) : Body slots G :=
  .call (inject Scalar.signedSlot) (pack3 (.lit (natCode n)) x bits)

private def stepBody : Body slots [U] :=
  ruleFor q with s e i x k y r bs b z =>
    .both (.equal q (pack3 s e s))
      (.both (signed 31 i x) (.both (signed 63 k y)
        (.both (.call lookupSlot (pack3 s i bs))
          (.both (.call lookupSlot (pack3 bs k b))
            (.both (.either
                (.both (.equal b .leaf) (.both (.equal z .leaf)
                  (.equal r (.lit (Scalar.signedCode (-1))))))
                (.both (.equal b (.fork .leaf z)) (.equal r b)))
              (.equal e (.fork (event 8 (pack3 (event 2 i) (event 3 k) .leaf)) (event 3 r))))))))

def theory : Program slots where
  body := fun i => match i with
    | .here => stepBody
    | .there .here => lookupBody
    | .there (.there j) => (Scalar.theory.body j).map inject

def Lookup (xs i out : Data) := Holds theory lookupSlot (.fork xs (.fork i out))

private theorem imported (i : Slot Scalar.slots [U]) (d : Data) :
    Holds theory (inject i) d <-> Holds Scalar.theory i d := by
  rw [<- adequate, <- adequate]
  apply transport (f := @inject)
  intro K j
  cases j <;> repeat' first | rfl | (rename_i i; cases i)

local macro "peelArgs" : tactic => `(tactic|
  simp only [Run.choice, Run.test, Run.pair, Run.existsValue, Run.invoke, imported, signed,
    pack3, event, Services.tagTerm, Services.quote, Services.pair, Services.fork,
    Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq, and_assoc, exists_and_left,
    exists_eq_left, exists_eq_left', true_and, and_true, false_and, and_false, false_or,
    or_false, true_or, or_true])

def select {X : Type} (f : X -> Data) (xs : List X) (i : Int) : Data :=
  if i < 0 then .leaf else (xs[i.toNat]?.map f).getD .leaf

private theorem nth {X : Type} (f : X -> Data) (xs : List X) (n : Nat) (out : Data) :
    Lookup (vector f xs) (.fork .leaf (natCode n)) out <->
      out = (xs[n]?.map f).getD .leaf := by
  induction xs generalizing n with
  | nil =>
    change Run _ (single _) lookupBody <-> _
    unfold lookupBody
    simp only [vector]
    peelArgs
    simp
  | cons a xs ih =>
    cases n <;> change Run _ (single _) lookupBody <-> _
    all_goals unfold lookupBody; simp only [vector, natCode]; peelArgs
    . simp
    . simpa [Lookup] using ih _

theorem lookup {X : Type} (f : X -> Data) (xs : List X) (i : Int) (out : Data) :
    Lookup (vector f xs) (Scalar.signedCode i) out <-> out = select f xs i := by
  unfold Scalar.signedCode select
  split
  . change Run _ (single _) lookupBody <-> _
    unfold lookupBody
    peelArgs
    simp
  . rw [show i.natAbs = i.toNat by omega, nth]

def call (i k r : Data) := Data.fork
  (taggedCode 8 (.fork (taggedCode 2 i) (.fork (taggedCode 3 k) .leaf))) (taggedCode 3 r)

def Reply (s i k r : Data) :=
  exists bs b z, Lookup s i bs /\ Lookup bs k b /\
    ((b = .leaf /\ z = .leaf /\ r = Scalar.signedCode (-1)) \/
      (b = .fork .leaf z /\ r = b))

theorem peel (s e t : Data) :
    Provable theory stepSlot (.fork s (.fork e t)) <->
    t = s /\ exists i x, Scalar.Signed 31 i x /\ exists k y, Scalar.Signed 63 k y /\
      exists r, Reply s i k r /\ e = call i k r := by
  rw [adequate]
  change Run _ (single _) stepBody <-> _
  unfold stepBody Reply Scalar.Signed Lookup call taggedCode
  peelArgs
  simp only [<- exists_and_right, <- exists_and_left, and_assoc]

def entry (argv : View) (i : Int) :=
  if i < 1 then [] else argv.words[i.toNat - 1]?.getD []

private theorem index (argv : View) (i : Int) (out : Data) :
    Lookup (code argv) (Scalar.signedCode i) out <-> out = word (entry argv i) := by
  change Lookup (vector word ([] :: argv.words)) _ _ <-> _
  rw [lookup]
  unfold select entry
  by_cases neg : i < 0
  . rw [ite_eq_left neg, ite_eq_left (show i < 1 by omega)]
    rfl
  rw [ite_eq_right neg]
  split
  . rw [show i.toNat = 0 by omega]; rfl
  . have pos : 0 < i.toNat := by omega
    rw [show i.toNat = (i.toNat - 1) + 1 by omega, List.getElem?_cons_succ, Nat.add_sub_cancel]
    cases argv.words[i.toNat - 1]? <;> rfl

private theorem selected (argv : View) (i k : Int) :
    select byte (entry argv i) k = ((get argv i k).map byte).getD .leaf := by
  by_cases neg : k < 0
  . simp [select, get, neg]
  by_cases skip : i < 1
  . simp [select, entry, get, neg, skip]
  simp [select, entry, get, neg, skip]
  cases argv.words[i.toNat - 1]? <;> rfl

theorem reply (argv : View) (i k : Int) (r : Data) :
    Reply (code argv) (Scalar.signedCode i) (Scalar.signedCode k) r <->
    r = Scalar.signedCode (result argv i k) := by
  simp only [Reply, exists_and_left, index, exists_eq_left]
  unfold word
  simp only [lookup, selected, exists_eq_left]
  unfold result
  have nonneg (n : Nat) : Not ((n : Int) < 0) := by omega
  cases get argv i k <;> simp [byte, Scalar.signedCode, nonneg]

/-- The caller chooses neither the byte nor a different successor.
Both signed arguments must have a valid representation. -/
theorem exact (argv : View) (e t : Data) :
    Provable theory stepSlot (.fork (code argv) (.fork e t)) <->
    t = code argv /\ exists (i : Int32) (k : Int64),
      e = call (Scalar.signedCode i.toInt) (Scalar.signedCode k.toInt)
        (Scalar.signedCode (result argv i.toInt k.toInt)) := by
  rw [peel]
  apply and_congr_right
  intro _
  constructor
  . intro h
    let .intro a (.intro x (.intro ha (.intro b (.intro y (.intro hb (.intro r (.intro ok same))))))) := h
    let .intro i (.intro lo (.intro hi (.intro eq _))) := (Scalar.signed ..).mp ha
    let .intro k (.intro low (.intro high (.intro val _))) := (Scalar.signed ..).mp hb
    subst a b
    rw [(reply ..).mp ok] at same
    refine .intro (Int32.ofInt i) (.intro (Int64.ofInt k) ?_)
    rw [Int32.toInt_ofInt_of_le lo hi, Int64.toInt_ofInt_of_le low high]
    exact same
  . intro h
    let .intro i (.intro k same) := h
    have a := (Scalar.signed 31 _ _).mpr (.intro i.toInt (.intro i.le_toInt
      (.intro i.toInt_lt (.intro rfl rfl))))
    have b := (Scalar.signed 63 _ _).mpr (.intro k.toInt (.intro k.le_toInt
      (.intro k.toInt_lt (.intro rfl rfl))))
    exact .intro _ (.intro _ (.intro a (.intro _ (.intro _ (.intro b
      (.intro _ (.intro ((reply ..).mpr rfl) same)))))))

theorem read_present {argv : View} {i k : Int} {b : UInt8} (hit : get argv i k = some b) :
    0 < b.toNat /\ result argv i k = b.toNat := by
  refine .intro ?_ (by simp [result, hit])
  simp [get, Option.bind_eq_some_iff] at hit
  let .intro _ (.intro arg (.intro found cell)) := hit
  have nonzero := argv.clean arg (List.mem_of_getElem? found)
  have ne : Not (b = 0) := fun eq => nonzero (by rw [<- eq]; exact List.mem_of_getElem? cell)
  exact Nat.pos_of_ne_zero (fun eq => ne (UInt8.toNat_inj.mp eq))

end Gnosis.Libraries.Arguments
