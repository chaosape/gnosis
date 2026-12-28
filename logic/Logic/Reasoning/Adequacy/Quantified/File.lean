import Logic.Reasoning.Adequacy.Quantified.Replay

/-! The standalone format fixes a total signature by two finite prefixes.
Beyond the prefixes constructors are nullary and constants have base type
zero. The expected claim includes the whole presentation. The evidence
must repeat it exactly, including unused declarations. -/

namespace Logic.Reasoning.Adequacy.Quantified.File

open Logic.HigherOrder (TypeExpr)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Higher.Wire (readTokens render)

variable {a : Nat -> Nat} {n : Nat}

def putExpr : TypeExpr a n -> Code
  | .param i => .pair (.nat 0) (.nat i.val)
  | .base s => .nat s
  | .arrow s t => .pair (.nat 1) (.pair (putExpr s) (putExpr t))
  | .con c f => .pair (.nat (c+2)) (packFin _ (fun i => putExpr (f i)))

mutual
  def getExpr (a : Nat -> Nat) (n : Nat) : Code -> Option (TypeExpr a n)
    | .nat s => some (.base s)
    | .pair (.nat 0) (.nat i) =>
      if h : i < n then some (.param (Fin.mk i h)) else none
    | .pair (.nat 1) (.pair x y) => do return .arrow (<- getExpr a n x) (<- getExpr a n y)
    | .pair (.nat (c+2)) xs => do return .con c (<- getArgs a n (a c) xs)
    | _ => none
  def getArgs (a : Nat -> Nat) (n : Nat) :
      (k : Nat) -> Code -> Option (Fin k -> TypeExpr a n)
    | 0, .nat 0 => some Fin.elim0
    | k+1, .pair x xs => do return Fin.cases (<- getExpr a n x) (<- getArgs a n k xs)
    | _, _ => none
end

theorem args_round (k : Nat) (f : Fin k -> TypeExpr a n)
    (h : forall i, getExpr a n (putExpr (f i)) = some (f i)) :
    getArgs a n k (packFin k (fun i => putExpr (f i))) = some f := by
  induction k with
  | zero =>
    apply congrArg some
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    simp only [packFin, getArgs, h, ih (fun i => f i.succ) (fun i => h i.succ),
      Option.pure_def]
    apply congrArg some
    funext i
    cases i using Fin.cases <;> rfl

theorem expr_round (x : TypeExpr a n) : getExpr a n (putExpr x) = some x := by
  induction x with
  | param i => simp [putExpr, getExpr, i.isLt]
  | base => rfl
  | arrow _ _ ih jh => simp [putExpr, getExpr, ih, jh]
  | con c f ih => simp [putExpr, getExpr, args_round _ f ih]

structure Scheme (a : Nat -> Nat) where
  params : Nat
  body : TypeExpr a params

instance : Codec (Scheme a) where
  put s := .pair (.nat s.params) (putExpr s.body)
  get
    | .pair (.nat n) t => do return .mk n (<- getExpr a n t)
    | _ => none
  roundTrip s := by cases s; simp [expr_round]

local instance : Codec Nat where
  put := .nat
  get
    | .nat n => some n
    | _ => none
  roundTrip _ := rfl

def arity (xs : List Nat) (c : Nat) := xs[c]?.getD 0

structure Presentation where
  arities : List Nat
  constants : List (Scheme (arity arities))

def Presentation.scheme (p : Presentation) (c : Nat) : Scheme (arity p.arities) :=
  p.constants[c]?.getD (.mk 0 (.base 0))

def Presentation.signature (p : Presentation) : Logic.HigherOrder.Signature :=
  { arity := arity p.arities
    parameters := fun c => (p.scheme c).params
    constantType := fun c => (p.scheme c).body }

structure Expected where
  table : Presentation
  claim : Claim table.signature

def encode (e : Expected) : Code :=
  .pair (.nat 137) (.pair (put e.table.arities) (.pair (put e.table.constants) (put e.claim)))

def read : Code -> Option Expected
  | .pair (.nat 137) (.pair zs (.pair zt zc)) => do
    let xs <- get (X := List Nat) zs
    let cs <- get (X := List (Scheme (arity xs))) zt
    let p : Presentation := .mk xs cs
    let c <- get (X := Claim p.signature) zc
    return .mk p c
  | _ => none

theorem round (e : Expected) : read (encode e) = some e := by
  cases e with
  | mk p c => cases p; simp [read, encode, roundTrip]

instance : Codec Expected := { put := encode, get := read, roundTrip := round }

abbrev Proof (e : Expected) := Evidence e.claim

def encodeProof (e : Expected) (t : Proof e) : Code :=
  .pair (.nat 138) (.pair (encode e) (put t))

def decodeProof (e : Expected) : Code -> Option (Proof e)
  | .pair (.nat 138) (.pair c p) => if c = encode e then get p else none
  | _ => none

theorem proof_round (e : Expected) (t : Proof e) :
    decodeProof e (encodeProof e t) = some t := by simp [decodeProof, encodeProof, roundTrip]

def proofTokens (e : Expected) (t : Proof e) : List Nat :=
  Higher.Wire.emit (toRaw (encodeProof e t)) []

def submission (e : Expected) (input : List Nat) : Option (Proof e) := do
  let raw <- Higher.Wire.decode input
  let t <- decodeProof e (fromRaw raw)
  if proofTokens e t = input then some t else none

theorem submission_iff (e : Expected) (input : List Nat) (t : Proof e) :
    submission e input = some t <-> input = proofTokens e t := by
  constructor
  next =>
    intro h
    unfold submission at h
    cases d : Higher.Wire.decode input with
    | none => simp [d] at h
    | some r =>
      cases z : decodeProof e (fromRaw r) with
      | none => simp [d, z] at h
      | some u =>
        by_cases eq : proofTokens e u = input
        next =>
          simp [d, z, eq] at h
          subst t
          exact eq.symm
        next => simp [d, z, eq] at h
  next =>
    intro eq
    subst input
    have d : Higher.Wire.decode (proofTokens e t) = some (toRaw (encodeProof e t)) :=
      Higher.Wire.decode_iff.mpr rfl
    simp [submission, d, rawRoundTrip, proof_round]

def check (e : Expected) (input : List Nat) : Bool :=
  match submission e input with
  | some t => t.check
  | none => false

theorem check_iff (e : Expected) (input : List Nat) :
    check e input = true <-> exists t : Proof e, input = proofTokens e t /\ t.check = true := by
  constructor
  next =>
    intro h
    unfold check at h
    split at h
    next t eq => exact Exists.intro t (And.intro ((submission_iff e input t).mp eq) h)
    next => contradiction
  next =>
    intro h
    cases h; rename_i t ht
    rw [check, (submission_iff e input t).mpr ht.1]
    exact ht.2

theorem sound {e : Expected} {input : List Nat} (h : check e input = true) :
    Provable e.claim := by
  cases (check_iff e input).mp h; rename_i t ht
  exact t.sound ht.2

theorem coverage (e : Expected) :
    (exists input, check e input = true) <-> Provable e.claim := by
  constructor
  next => intro h; cases h; exact sound (by assumption)
  next =>
    intro h
    cases (Quantified.coverage e.claim).mpr h; rename_i ts p
    rw [checkTokens, unpack_tokens] at p
    cases (verify_iff _ _).mp p; rename_i t ht
    exact Exists.intro _ ((check_iff e _).mpr (Exists.intro t (And.intro rfl ht.2)))

def readExpected (s : String) : Except String Expected :=
  match readTokens s >>= unpack Expected with
  | some e => .ok e
  | none => .error "invalid quantified claim, signature or history"

def checkText (s : String) (e : Expected) : Bool :=
  match readTokens s with
  | some input => check e input
  | none => false

theorem textSound {s : String} {e : Expected} (h : checkText s e = true) :
    Provable e.claim := by
  unfold checkText at h
  split at h
  next => exact sound h
  next => contradiction

def writeClaim (e : Expected) := render (tokens e)
def writeProof (e : Expected) (t : Proof e) := render (proofTokens e t)

end Logic.Reasoning.Adequacy.Quantified.File
