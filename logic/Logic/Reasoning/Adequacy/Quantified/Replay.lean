import Logic.Reasoning.Adequacy.Quantified.Claims
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Complete
import Logic.Reasoning.Higher.Format

/-! Direct replay of indexed SL certificates at a fixed signature.
The expected claim and evidence have separate input streams. Re-encoding
both after decoding rejects noncanonical presentations. No claim about
provability inside R is used by this checker. -/

namespace Logic.Reasoning.Adequacy.Quantified

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness

variable {S : Logic.HigherOrder.Signature}
open Higher.Wire (Raw emit decode decode_iff)

def toRaw : Code -> Raw
  | .nat n => .num n
  | .pair x y => .pair (toRaw x) (toRaw y)

def fromRaw : Raw -> Code
  | .num n => .nat n
  | .pair x y => .pair (fromRaw x) (fromRaw y)

theorem rawRoundTrip (x : Code) : fromRaw (toRaw x) = x := by
  induction x <;> simp_all only [toRaw, fromRaw]

variable {X : Type} [Codec X]

def tokens (x : X) : List Nat := emit (toRaw (put x)) []

def unpack (X : Type) [Codec X] (input : List Nat) : Option X := do
  let raw <- decode input
  let x <- get (X := X) (fromRaw raw)
  if tokens x = input then some x else none

theorem unpack_tokens (x : X) : unpack X (tokens x) = some x := by
  have d : decode (tokens x) = some (toRaw (put x)) := decode_iff.mpr rfl
  simp [unpack, d, rawRoundTrip, roundTrip]

theorem unpack_iff {input : List Nat} {x : X} :
    unpack X input = some x <-> input = tokens x := by
  constructor
  next =>
    intro h
    unfold unpack at h
    cases d : decode input with
    | none => simp [d] at h
    | some r =>
      cases z : get (X := X) (fromRaw r) with
      | none => simp [d, z] at h
      | some a =>
        by_cases e : tokens a = input
        next =>
          simp [d, z, e] at h
          subst x; exact e.symm
        next => simp [d, z, e] at h
  next => intro e; subst input; exact unpack_tokens x

abbrev Evidence (c : Claim S) := Tree c.mode c.history c.assumptions c.goal

def Provable (c : Claim S) :=
  Binding.Quantified.Derives c.mode c.history c.assumptions c.goal

def verify (c : Claim S) (evidence : List Nat) : Bool :=
  match unpack (Evidence c) evidence with
  | none => false
  | some t => t.check

def checkTokens (S : Logic.HigherOrder.Signature) (expected evidence : List Nat) : Bool :=
  match unpack (Claim S) expected with
  | none => false
  | some c => verify c evidence

theorem verify_iff (c : Claim S) (evidence : List Nat) :
    verify c evidence = true <->
      exists t : Evidence c, evidence = tokens t /\ t.check = true := by
  constructor
  next =>
    intro h
    unfold verify at h
    split at h
    next => contradiction
    next t e => exact Exists.intro t (And.intro (unpack_iff.mp e) h)
  next =>
    intro h
    cases h; rename_i t p
    rw [verify, p.1, unpack_tokens]; exact p.2

theorem check_iff (S : Logic.HigherOrder.Signature) (expected evidence : List Nat) :
    checkTokens S expected evidence = true <->
      exists c : Claim S, expected = tokens c /\
        exists t : Evidence c, evidence = tokens t /\ t.check = true := by
  constructor
  next =>
    intro h
    unfold checkTokens at h
    split at h
    next => contradiction
    next c e => exact Exists.intro c (And.intro (unpack_iff.mp e) ((verify_iff c _).mp h))
  next =>
    intro h
    cases h; rename_i c p
    rw [checkTokens, p.1, unpack_tokens]
    exact (verify_iff c _).mpr p.2

theorem certificate_round (c : Claim S) (t : Evidence c) :
    checkTokens S (tokens c) (tokens t) = t.check := by
  simp only [checkTokens, unpack_tokens, verify]

theorem coverage (c : Claim S) :
    (exists evidence, checkTokens S (tokens c) evidence = true) <-> Provable c := by
  constructor
  next =>
    intro h
    cases h; rename_i tokens' ok
    rw [checkTokens, unpack_tokens] at ok
    cases (verify_iff c tokens').mp ok; rename_i t ht
    exact t.sound ht.2
  next =>
    intro h
    cases complete h; rename_i t p
    exact Exists.intro (tokens t) ((certificate_round c t).trans p)

end Logic.Reasoning.Adequacy.Quantified
