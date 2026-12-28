import Logic.Reasoning.Higher.References

/-! R certificate tokens. Zero introduces a pair and n+1 encodes the
leaf n. Decode both input streams independently and require exact
consumption. Text accepts one space between canonical decimal tokens
and one optional final newline. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

namespace Wire
open Raw

def emit : Raw -> List Nat -> List Nat
  | num n, rest => (n+1) :: rest
  | pair l r, rest => 0 :: emit l (emit r rest)

def parse : Nat -> List Nat -> Option (Prod Raw (List Nat))
  | 0, _ | _, [] => none
  | _+1, (n+1) :: rest => some (num n, rest)
  | fuel+1, 0 :: rest => do
    let (l, more) <- parse fuel rest
    let (r, tail) <- parse fuel more
    return (pair l r, tail)

theorem length_emit (r : Raw) (rest : List Nat) :
    (emit r rest).length = (emit r []).length + rest.length := by
  induction r generalizing rest with
  | num => simp [emit, Nat.add_comm]
  | pair l r ih jh =>
    rw [emit, emit, List.length_cons, List.length_cons, ih, ih (emit r []), jh]
    omega

theorem parse_emit (r : Raw) (rest : List Nat) (fuel : Nat)
    (enough : (emit r []).length <= fuel) :
    parse fuel (emit r rest) = some (r, rest) := by
  induction r generalizing rest fuel with
  | num =>
    cases fuel with
    | zero => simp [emit] at enough
    | succ => rfl
  | pair l r ih jh =>
    rw [emit, List.length_cons, length_emit] at enough
    cases fuel with
    | zero => omega
    | succ n =>
      have le : (emit l []).length <= n := by omega
      have re : (emit r []).length <= n := by omega
      simp [emit, parse, ih _ n le, jh _ n re]

theorem parse_prefix {fuel : Nat} {tokens rest : List Nat} {r : Raw}
    (h : parse fuel tokens = some (r, rest)) : emit r rest = tokens := by
  induction fuel generalizing tokens rest r with
  | zero => contradiction
  | succ n ih =>
    cases tokens with
    | nil => contradiction
    | cons x xs =>
      cases x with
      | succ => simp [parse] at h; cases h.1; cases h.2; rfl
      | zero =>
        cases l : parse n xs with
        | none => simp [parse, l] at h
        | some first =>
          cases first with
          | mk a more =>
            cases k : parse n more with
            | none => simp [parse, l, k] at h
            | some last =>
              cases last with
              | mk b tail =>
                simp [parse, l, k] at h
                cases h.1; cases h.2
                rw [emit, ih k, ih l]

def decode (tokens : List Nat) : Option Raw :=
  match parse tokens.length tokens with
  | some (r, []) => some r
  | _ => none

theorem decode_iff {tokens : List Nat} {r : Raw} :
    decode tokens = some r <-> tokens = emit r [] := by
  constructor
  next =>
    unfold decode
    split
    next _ h =>
      intro eq
      cases eq
      exact (parse_prefix h).symm
    next => intro h; contradiction
  next => intro h; subst tokens; simp [decode, parse_emit]

def checkTokens (expected evidence : List Nat) : Bool :=
  match decode expected >>= getClaim, decode evidence with
  | some c, some r => verify c r
  | _, _ => false

theorem checkTokens_sound {expected evidence : List Nat}
    (ok : checkTokens expected evidence = true) :
    exists c, (decode expected >>= getClaim) = some c /\ c.provable := by
  unfold checkTokens at ok
  split at ok
  next c r h _ => exact Exists.intro c (And.intro h (verify_sound ok))
  next => contradiction

theorem checkTokens_iff (c : Claim) :
    (exists evidence, checkTokens (emit c.encode []) evidence = true) <-> c.provable := by
  have hc : (decode (emit c.encode []) >>= getClaim) = some c := by
    rw [decode_iff.mpr rfl]
    exact get_claim c
  constructor
  next =>
    intro h
    cases h; rename_i tokens ok
    cases checkTokens_sound ok; rename_i other ho
    rw [hc] at ho
    cases ho.1
    exact ho.2
  next =>
    intro h
    cases (verify_iff c).mpr h; rename_i r accepted
    refine Exists.intro (emit r []) ?_
    rw [checkTokens, hc, decode_iff.mpr rfl]
    exact accepted

def render (tokens : List Nat) : String := String.intercalate " " (tokens.map toString)

def readTokens (text : String) : Option (List Nat) := do
  let tokens <- (text.splitOn "\n").head?.bind (fun line =>
    (line.splitOn " ").mapM String.toNat?)
  if text = render tokens \/ text = render tokens ++ "\n" then some tokens else none

def readExpected (text : String) : Except String Claim :=
  match readTokens text >>= decode >>= getClaim with
  | some c => .ok c
  | none => .error "malformed R claim"

def checkText (text : String) (c : Claim) : Bool :=
  match readTokens text >>= decode with
  | some r => verify c r
  | none => false

theorem checkText_sound {text : String} {c : Claim} (ok : checkText text c = true) :
    c.provable := by
  unfold checkText at ok
  split at ok
  next => exact verify_sound ok
  next => contradiction

theorem checkText_valid {text : String} {c : Claim} (ok : checkText text c = true)
    (M : Model K) (w : World M) (e : Subst c.scope K)
    (h : Satisfies M w e c.assumptions) : Forces M w e c.goal :=
  Derives.soundness (checkText_sound ok) M w e h

end Wire
end Logic.Reasoning.Higher
