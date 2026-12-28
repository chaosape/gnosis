import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessCode

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
/- A base-four program pushes zero, adds a binary digit, or pairs the
   top two keys. Reading one program takes logarithmically many steps
   in its number. Ill-formed programs may yield duplicate keys. -/
def instruction : Nat -> List Code -> List Code
  | 0, xs => .nat 0 :: xs
  | 1, .nat n :: xs => .nat (2 * n) :: xs
  | 2, .nat n :: xs => .nat (2 * n + 1) :: xs
  | 3, y :: x :: xs => .pair x y :: xs
  | _, xs => xs

def run : Nat -> List Code -> List Code
  | 0, xs => xs
  | n+1, xs => run (n / 4) (instruction (n % 4) xs)
termination_by n _ => n
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

theorem runStep (k i : Nat) (hi : i < 4) (xs : List Code) :
    run (4*k+i+1) xs = run k (instruction i xs) := by
  rw [run, show (4*k+i) / 4 = k by omega, show (4*k+i) % 4 = i by omega]

def emitNat : Nat -> Nat -> Nat
  | 0, k => 4*k+1
  | n+1, k => emitNat ((n+1) / 2) (4*k+(1+(n+1)%2)+1)
termination_by n _ => n
decreasing_by omega

theorem runNat (n k : Nat) (xs : List Code) :
    run (emitNat n k) xs = run k (.nat n :: xs) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero => rw [emitNat]; exact runStep k 0 (by decide) xs
    | succ n =>
      rw [emitNat, ih _ (by omega), runStep _ _ (by omega)]
      rcases (show (n+1)%2 = 0 \/ (n+1)%2 = 1 by omega) with e | e <;>
        rw [e] <;> simp only [instruction, Nat.reduceAdd] <;> congr 3 <;> omega

def emit : Code -> Nat -> Nat
  | .nat n, k => emitNat n k
  | .pair x y, k => emit x (emit y (4*k+3+1))

theorem runEmit (c : Code) (k : Nat) (xs : List Code) :
    run (emit c k) xs = run k (c :: xs) := by
  induction c generalizing k xs with
  | nat n => exact runNat n k xs
  | pair x y ih jh =>
    rw [emit, ih, jh, runStep _ _ (by decide)]
    rfl

def enumerate (n : Nat) : Code := (run n []).headD (.nat 0)

theorem enumerateEmit (c : Code) : enumerate (emit c 0) = c := by
  rw [enumerate, runEmit, run]
  rfl

/-- An existence proof bounds the search in Prop. No witness is extracted
    from that proof. Runtime data come only from the successful trial. -/
def Miss {X : Type} (trial : Nat -> Option X) (next n : Nat) : Prop :=
  trial n = none /\ next = n + 1

theorem reaches {X : Type} (trial : Nat -> Option X) (n : Nat) {x : X}
    (success : trial n = some x) : Acc (Miss trial) 0 := by
  suffices forall j i, n = i + j -> Acc (Miss trial) i from this n 0 (by omega)
  intro j
  induction j with
  | zero =>
    intro i e
    apply Acc.intro
    intro _ step
    rw [e, Nat.add_zero, step.1] at success
    contradiction
  | succ j ih =>
    intro i e
    apply Acc.intro
    intro k step
    rw [step.2]
    exact ih (i+1) (by omega)

/-- Run a finite fast step alongside each trial, retaining its state.
    The fast path needs no termination hypothesis beyond a single step. -/
def seek {X Y : Type} (trial : Nat -> Option X) (fast : Y -> Sum X Y)
    (n : Nat) (proof : Acc (Miss trial) n) : Y -> X :=
  Acc.recOn' (motive := fun _ _ => Y -> X) proof fun i _ recur state =>
    match fast state with
    | .inl result => result
    | .inr next =>
      match h : trial i with
      | some x => x
      | none => recur (i+1) (.intro h rfl) next

/-- Finite replay gives an independent specification of the exact order
    of the two computations. Each round tries the fast step first. -/
def replay {X Y : Type} (trial : Nat -> Option X) (fast : Y -> Sum X Y) :
    Nat -> Nat -> Y -> Option X
  | 0, _, _ => none
  | fuel+1, n, state =>
    match fast state with
    | .inl result => some result
    | .inr next =>
      match trial n with
      | some x => some x
      | none => replay trial fast fuel (n+1) next

theorem seekEquation {X Y : Type} (trial : Nat -> Option X) (fast : Y -> Sum X Y)
    (n : Nat) (proof : Acc (Miss trial) n) (state : Y) :
    seek trial fast n proof state =
      match fast state with
      | .inl result => result
      | .inr next =>
        match h : trial n with
        | some x => x
        | none => seek trial fast (n+1) (proof.inv (.intro h rfl)) next := by
  rw [seek, Acc.recOn', Acc.rec'_eq]
  rfl

theorem seekAgreement {X Y : Type} (trial : Nat -> Option X) (fast : Y -> Sum X Y)
    (n : Nat) (proof : Acc (Miss trial) n) (state : Y) :
    Exists fun fuel => replay trial fast fuel n state = some (seek trial fast n proof state) := by
  induction proof generalizing state with
  | intro i children ih =>
    rw [seekEquation]
    cases step : fast state with
    | inl result => exact .intro 1 (by simp [replay, step])
    | inr next =>
      dsimp only
      split
      . rename_i x e
        exact .intro 1 (by simp [replay, step, e])
      . rename_i e
        let .intro fuel done := ih (i+1) (.intro e rfl) next
        exact .intro (fuel+1) (by simpa only [replay, step, e] using done)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
