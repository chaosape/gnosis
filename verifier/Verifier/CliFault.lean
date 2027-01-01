import Verifier.CliArguments

/-! Stop at the first rejected symbol. Preserve earlier hits because
a display request takes precedence over an option diagnostic. -/
namespace Gnosis.Verifier.Cli

structure Fault where
  hits : List Hit
  word : Arg
  item : Symbol
  ahead : Ahead
  deriving Repr, DecidableEq

def Fault.push (k : String) (v : Option Arg) (f : Fault) : Fault :=
  {f with hits := (k,v) :: f.hits}

inductive Rejected (opts : Options) : List Arg -> List Symbol -> Fault -> Prop where
  | load {x xs f} : Rejected opts (x :: xs) (classify opts x) f -> Rejected opts (x :: xs) [] f
  | bad {x xs sym more} : policy sym.1 (look more xs) = .reject ->
      Rejected opts (x :: xs) (sym :: more) (.mk [] x sym (look more xs))
  | flag {x xs k f} : Rejected opts xs [] f ->
      Rejected opts (x :: xs) [(.flag, k)] (f.push k none)
  | cluster {x xs k y ys f} : Rejected opts (x :: xs) (y :: ys) f ->
      Rejected opts (x :: xs) ((.flag, k) :: y :: ys) (f.push k none)
  | value {x v xs k f} : Rejected opts xs [] f ->
      Rejected opts (x :: v :: xs) [(.value, k)] (f.push k (some v))

variable {opts : Options} {xs : List Arg} {ss : List Symbol} {f : Fault}

theorem Rejected.badAction (h : Rejected opts xs ss f) : policy f.item.1 f.ahead = .reject := by
  induction h with
  | bad e => exact e
  | load _ ih | flag _ ih | cluster _ ih | value _ ih => exact ih

theorem Rejected.none (h : Rejected opts xs ss f) :
    walk policy opts xs ss = none := by
  induction h with
  | bad e =>
    rw [walk.eq_def]
    simp [e]
  | load _ ih => rw [walk.eq_def]; exact ih
  | @flag x xs k f _ ih =>
    rw [walk.eq_def]
    cases xs <;> simp [look, policy, ih]
  | cluster _ ih | value _ ih => rw [walk.eq_def]; simp [look, policy, ih]

private def Valid (ss : List Symbol) :=
  ss = [(.operand,"")] \/ ss = [(.terminator,"")] \/
  forall s, List.Mem s ss -> Not (s.1 = .operand) /\ Not (s.1 = .terminator)

private theorem validSymbol (d : Option Gnosis.Language.Cli.OptionDecl) :
    Not ((symbol d).1 = .operand) /\ Not ((symbol d).1 = .terminator) := by
  cases d with
  | none => decide
  | some d => cases h : d.required <;> simp [symbol,h]

private theorem validWord (opts : Options) (x : Arg) : Valid (classify opts x) := by
  unfold classify
  split
  . exact .inr (.inl rfl)
  . refine .inr (.inr ?_)
    intro s m
    cases m with
    | head => exact validSymbol _
    | tail _ m => cases m
  . refine .inr (.inr ?_)
    intro s m
    let .intro b (.intro _ eq) := List.mem_map.mp m
    subst s
    exact validSymbol _
  . exact .inl rfl

private theorem completeFault {xs : List Arg} {ss : List Symbol} (h : walk policy opts xs ss = none) (ok : Valid ss)
    (good : xs = [] -> ss = []) : exists f, Rejected opts xs ss f := by
  cases xs with
  | nil => rw [good rfl,walk.eq_def] at h; contradiction
  | cons x xs =>
    cases ss with
    | nil =>
      rw [walk.eq_def] at h
      let .intro f e := completeFault h (validWord _ _) (by simp)
      exact .intro _ (.load e)
    | cons hd more =>
      cases hd with | mk e k =>
      rw [walk.eq_def] at h
      cases e with
      | operand | terminator =>
        rcases ok with eq | eq | other
        all_goals try cases eq
        all_goals try simp [policy] at h
        all_goals have := other _ (.head _); simp at this
      | unknown => exact .intro _ (.bad rfl)
      | flag =>
        cases more with
        | nil =>
          have step : walk policy opts xs [] = none := by
            cases xs <;> simpa [look, policy] using h
          let .intro _ e := completeFault step (.inr (.inr (by intro _ m; cases m))) (by simp)
          exact .intro _ (.flag e)
        | cons y ys =>
          have sub : Valid (y :: ys) := by
            rcases ok with eq | eq | all
            . cases eq
            . cases eq
            exact .inr (.inr (fun s m => all s (.tail _ m)))
          simp [look,policy] at h
          let .intro _ e := completeFault h sub (by simp)
          exact .intro _ (.cluster e)
      | value =>
        cases more with
        | cons => exact .intro _ (.bad rfl)
        | nil =>
          cases xs with
          | nil => exact .intro _ (.bad rfl)
          | cons =>
            simp [look,policy] at h
            let .intro _ e := completeFault h (.inr (.inr (by intro _ m; cases m))) (by simp)
            exact .intro _ (.value e)
termination_by (xs.length, if ss.isEmpty then 1 else 0, ss.length)
decreasing_by
  all_goals simp_all [classify_nonempty, Prod.lex_def] <;> omega

theorem outcomes (opts : Options) (xs : List Arg) :
    (exists r, Parsed opts xs [] r) \/ (exists f, Rejected opts xs [] f) := by
  cases h : walk policy opts xs [] with
  | some r => exact .inl (.intro r (sound h))
  | none => exact .inr (completeFault h (.inr (.inr (by intro _ m; cases m))) (by simp))

end Gnosis.Verifier.Cli
