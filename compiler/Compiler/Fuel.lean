import Compiler.Replay

/-! Fuel only truncates observations. Even an insufficient budget cannot
change a request, fault in place of a return, or fabricate an exit word. -/
namespace Gnosis.Compiler.Machine

inductive Below {A : Type} : Trace A -> Trace A -> Prop where
  | timeout {t} : Below .timeout t
  | done {x} : Below (.done x) (.done x)
  | fault : Below .fault .fault
  | ask {sym args k l} : (forall w, Below (k w) (l w)) ->
      Below (.ask sym args k) (.ask sym args l)

variable {A B : Type} {t u : Trace A}

theorem Below.refl (t : Trace A) : Below t t := by
  induction t with
  | timeout => exact .timeout
  | fault => exact .fault
  | done => exact .done
  | ask _ _ _ ih => exact .ask ih

theorem Below.bind {k l : A -> Trace B} (h : Below t u) (next : forall x, Below (k x) (l x)) :
    Below (t >>= k) (u >>= l) := by
  change Below (Trace.bind t k) (Trace.bind u l)
  induction h with
  | timeout => exact .timeout
  | fault => exact .fault
  | done => exact next _
  | ask _ ih =>
    rw [Trace.bind, Trace.bind]
    exact .ask ih

private theorem choice {a b c d : Unit -> Trace Exit} (v : Word)
    (yes : Below (a ()) (c ())) (no : Below (b ()) (d ())) :
    Below (branch v a b) (branch v c d) := by
  cases v <;> try exact .fault
  simp only [branch]
  split <;> assumption

theorem run_mono (p : Code) {f g : Nat} (le : f <= g) (m : Store) (c : Cmd) :
    Below (run p f m c) (run p g m c) := by
  induction f generalizing g m c with
  | zero => rw [run]; exact .timeout
  | succ f ih =>
    cases g with
    | zero => contradiction
    | succ g =>
      have step := ih (Nat.le_of_succ_le_succ le)
      cases c <;> rw [run, run]
      case set => exact (Below.refl _).bind (fun _ => step ..)
      case effect => exact (Below.refl _).bind (fun _ => step ..)
      case cond => exact (Below.refl _).bind (fun _ => choice _ (step ..) (step ..))
      case seq =>
        apply (step ..).bind
        intro out
        cases out
        . exact step ..
        . exact .done
      case invoke =>
        apply (Below.refl _).bind
        intro x
        apply (Below.refl _).bind
        intro y
        split
        . exact .fault
        . apply (step ..).bind
          intro out
          cases out
          . exact .fault
          . exact step ..
      case loop test body after =>
        have loop (n k : Nat) (h : n <= k) (st : Store) :
            Below (run.repeatWhile p f test body after n st)
              (run.repeatWhile p g test body after k st) := by
          induction n generalizing k st with
          | zero => rw [run.repeatWhile.eq_1]; exact .timeout
          | succ n smaller =>
            cases k with
            | zero => contradiction
            | succ k =>
              rw [run.repeatWhile.eq_2, run.repeatWhile.eq_2]
              apply (Below.refl _).bind
              intro v
              apply choice
              . apply (step ..).bind
                intro out
                cases out
                . exact smaller k (Nat.le_of_succ_le_succ h) _
                . exact .done
              . exact step ..
        exact loop f g (Nat.le_of_succ_le_succ le) m
      all_goals exact .refl _

theorem execute_mono (p : Code) (args : List Word) {f g : Nat} (le : f <= g) :
    Below (execute p args f) (execute p args g) := by
  unfold execute
  split
  . exact .fault
  . exact (run_mono p le ..).bind (fun _ => .refl _)

inductive Fits {A : Type} : Trace A -> List Event -> A -> Prop where
  | timeout {cs v} : Fits .timeout cs v
  | done {v} : Fits (.done v) [] v
  | ask {sym args k w cs v} : Fits (k w) cs v ->
      Fits (.ask sym args k) (.mk sym args w :: cs) v

theorem Below.fits {cs : List Event} {v : A} (h : Below t u)
    (full : u.follow cs = some (.done v)) : Fits t cs v := by
  induction h generalizing cs with
  | timeout => exact .timeout
  | fault => cases cs <;> simp [Trace.follow] at full
  | done =>
    cases cs <;> simp [Trace.follow] at full
    subst v; exact .done
  | ask _ ih =>
    cases cs with
    | nil => cases full
    | cons e cs =>
      cases e with
      | mk s args w =>
        simp [Trace.follow] at full
        rw [<- full.1.1, <- full.1.2]
        exact .ask (ih w full.2)

end Gnosis.Compiler.Machine
