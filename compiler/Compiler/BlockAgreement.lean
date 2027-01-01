import Compiler.Blocks

/-! Forward simulation for every structured program, including every
choice of external answers. Block fuel counts jumps, so a structured
step can require more than one block step. -/
namespace Gnosis.Compiler.Machine

theorem Below.trans {A : Type} {a b c : Trace A} (h : Below a b) (g : Below b c) :
    Below a c := by
  induction h generalizing c with
  | timeout => exact .timeout
  | done => exact g
  | fault => exact g
  | ask _ ih => cases g with | ask next => exact .ask (fun w => ih w (next w))

theorem Below.complete {A : Type} {a b : Trace A} {cs : List Event} {v : A}
    (h : Below a b) (ok : a.follow cs = some (.done v)) :
    b.follow cs = some (.done v) := by
  induction h generalizing cs with
  | timeout => cases cs <;> simp [Trace.follow] at ok
  | fault | done => exact ok
  | ask _ ih =>
    cases cs with
    | nil => cases ok
    | cons e cs =>
      simp only [Trace.follow] at *
      split at ok
      . rename_i eq
        rw [ite_eq_left eq]
        exact ih _ ok
      . contradiction

theorem Below.plays {A : Type} {a b : Trace A} {cs rest : List Event} {v : A}
    (h : Below a b) (ok : Plays a cs v rest) : Plays b cs v rest := by
  induction ok generalizing b with
  | done => cases h; exact .done
  | ask _ ih => cases h with | ask next => exact .ask (ih (next _))

namespace Blocks

/-- The specified code occupies a contiguous range in its procedure.
The proof never assumes a branch table agrees with the source. -/
def At (bs : Table) (pc : Nat) (code : Table) : Prop :=
  exists pre post, pre.length = pc /\ bs = pre ++ (code ++ post)

variable {bs xs ys : Table} {pc : Nat} {b : Block}

theorem At.head (h : At bs pc (b :: xs)) : bs[pc]? = some b := by
  let .intro pre (.intro post (.intro len eq)) := h
  subst pc bs
  rw [List.getElem?_append_right (by omega)]
  simp

theorem At.tail (h : At bs pc (b :: xs)) : At bs (pc+1) xs := by
  let .intro pre (.intro post (.intro len eq)) := h
  exact .intro (pre ++ [b]) (.intro post (.intro (by simp [len]) (by simp [eq])))

theorem At.first (h : At bs pc (xs ++ ys)) : At bs pc xs := by
  let .intro pre (.intro post (.intro len eq)) := h
  exact .intro pre (.intro (ys ++ post) (.intro len (by simp [eq])))

theorem At.second {to : Edge} {a : Cmd} (h : At bs pc (layout pc to a ++ ys)) :
    At bs (pc + width a) ys := by
  let .intro pre (.intro post (.intro len eq)) := h
  exact .intro (pre ++ layout pc to a) (.intro post
    (.intro (by simp [len, layout_length]) (by simp [eq])))

theorem At.whole (bs : Table) : At bs 0 bs :=
  .intro [] (.intro [] (.intro rfl (by simp)))

variable {e : Term} {p : Program} {f : Nat} {m : Store}

theorem enter (h : At bs pc (b :: xs)) :
    run p (f+1) bs pc m = (b.eval m >>= transfer p (run p f) bs m) := by
  rw [run]
  simp only [h.head]

theorem single_eval (m : Store) (e : Term) (tail : Nat -> Tail)
    (q : Word -> Trace Transfer)
    (ok : forall r i v, r i = some v -> Tail.eval m r (tail i) = q v) :
    (single e tail).eval m = (eval m e >>= q) :=
  expression m _ 0 e _ q (fun r v _ val => ok r _ v val)

theorem call_eval (m : Store) (sym : Callee) (a b : Term) (dst to : Nat) :
    (call sym a b dst to).eval m =
      (eval m a >>= fun x => eval m b >>= fun y => .done (.invoke sym x y dst to)) := by
  simp only [call, Block.eval, steps_append]
  apply expression m _ 0 a _ (fun x => eval m b >>= fun y =>
    Trace.done (Transfer.invoke sym x y dst to))
  intro r x _ left
  apply expression m r _ b _ (fun y => Trace.done (Transfer.invoke sym x y dst to))
  intro s y old right
  have first := (old _ ((emit 0 a).before 0)).trans left
  simp only [Nat.zero_add] at right
  simp [Tail.eval, first, right, Trace.read]

theorem write_eval (m : Store) (e : Term) (i : Nat) (to : Edge) :
    (single e (fun src => .write i src to)).eval m =
      (eval m e >>= fun v => .done (.go to (store m i v))) :=
  by apply single_eval; intros; simp_all [Tail.eval, Trace.read]

theorem drop_eval (m : Store) (e : Term) (to : Edge) :
    (single e (fun _ => .jump to)).eval m = (eval m e >>= fun _ => .done (.go to m)) :=
  by apply single_eval; intros; rfl

theorem ret_eval (m : Store) (e : Term) :
    (single e Tail.ret).eval m = (eval m e >>= fun v => .done (.ret v)) :=
  by apply single_eval; intros; simp_all [Tail.eval, Trace.read]

theorem cond_eval (m : Store) (e : Term) (yes no : Nat) :
    (single e (fun src => .cond src yes no)).eval m =
      (eval m e >>= fun v => select v yes no m) :=
  by apply single_eval; intros; simp_all [Tail.eval]

/-- A uniform bound is enough for the proof. It is independent of
service answers and is not needed when running the evaluator. -/
def cost : Nat -> Nat
  | 0 => 0
  | n+1 => (n+2) * (cost n + 1)

private theorem double (n : Nat) : cost n + cost n + 1 <= cost (n+1) := by
  rw [cost, Nat.add_mul]
  omega

/-- The fragment may be laid out in a larger table, with a return
continuation that needs its own budget. -/
def Sim (p : Code) (f : Nat) :=
  forall {c bs pc to m g extra}, At bs pc (layout pc to c) -> cost f + extra <= g ->
    Below (Machine.run p f m c >>= resume (run (lower p) extra) bs to)
      (run (lower p) g bs pc m)

private theorem stitch (src : Trace Exit) (k : Store -> Trace Exit)
    (res : Exit -> Trace Exit) (dst : Trace Exit)
    (returns : forall v, res (.ret v) = .done (.ret v))
    (first : Below (src >>= resume (run p f) bs (some pc)) dst)
    (second : forall s, Below (k s >>= res) (run p f bs pc s)) :
    Below ((src >>= fun out => match out with
        | .ret v => Trace.done (.ret v)
        | .next s => k s) >>= res) dst := by
  rw [assoc]
  refine Below.trans ?_ first
  apply (Below.refl _).bind
  intro out
  cases out with
  | next => exact second _
  | ret v =>
    change Below (res (.ret v)) (.done (.ret v))
    rw [returns]
    exact .done

private theorem choose {a b : Unit -> Trace Exit} {yes no : Nat} {res : Exit -> Trace Exit}
    (v : Word) (pos : Below (a () >>= res) (run p f bs yes m))
    (neg : Below (b () >>= res) (run p f bs no m)) :
    Below (branch v a b >>= res)
      (select v yes no m >>= transfer p (run p f) bs m) := by
  cases v <;> try exact .fault
  simp only [branch, select]
  split
  . exact pos
  . exact neg

private theorem repeat_ok {p : Code} {to : Edge} {body after : Cmd}
    (ih : Sim p f) (site : At bs pc (layout pc to (.loop e body after)))
    (n g extra : Nat) (large : n * (cost f + 1) + extra <= g) (m : Store) :
    Below (Machine.run.repeatWhile p f e body after n m >>=
        resume (run (lower p) extra) bs to) (run (lower p) g bs pc m) := by
  simp only [layout] at site
  induction n generalizing g m with
  | zero => rw [Machine.run.repeatWhile.eq_1]; exact .timeout
  | succ n again =>
    rw [Nat.succ_mul] at large
    cases g with
    | zero => omega
    | succ g =>
      rw [Machine.run.repeatWhile.eq_2, enter site, cond_eval, assoc, assoc]
      apply (Below.refl _).bind
      intro v
      apply choose
      . refine stitch _ (Machine.run.repeatWhile p f e body after n)
          (resume (run (lower p) extra) bs to) _ (fun _ => rfl)
          (ih (extra := n * (cost f + 1) + extra) (g := g) site.tail.first (by omega)) ?_
        intro s
        exact again _ (by omega) s
      . exact ih site.tail.second (by omega)

theorem identity (t : Trace Exit) (r : Runner) (bs : Table) :
    (t >>= resume r bs none) = t := by
  change Trace.bind t _ = t
  induction t with
  | done out => cases out <;> rfl
  | ask _ _ _ ih =>
    rw [Trace.bind]
    exact congrArg _ (funext ih)
  | _ => rfl

theorem simulation (p : Code) (f : Nat) : Sim p f := by
  induction f with
  | zero =>
    intro c bs pc to m g extra site large
    rw [Machine.run]
    exact .timeout
  | succ f ih =>
    intro c bs pc to m g extra site large
    have bound := double f
    cases g with
    | zero => omega
    | succ g =>
      have big : cost f + extra <= g := by omega
      cases c <;> rw [Machine.run]
      case loop e body after =>
        apply repeat_ok ih site
        rw [cost, Nat.add_mul] at large
        omega
      case seq a b =>
        rw [layout] at site
        refine stitch _ (fun s => Machine.run p f s b) (resume (run (lower p) extra) bs to)
          _ (fun _ => rfl)
          (ih (extra := cost f + extra) (g := g+1) site.first (by omega)) ?_
        intro s
        exact ih site.second (by omega)
      all_goals simp only [layout] at site
      all_goals rw [enter site]
      case trap => exact .fault
      case set =>
        rw [write_eval, assoc, assoc]
        apply (Below.refl _).bind
        intro v
        exact ih site.tail big
      case effect =>
        rw [drop_eval, assoc, assoc]
        apply (Below.refl _).bind
        intro v
        exact ih site.tail big
      case cond =>
        rw [cond_eval, assoc, assoc]
        apply (Below.refl _).bind
        intro v
        apply choose
        . exact ih site.tail.first big
        . exact ih site.tail.second big
      case put i e =>
        rw [write_eval, assoc, assoc]
        apply (Below.refl _).bind
        intro v
        cases to
        . exact .done
        . exact run_mono _ (show extra <= g by omega) ..
      case discard =>
        rw [drop_eval, assoc, assoc]
        apply (Below.refl _).bind
        intro v
        cases to
        . exact .done
        . exact run_mono _ (show extra <= g by omega) ..
      case ret =>
        rw [ret_eval, assoc, assoc]
        exact (Below.refl _).bind (fun _ => .done)
      case invoke sym a b dst k =>
        rw [call_eval, assoc, assoc]
        apply (Below.refl _).bind
        intro x
        rw [assoc, assoc]
        apply (Below.refl _).bind
        intro y
        change Below ((_ : Trace Exit) >>= _)
          (transfer (lower p) (run (lower p) g) bs m (.invoke sym x y dst (pc+1)))
        rw [transfer, lookup_lower]
        cases found : find p sym.name with
        | none => exact .fault
        | some callee =>
          have inner := ih (m := frame (sym.args x y)) (extra := 0) (g := g)
            (At.whole (layout 0 none callee.body)) (by omega)
          rw [identity] at inner
          simp only [Option.map_some, assoc]
          apply inner.bind
          intro out
          cases out
          . exact .fault
          . exact ih site.tail big

def fragment (p : Code) (f : Nat) (m : Store) (c : Cmd) :=
  run (lower p) f (layout 0 none c) 0 m

theorem statement (p : Code) (m : Store) (c : Cmd) {f g : Nat} (large : cost f <= g) :
    Below (Machine.run p f m c) (fragment p g m c) := by
  have h := simulation p f (m := m) (extra := 0) (g := g)
    (At.whole (layout 0 none c)) (by omega)
  rw [identity] at h
  exact h

/-- Simulate the complete entry trace, with arbitrary argument words.
A timeout may resolve with extra fuel. No observation before it changes. -/
theorem execution (p : Code) (args : List Word) {f g : Nat} (large : cost f <= g) :
    Below (Machine.execute p args f) (execute (lower p) args g) := by
  unfold execute Machine.execute
  change Below _ (match lookup (lower p) p.entry with
    | none => .fault
    | some bs => run (lower p) g bs 0 (frame args) >>= fun out =>
      match out with | .next _ => .fault | .ret v => .done v)
  rw [lookup_lower]
  cases find p p.entry with
  | none => exact .fault
  | some fn =>
    exact (statement p (frame args) fn.body large).bind (fun _ => .refl _)

end Blocks
end Gnosis.Compiler.Machine
