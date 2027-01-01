import Runtime.Transfer
import Verifier.ChainRegistry

/-! Finite syscall histories. An interrupted call does not finish a
buffer command. The next attempt must use exactly the same request.
No bound or fairness condition on the environment is assumed. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Attempts
open Gnosis.Runtime.Transfer
open Gnosis.Language

theorem source : (include_str "../../runtime/platforms/posix/transfer.h") =
    Runtime.Transfer.source := by decide +kernel

theorem retry_iff (n : Int64) (flag : Bool) :
    retry n flag = true <-> n < 0 /\ flag = true := by
  simp [retry,tests,Test.eval]

def request : Command -> Option Request
  | .read fd i n _ _ => some (.mk .read fd i 0 n)
  | .write fd i off n _ => some (.mk .write fd i off n)
  | _ => none

structure Attempt where
  cmd : Command
  eintr : Bool

def repeatCall (a : Attempt) : Bool :=
  match a.cmd with
  | .read _ _ _ _ r | .write _ _ _ _ r => retry r a.eintr
  | _ => false

def cleanInterrupt (a : Attempt) : Bool :=
  match a.cmd with
  | .read _ _ _ [] r | .write _ _ _ _ r => r == -1
  | _ => false

def run (limit : Nat) (s : Linked.State) (pending : Option Request) :
    List Attempt -> Option (Prod Calls Linked.State)
  | [] => if pending.isNone then some ([],s) else none
  | a :: xs =>
    if pending.isSome && pending != request a.cmd then none
    else if repeatCall a then
      if cleanInterrupt a then run limit s (request a.cmd) xs else none
    else do
      let (e,mid) <- Linked.step limit s a.cmd
      let (cs,out) <- run limit mid none xs
      return (e::cs,out)

def completed : List Attempt -> List Command
  | [] => []
  | a :: xs => if repeatCall a then completed xs else a.cmd :: completed xs

variable {limit : Nat} {s t : Linked.State} {pending : Option Request}
  {cs : Calls} {xs : List Attempt}

theorem unchanged (a : Attempt) (p : pending = none \/ pending = request a.cmd)
    (again : repeatCall a) (ok : cleanInterrupt a) :
    run limit s pending (a :: xs) = run limit s (request a.cmd) xs := by
  rw [run]
  rcases p with rfl | rfl <;> simp [again,ok]

theorem mismatch (a : Attempt) (req : Request) (wrong : some req = request a.cmd -> False) :
    run limit s (some req) (a :: xs) = none := by
  rw [run]
  simp
  exact fun h => (wrong h).elim

theorem erasure (ok : run limit s pending xs = some (cs,t)) :
    Linked.run limit s (completed xs) = some (cs,t) := by
  induction xs generalizing s pending cs t with
  | nil =>
    rw [run] at ok
    split at ok
    . exact ok
    . contradiction
  | cons a xs ih =>
    rw [run] at ok
    split at ok
    . contradiction
    split at ok
    . rename_i again
      rw [completed,ite_eq_left again]
      split at ok
      . exact ih ok
      . contradiction
    . rename_i done
      rw [completed,ite_eq_right done,Linked.run]
      cases h : Linked.step limit s a.cmd with
      | none => simp [h] at ok
      | some pair =>
        let .mk e mid := pair
        cases h' : run limit mid none xs with
        | none => simp [h,h'] at ok
        | some pair =>
          let .mk events out := pair
          have result := ih (t := out) h'
          simpa [h,h',result] using ok

theorem refinement (exec : run limit {} none xs = some (cs,t)) :
    exists dev, Symbolic.Resource.Transfer limit cs dev /\ t.history = dev.history /\
      Represents (Linked.abstractState t) dev :=
  Linked.refinement (erasure exec)

def wait : Command -> List Attempt
  | .read fd i n _ _ => [.mk (.read fd i n [] (-1)) true]
  | .write fd i off n _ => [.mk (.write fd i off n (-1)) true]
  | _ => []

def bundle : Nat -> Command -> List Attempt
  | 0,c => [.mk c false]
  | k+1,c => wait c ++ bundle k c

theorem expansion (k : Nat) (c : Command) (p : pending = none \/ pending = request c) :
    run limit s pending (bundle k c ++ xs) =
      (do let (e,mid) <- Linked.step limit s c
          let (cs,out) <- run limit mid none xs
          pure (e :: cs,out)) := by
  induction k generalizing pending with
  | zero =>
    have done : repeatCall (.mk c false) = false := by
      cases c <;> simp [repeatCall,retry,tests,Test.eval]
    rw [bundle,List.singleton_append,run]
    rcases p with rfl | rfl <;> simp [done]
  | succ k ih =>
    rw [bundle,List.append_assoc]
    cases c
    case read fd i n bs r =>
      rw [wait,List.singleton_append,unchanged _ p rfl rfl]
      exact ih (.inr rfl)
    case write fd i off n r =>
      rw [wait,List.singleton_append,unchanged _ p rfl rfl]
      exact ih (.inr rfl)
    all_goals exact ih p

def expand (delay : Nat -> Nat) (i : Nat) : List Command -> List Attempt
  | [] => []
  | c :: cmds => bundle (delay i) c ++ expand delay (i+1) cmds

/-- Each transfer may be interrupted a different finite number of times.
Both acceptance and rejection are unchanged. -/
theorem insertion (delay : Nat -> Nat) (i : Nat) (cmds : List Command) :
    run limit s none (expand delay i cmds) = Linked.run limit s cmds := by
  induction cmds generalizing s i with
  | nil => rfl
  | cons c cmds ih =>
    rw [expand,expansion _ _ (.inl rfl),Linked.run]
    simp only [ih]

end Gnosis.Verifier.Stream.WindowAdapter.Attempts
