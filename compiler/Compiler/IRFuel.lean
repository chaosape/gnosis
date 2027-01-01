import Compiler.IRExecution

/-! Increasing execution fuel can only replace timeouts. This covers
every decoded module and all possible answers to each external call. -/
namespace Gnosis.Compiler.Machine.IR

abbrev Tree := Trace Word

inductive Extends : Tree -> Tree -> Prop where
  | timeout {t} : Extends .timeout t
  | done {x} : Extends (.done x) (.done x)
  | fault : Extends .fault .fault
  | ask {s args} {k l : Word -> Tree} :
      (forall w, Extends (k w) (l w)) -> Extends (.ask s args k) (.ask s args l)

theorem Extends.refl (t : Tree) : Extends t t := by
  induction t with
  | done => exact .done
  | timeout => exact .timeout
  | fault => exact .fault
  | ask _ _ _ ih => exact .ask ih

theorem Extends.thenDo {t u : Tree} {k l : Word -> Tree}
    (h : Extends t u) (next : forall w, Extends (k w) (l w)) :
    Extends (t >>= k) (u >>= l) := by
  induction h with
  | timeout => exact .timeout
  | fault => exact .fault
  | done => exact next _
  | ask _ ih => exact .ask ih

def Later (r s : Runner) := forall x b ls, Extends (r x b ls) (s x b ls)

variable {r s : Runner}

private theorem enterLater (h : Later r s) (fn : Proc) (ws : List Word) :
    Extends (start r fn ws) (start s fn ws) := by
  unfold start
  split
  . exact .fault
  . exact h ..

private theorem jumpLater (h : Later r s) (x : Layout) (b : Blocks.Frames.Bank) (n : Nat) :
    Extends (jump x (r x b) n) (jump x (s x b) n) := by
  unfold jump
  split
  . exact .fault
  . exact h ..

private theorem storeLater (h : Later r s) (x : Layout) (b : Blocks.Frames.Bank)
    (regs : Registers) (line : Line) (ls : List Line) :
    Extends (storeResult r x b regs line ls) (storeResult s x b regs line ls) := by
  cases line <;> try exact .fault
  rw [storeResult,storeResult]
  split
  . exact .fault
  . exact (Extends.refl _).thenDo (fun _ => h ..)

private theorem invokeLater (h : Later r s) (m : Module) (name : String) (ws : List Word)
    {k l : Word -> Tree} (next : forall w, Extends (k w) (l w)) :
    Extends (dispatch m r name ws k) (dispatch m s name ws l) := by
  unfold dispatch
  split
  . exact .fault
  . exact (enterLater h ..).thenDo next

theorem segmentLater (h : Later r s) (m : Module) (x : Layout) (b : Blocks.Frames.Bank)
    (ls : List Line) (regs : Registers) :
    Extends (segment m r x b ls regs) (segment m s x b ls regs) := by
  induction ls generalizing regs with
  | nil => exact .fault
  | cons line ls ih =>
    cases line with
    | assign => rw [segment,segment]; exact (Extends.refl _).thenDo (fun _ => ih _)
    | ret => rw [segment,segment]; exact .refl _
    | label | store | parameter => exact storeLater h x b regs _ ls
    | jump => exact jumpLater h x b _
    | branch =>
      rw [segment,segment]
      refine (Extends.refl _).thenDo ?_
      intro w
      cases w <;> try exact .fault
      dsimp only
      split <;> exact jumpLater h x b _
    | call =>
      cases ls with
      | nil => exact .fault
      | cons =>
        rw [segment,segment]
        refine (Extends.refl _).thenDo (fun _ => (Extends.refl _).thenDo (fun _ => ?_))
        apply invokeLater h
        exact fun _ => storeLater h ..

theorem executeLater (m : Module) (name : String) (ws : List Word) {i j : Nat} (more : i <= j) :
    Extends (execute m name ws i) (execute m name ws j) := by
  have lift : Later (executeFrom m i) (executeFrom m j) := by
    induction i generalizing j with
    | zero => exact fun _ _ _ => .timeout
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => exact fun x b ls => segmentLater (ih (by omega)) m x b ls _
  unfold execute
  split
  . exact .fault
  . exact enterLater lift ..

end Gnosis.Compiler.Machine.IR
