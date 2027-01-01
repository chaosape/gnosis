import Compiler.ScalarFrame
import Compiler.Frames

/-! Structural guarantees about the *same text* returned by checked.
The model gives each declaration a private eight-byte slot. Its size
and placement are a witness of a possible aligned frame, independent
of how the backend places objects. -/
namespace Gnosis.Compiler.Machine.Named.Flat
open Gnosis.Language

def base (i : Nat) := 8 * i

def Located (x : Fragment) (c : Local) (i : Nat) :=
  x.locals[i]? = some c /\
  0 < size c.ty /\ base i % size c.ty = 0 /\
  base i + size c.ty <= 8 * x.locals.length /\
  8 * x.locals.length <= 2^64

structure Safe (x : Fragment) : Prop where
  closed : blocks false x.lines
  unique : x.labels.Nodup
  targets : forall line, List.Mem line x.lines -> forall n, List.Mem n line.targets ->
    x.labels.count n = 1
  distinct : Scalar.distinct x.locals
  access : forall line, List.Mem line x.lines -> forall c, line.access = some c ->
    exists i, Located x c i

variable {x : Fragment} {c d : Local} {i j : Nat}

theorem safe (ok : x.valid) : Safe x := by
  simp only [Fragment.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  let .intro (.intro (.intro (.intro (.intro (.intro ending once) jumps) names) widths) uses) fits := ok
  refine .mk ending once ?_ names ?_
  . intro line m n dest
    have mem := List.contains_iff_mem.mp (List.all_eq_true.mp jumps n
      (List.mem_flatMap.mpr (.intro line (.intro m dest))))
    rw [once.count,ite_eq_left mem]
  . intro line m c used
    have hit := List.all_eq_true.mp uses c (List.mem_filterMap.mpr (.intro line (.intro m used)))
    let .intro slot (.intro found eq) := List.any_eq_true.mp hit
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    have same : slot = c := by cases slot; cases c; simp_all only
    subst slot
    let .intro i atIndex := List.mem_iff_getElem?.mp found
    have room := (List.getElem?_eq_some_iff.mp atIndex).choose
    have width := of_decide_eq_true (List.all_eq_true.mp widths c found)
    refine .intro i (.intro atIndex (.intro width (.intro ?_ (.intro ?_ fits))))
    . generalize c.ty = ty at width |-
      cases ty <;> simp [base,size] at width |- <;> omega
    . cases c.ty <;> simp [base,size] <;> omega

theorem Safe.resolve (ok : Safe x) (a : Located x c i) (b : Located x d j) :
    (c.pointer = d.pointer <-> i = j) /\ (i = j -> c.ty = d.ty) := by
  have eq : i = j -> c = d := fun h =>
    Option.some.inj (a.1.symm.trans (by rw [h]; exact b.1))
  exact .intro (.intro (fun same => Decidable.byContradiction fun ne =>
    Scalar.apart ok.distinct a.1 b.1 ne same) (fun h => congrArg Local.pointer (eq h)))
    (fun h => congrArg Local.ty (eq h))

theorem disjoint (a : Located x c i) (b : Located x d j) (ne : Not (c.pointer = d.pointer)) :
    base i + size c.ty <= base j \/ base j + size d.ty <= base i := by
  have diff : Not (i = j) := by
    intro h
    have same : c = d := Option.some.inj (a.1.symm.trans (by rw [h]; exact b.1))
    exact ne (congrArg Local.pointer same)
  have small (ty : Ty) : size ty <= 8 := by cases ty <;> decide
  have := small c.ty
  have := small d.ty
  unfold base
  omega

theorem printed {m : Module} {ir : String} (ok : text m = .ok ir) :
    ir = moduleHeader ++ definitions m.table /\
      forall f, List.Mem f m.table -> Safe (plan f) := by
  cases out : printTable m.table with
  | error => simp [text,out,bind,Except.bind,throw] at ok; split at ok <;> contradiction
  | ok s =>
    have good : m.table.all valid = true := by
      by_cases yes : m.table.all valid = true
      . exact yes
      . simp [text,out,bind,Except.bind,throw,yes] at ok
        split at ok <;> contradiction
    have same : s = definitions m.table := by
      by_cases eq : s = definitions m.table
      . exact eq
      . simp [text,out,bind,Except.bind,throw,good,eq] at ok
        split at ok <;> contradiction
    refine .intro ?_ (fun f hit => safe (List.all_eq_true.mp good f hit))
    simp [text,out,bind,Except.bind,throw,good,same] at ok
    split at ok
    . contradiction
    . exact (IR.confirmed ok).1.symm

/-- A control target selects the instructions following its label.
The block discipline excludes falling off a label or into another. -/
def seek (id : Nat) : List Line -> Option (List Line)
  | [] => none
  | l :: ls => if l.anchor = some id then some ls else seek id ls

private theorem findBlock {n : Nat} {xs : List Line} {closed : Bool}
    (ok : blocks closed xs) (dest : Membership.mem (xs.filterMap Line.anchor) n) :
    exists l ls, seek n xs = some (l :: ls) /\ l.anchor = none := by
  induction xs generalizing closed with
  | nil => cases dest
  | cons l ls ih =>
    have rest := (Bool.and_eq_true_iff.mp ok).2
    rw [seek]
    split
    . rename_i hit
      have label : l.ends = false := by cases l <;> first | rfl | cases hit
      rw [label] at rest
      cases ls with
      | nil => contradiction
      | cons next tail =>
        refine .intro next (.intro tail (.intro rfl ?_))
        have shape := (Bool.and_eq_true_iff.mp rest).1
        cases eq : next.anchor <;> simp_all
    . rename_i miss
      apply ih rest
      let .intro row (.intro m eq) := List.mem_filterMap.mp dest
      rcases List.mem_cons.mp m with head | tail
      . subst row; contradiction
      . exact List.mem_filterMap.mpr (.intro row (.intro tail eq))

theorem Safe.jump (ok : Safe x) {line : Line} (m : List.Mem line x.lines) {n : Nat}
    (dest : List.Mem n line.targets) :
    exists l ls, seek n x.lines = some (l :: ls) /\ l.anchor = none := by
  apply findBlock ok.closed
  have hit := ok.targets line m n dest
  rw [ok.unique.count] at hit
  split at hit
  . assumption
  . contradiction

namespace Storage
open Blocks.Frames

def empty (x : Fragment) : Bank := Array.replicate x.locals.length none

structure Represents (x : Fragment) (bank : Bank) (mem : Scalar.Memory) : Prop where
  count : bank.size = x.locals.length
  slots : forall i c, x.locals[i]? = some c -> view bank i = mem c.pointer

theorem initial (x : Fragment) : Represents x (empty x) (fun _ => none) := by
  refine .mk (by simp [empty]) ?_
  intro i c hit
  have inside := (List.getElem?_eq_some_iff.mp hit).choose
  simp [view,empty,inside]

variable {bank : Bank} {mem : Scalar.Memory} {line : Line} {w : Word}

theorem load (ok : Safe x) (rep : Represents x bank mem) (m : List.Mem line x.lines)
    (access : line.access = some c) :
    exists i, Located x c i /\ i < bank.size /\ view bank i = mem c.pointer := by
  let .intro k loc := ok.access line m c access
  exact .intro k (.intro loc (.intro (by rw [rep.count]; exact
    (List.getElem?_eq_some_iff.mp loc.1).choose) (rep.slots k c loc.1)))

theorem assign (ok : Safe x) (rep : Represents x bank mem) (loc : Located x c i) (w : Word) :
    Represents x (set bank i w) (Scalar.put mem c w) := by
  have inside : i < bank.size := by rw [rep.count]; exact (List.getElem?_eq_some_iff.mp loc.1).choose
  refine .mk (by simp [Blocks.Frames.set,rep.count]) ?_
  intro j d hit
  rw [view_set w inside,store,Scalar.put]
  by_cases same : j = i
  . subst j
    have eq := Option.some.inj (hit.symm.trans loc.1)
    subst d
    simp
  . rw [ite_eq_right same,ite_eq_right (Scalar.apart ok.distinct hit loc.1 same)]
    exact rep.slots j d hit

end Storage
end Gnosis.Compiler.Machine.Named.Flat
