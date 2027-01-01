import Compiler.IRValidation
import Compiler.ScalarSafety

/-! Static guarantees for data read from the file, independent of how
it was compiled. Only temporary values defined in the same segment
are available. Alloca names and result names share one namespace. -/
namespace Gnosis.Compiler.Machine.IR
open Gnosis.Language

def straight : Line -> Bool
  | .assign .. => true
  | _ => false

def Earlier (ls : List Line) (i : Nat) (ty : Ty) :=
  exists pre row more, ls = pre ++ row :: more /\ row.defines = some (i,ty) /\ more.all straight

def Tracks (ls : List Line) (ds : Defs) :=
  forall i t, List.Mem (i,t) ds -> Earlier ls i t

variable {m : Module} {fn : Proc} {pre tail : List Line} {l : Line} {ds : Defs}

theorem Tracks.step (old : Tracks pre ds) (l : Line) : Tracks (pre ++ [l]) (binding ds l) := by
  have current {i t} (hit : l.defines = some (i,t)) : Earlier (pre ++ [l]) i t :=
    .intro pre (.intro l (.intro [] (.intro rfl (.intro hit rfl))))
  have keep (line : straight l) {i t} (hit : List.Mem (i,t) ds) :
      Earlier (pre ++ [l]) i t := by
    let .intro a (.intro b (.intro c (.intro split (.intro found valid)))) := old i t hit
    refine .intro a (.intro b (.intro (c ++ [l]) (.intro ?_ (.intro found ?_))))
    . rw [split,List.append_assoc,List.cons_append]
    simp [valid,line]
  intro i t hit
  cases l with
  | assign id c =>
    cases id with
    | none => exact keep rfl hit
    | some j =>
      cases hit with
      | head => exact current rfl
      | tail _ h => exact keep rfl h
  | call =>
    cases hit with
    | head => exact current rfl
    | tail _ h => cases h
  | _ => cases hit

theorem scopeAt {api : List Signature} {closed : Bool} (ok : scopeWith api m fn ds closed (pre ++ l :: tail))
    {seen : List Line} (tracked : Tracks seen ds) :
    exists now, Tracks (seen ++ pre) now /\ compatibleWith api m fn l /\
      (l.access.all fun s => fn.layout.slots.contains s) /\
      (l.operands.all fun a => accepts now a.1 a.2) := by
  induction pre generalizing seen ds closed with
  | nil =>
    simp only [List.nil_append,scopeWith,Bool.and_eq_true] at ok
    rw [List.append_nil]
    exact .intro ds (.intro tracked (.intro ok.1.1.1.2 (.intro ok.1.1.2 ok.1.2)))
  | cons a as ih =>
    rw [List.cons_append,scopeWith] at ok
    have h := ih (Bool.and_eq_true_iff.mp ok).2 (tracked.step a)
    rw [List.append_assoc,List.singleton_append] at h
    exact h

theorem validityWith {api : List Signature} {text : String} (decoded : decodeWith api text = some m) (inside : List.Mem fn m)
    (site : fn.layout.code = pre ++ l :: tail) :
    compatibleWith api m fn l /\
    (forall s, l.access = some s -> List.Mem s fn.layout.slots) /\
    (forall n, List.Mem n l.targets -> (fn.layout.code.filterMap Line.labelId).count n = 1) /\
    forall i ty, List.Mem (ty,Atom.reg i) l.operands ->
      (names fn).count (registerName i) = 1 /\ Earlier pre i ty := by
  have good := (validatedWith decoded).2 _ inside
  simp only [validWith,Bool.and_eq_true,decide_eq_true_eq] at good
  have ordered := good.2
  rw [site] at ordered
  let .intro now (.intro seen (.intro linked (.intro slots refs))) :=
    scopeAt ordered (seen := []) (fun _ _ h => nomatch h)
  refine .intro linked (.intro ?_ (.intro ?_ ?_))
  . intro s h
    rw [h] at slots
    exact List.contains_iff_mem.mp slots
  . intro n h
    have found : List.Mem n (fn.layout.code.flatMap Line.targets) := by
      rw [site,List.flatMap_append,List.flatMap_cons]
      exact List.mem_append_right _ (List.mem_append_left _ h)
    have got := List.contains_iff_mem.mp (List.all_eq_true.mp good.1.2 n found)
    rw [good.1.1.2.count,ite_eq_left got]
  intro i ty useAt
  have hit : List.Mem (i,ty) now := List.contains_iff_mem.mp (List.all_eq_true.mp refs _ useAt)
  have prior : Earlier pre i ty := seen i ty hit
  refine .intro ?_ prior
  let .intro a (.intro row (.intro b (.intro cut (.intro defn _)))) := prior
  have step : List.Mem row fn.layout.code := by
    rw [site,cut]
    exact List.mem_append_left _ (List.mem_append_right _ (.head _))
  have value : List.Mem (i,ty) (fn.layout.code.filterMap Line.defines) :=
    List.mem_filterMap.mpr (.intro row (.intro step defn))
  have present : Membership.mem (names fn) (registerName i) :=
    List.mem_append_right _ (List.mem_map_of_mem value)
  rw [good.1.1.1.count,ite_eq_left present]

theorem validity {text : String} (decoded : decode text = some m) (inside : List.Mem fn m)
    (site : fn.layout.code = pre ++ l :: tail) :
    compatible m fn l /\
    (forall s, l.access = some s -> List.Mem s fn.layout.slots) /\
    (forall n, List.Mem n l.targets -> (fn.layout.code.filterMap Line.labelId).count n = 1) /\
    forall i ty, List.Mem (ty,Atom.reg i) l.operands ->
      (names fn).count (registerName i) = 1 /\ Earlier pre i ty :=
  validityWith decoded inside site

/-- No arithmetic instruction can fault on ordinary operands of its
declared widths. Values are bitvectors or abstract pointer identities.
The unused second operand of sign extension is the unit value. -/
theorem defined {op : Op} {a b : Word}
    (left : Scalar.Has op.args.1 a) (right : Scalar.Has op.args.2 b) :
    exists v, op.eval a b = some v /\ Scalar.Has op.result v := by
  cases op <;> cases a <;> simp [Op.args,Scalar.Has,Scalar.Fits] at left
  all_goals cases b <;> simp [Op.args,Scalar.Has,Scalar.Fits] at right
  all_goals simp [Op.eval,Op.result,Scalar.Has,Scalar.Fits]

end Gnosis.Compiler.Machine.IR
