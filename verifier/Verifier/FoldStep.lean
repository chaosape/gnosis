import Verifier.StreamFold

/-! One iteration of the operand loop. A visit fixes the path, input and
service replies. The edge proof relates its symbolic record to the actual
loop body and the state handed to the next iteration. -/
namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language
open Symbolic (Term World Keys Every Replies Charge)
open Gnosis.Verifier.Cli (Arg)

def casesFor (tag : InputKind) : List Branch :=
  match tag with
  | .finish => [(.mk .finish false false false)]
  | .stdin => [(.mk .stdin false false false),(.mk .stdin false true false)]
  | t => [(.mk t true false false),(.mk t false false false),(.mk t false true false),
          (.mk t false false true),(.mk t false true true)]

def tags := [InputKind.stdin,.path,.leading,.finish]

def variants := tags.flatMap casesFor

def legal (b : Branch) := List.Mem b (casesFor b.kind)
theorem variant {b : Branch} (ok : legal b) : List.Mem b variants := by
  exact List.mem_flatMap.mpr (.intro b.kind (.intro (by cases b.kind <;> simp [tags]) ok))

def useFD (b : Branch) (d : Int32) := if file b then d else 0

structure Visit (k : Policy) where
  output : Replies
  labelErrors : Replies
  arg : Arg
  clean : Not (List.Mem 0 arg)
  b : Branch
  allowed : legal b
  desc : Int32
  owned : 3 <= desc
  input : List UInt8
  cs : Calls
  small : input.length < 2^63
  run : Reads ({k.channel with fd := useFD b desc} : Channel).input cs input b.failed

def probeValue (x : Arg) : Int64 :=
  match x with
  | 45 :: b :: _ => Int64.ofNat b.toNat
  | _ => Echo.current x

def label (f : Format) : Echo.Layout :=
  .mk "i" "s" "p" "b" f.out f.space (by decide)

def replies {k : Policy} (v : Visit k) : Replies :=
  fun i => if i = 1 && v.b.kind != .finish then Echo.failed v.labelErrors 0 v.arg else v.output i

def bad {k : Policy} (active : Keys) (v : Visit k) :=
  Symbolic.failed (width k.print active v.b) (replies v)

def stop {k : Policy} (active : Keys) (v : Visit k) := abort v.b (bad active v)

abbrev emit {k : Policy} (pos : Int32) (v : Visit k) :=
  Echo.calls (label k.print) pos v.arg (v.output 2) v.labelErrors

variable {k : Policy} {s : Spec} {a : Strategy} {rows : Table} {p : Program}
  {inv : Invariant} {body : Stmt} {active : Keys} {many : Bool}

def world (s : Spec) (st : State) (v : Visit k) (base : EvalEnv := {}) (rest : Calls := []) : World :=
  {resultWorld s v.input v.cs with
    base, prior := st.sums, suffix := rest, probe := probeValue v.arg,
    params := fun key => if key = "cursor" then st.cursor else
      if key = "length" then Int32.ofNat st.remaining else v.desc,
    replies := replies v, extra := fun _ => emit st.cursor v}

def record (s : Spec) (active : Keys) (st : State) (v : Visit k) :=
  Symbolic.calls (world s st v) (events k active v.b (bad active v))

def advance (s : Spec) (active : Keys) (many : Bool) (st : State) (v : Visit k) : State :=
  if v.b.kind == .finish then {st with more := false, error := st.error || stop active v}
  else .mk (st.cursor + 1) (st.remaining - 1) ((decide (1 < st.remaining) || many) && !stop active v)
    (st.error || error v.b || stop active v) (fun x => if scan v.b then st.sums x + (resultWorld s v.input v.cs).longs x else st.sums x)

def Ready (st : State) (b : Branch) :=
  1 <= st.cursor /\ st.remaining < 2^31 /\ st.more = true /\
  (if b.kind == .finish then st.remaining = 0 else 0 < st.remaining)

def EdgeRun (s : Spec) (k : Policy) (active : Keys) (many : Bool) (st : State) (cs : Calls) (u : State) :=
  exists v : Visit k, Ready st v.b /\ cs = record s active st v /\ u = advance s active many st v

def EveryEdge (p : Program) (inv : Invariant) (s : Spec) (a : Strategy) (k : Policy)
    (body : Stmt) (active : Keys) (many : Bool) :=
  Every [false,true] fun more =>
  Every [false,true] fun prev =>
  Every variants fun b => Every [false,true] (Edge p inv s a k body active many more prev b)

def checkEdges (p : Program) (inv : Invariant) (s : Spec) (a : Strategy) (k : Policy)
    (body : Stmt) (active : Keys) (many : Bool) :
    Except String (PLift (EveryEdge p inv s a k body active many)) :=
  Symbolic.checkAll (fun more => Symbolic.checkAll (fun prev =>
    Symbolic.checkAll (fun b => Symbolic.checkAll (fun failed =>
      (Symbolic.change p (plan inv s a k active b failed) body (cells inv k active many (before b more prev))
        (cells inv k active many (after b many more prev failed)) (events k active b failed)).mapError
          (fun m => s!"iteration {active} many={many} more={more} prior error={prev} {repr b}: {m}")) [false,true])
      variants) [false,true]) [false,true]

private theorem sameOffers {x y : Echo.Layout} (eq : x.out = y.out) (i : Int32) (bs : Arg) (n : Nat) (fail : Replies) :
    Echo.offers x i fail n bs = Echo.offers y i fail n bs := by
  induction bs generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [Echo.offers, Echo.put, eq, ih]

theorem chargeVal (n : Nat) (w : World) (a : Charge) :
    (chargeTerm n (Symbolic.failed n w.replies) a).val w = .i32 (a.value w.replies) := by
  cases a <;> simp only [chargeTerm,Term.val,Symbolic.restrict_actual] <;> try rfl
  change Value.i32 0 = Value.i32 (-Int32.ofNat 0)
  decide

private theorem valid (safe : s.names.safe) (steps : validates s a rows = true)
    (labelOK : inv.echo.out = k.print.out /\ inv.echo.gap = k.print.space)
    (v : Visit k) (st : State) (base : EvalEnv) (rest : Calls) (pos : 1 <= st.cursor) :
    (plan inv s a k active v.b (bad active v)).Valid p (world s st v base rest) := by
  let w := world s st v base rest
  have descriptor : (fd v.b).val w = .i32 (useFD v.b v.desc) := by
    simp [fd, useFD]
    split
    . simp [Term.val, Symbolic.parameter, w, world, v.owned]
    rfl
  refine .intro ?_ ?_
  . intro tail suffix pre
    apply block_valid safe steps v.run v.small base w.ints w.params st.sums w.extra rest w.probe w.replies tail suffix
    intro r m
    cases m with
    | head =>
      change tail.lookup? "input" = some (.i32 (useFD v.b v.desc))
      rw [<- descriptor]
      exact pre _ (.head _)
    | tail _ m =>
      cases m with
      | head => exact pre _ (.tail _ (.head _))
      | tail _ m =>
        cases m with
        | head => exact pre _ (.tail _ (.tail _ (.head _)))
        | tail _ m => cases m
  intro i b h
  have cur : cursor.val w = .i32 st.cursor := by simp [cursor,Term.val,w,world,Symbolic.parameter,pos]
  let n := width k.print active v.b
  let input := charges (n - 3)
  let value := input.value (replies v)
  have run := Echo.valid (p := p) inv.echo cursor w cur v.arg v.clean value (v.output 2) v.labelErrors
  have same : Echo.calls inv.echo st.cursor v.arg (v.output 2) v.labelErrors =
      emit st.cursor v := by
    unfold emit Echo.calls
    rw [sameOffers (y := label k.print) labelOK.1]
    simp [Echo.put, label, labelOK.1, labelOK.2]
  rw [same] at run
  by_cases final : v.b.kind = .finish
  . simp [plan,final] at h
  cases i <;> simp [plan,final] at h
  subst b
  intro tail suffix pre
  have real := run tail suffix pre
  have a := chargeVal n w input
  have z : (Term.charge n (bad active v) (.set (.add input (.bit 2)) 1)).val w =
      .i32 (Echo.status (value + Echo.reply (v.output 2)) (Echo.failed v.labelErrors 0 v.arg)) := by
    simp only [Term.val, show w.replies = replies v from rfl, bad, n,
      Symbolic.restrict_actual, Charge.set_eq, Charge.sum, Charge.bit_eq]
    simp [replies, Echo.status, Echo.reply, value, final]
  simp only [echoBlock,Symbolic.extend,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  simp only [bad,n,input,show w.replies = replies v from rfl] at a z
  unfold w at a z
  unfold bad
  rw [a,z]
  exact real

private theorem ltLength (n : Nat) (bounded : n < 2^31) (gt : 1 < n) :
    2 <= Int32.ofNat n := by
  rw [Int32.le_iff_toInt_le, Int32.toInt_ofNat_of_lt bounded]
  have two : (2 : Int32).toInt = 2 := rfl
  omega

theorem countEq (n : Nat) (bounded : n < 2^31) (pos : 0 < n) (w : World)
    (eq : w.params "length" = Int32.ofNat n) :
    (count (decide (1 < n))).val w = .i32 (Int32.ofNat n) := by
  by_cases gt : 1 < n
  . simp [count, Term.val, Symbolic.parameter, eq, gt, ltLength n bounded gt]
  rw [show n = 1 by omega]
  rfl

private theorem subLength (n : Nat) (pos : 0 < n) : Int32.ofNat (n-1) = Int32.ofNat n - 1 := by
  cases n with
  | zero => contradiction
  | succ n => simp [Int32.ofNat_add]

private theorem sameCalls (s : Spec) (st : State) (v : Visit k) (base : EvalEnv) (rest : Calls)
    (t : Symbolic.Trace) (ok : Not (List.Mem .suffix t)) :
    Symbolic.calls (world s st v base rest) t = Symbolic.calls (world s st v) t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have h := ih (fun m => ok (.tail _ m))
    cases e with
    | suffix => exact False.elim (ok (.head _))
    | block | part | reuse => rw [Symbolic.calls, Symbolic.calls, h] <;> rfl
    | call op args val =>
      have same (x : Term) : x.val (world s st v base rest) = x.val (world s st v) := by
        cases x <;> rfl
      rw [Symbolic.calls, Symbolic.calls, h, same, List.map_congr_left (fun x _ => same x)]

theorem noSuffix (k : Policy) (active : Keys) (b : Branch) (failed : Bool) :
    Not (List.Mem .suffix (events k active b failed)) := by
  have clean (n i : Nat) (xs : List Offer) :
      Not (Membership.mem (offers k.print.out n failed i xs) Symbolic.Event.suffix) := by
    induction xs with
    | nil => simp [offers]
    | cons x xs ih => cases x <;> simp [offers,offer,ih]
  have out : Not (Membership.mem (display k.print active b failed) Symbolic.Event.suffix) := by
    unfold display
    split
    . simp
    cases failed <;> cases h : (b.kind == InputKind.finish) <;>
      simp [clean, offer, report, call]
  have a : Not (Membership.mem (probes b) Symbolic.Event.suffix) := by
    unfold probes
    split <;> simp [probe]
  have c : Not (Membership.mem (process b) Symbolic.Event.suffix) := by
    unfold process
    repeat' first | split | simp [report, call]
  have d : Not (Membership.mem (acquire b) Symbolic.Event.suffix) := by
    unfold acquire
    split <;> simp
  change Not (Membership.mem (events k active b failed) Symbolic.Event.suffix)
  simp [events, a,c,d,out]

theorem boolean (b : Bool) : Membership.mem [false,true] b := by cases b <;> simp

theorem edgeRun (safe : s.names.safe) (steps : validates s a rows = true)
    (labelOK : inv.echo.out = k.print.out /\ inv.echo.gap = k.print.space)
    (edges : EveryEdge p inv s a k body active many) (base : EvalEnv)
    {st u : State} {cs : Calls} (edge : EdgeRun s k active many st cs u) (rest : Calls) :
    Runs p body (store inv k active many base st) (cs ++ rest)
      (.continued (store inv k active many base u)) rest := by
  let .intro v (.intro ready (.intro script stop)) := edge
  subst cs u
  let m := decide (1 < st.remaining)
  let w := world s st v base rest
  have pre := valid (p := p) (active := active) safe steps labelOK v st base rest ready.1
  have run := edges m (boolean m) st.error (boolean _) v.b (variant v.allowed) (bad active v) (boolean _) w pre
  have cur : cursor.val w = .i32 st.cursor := by
    simp [cursor, Term.val, w, world, Symbolic.parameter, ready.1]
  have first : Symbolic.frame w (cells inv k active many (before v.b m st.error)) =
      store inv k active many base st := by
    refine store_eq inv k active many w st _ cur ?_ ready.2.2.1.symm rfl (fun _ => rfl)
    have len := ready.2.2.2
    simp only [before]
    split
    . rename_i final; rw [ite_eq_left final] at len; rw [len]; rfl
    . rename_i file; rw [ite_eq_right file] at len
      exact countEq _ ready.2.1 len w rfl
  have last : Symbolic.frame w (cells inv k active many (after v.b many m st.error (bad active v))) =
      store inv k active many base (advance s active many st v) := by
    unfold after advance
    split
    . rename_i final
      have len := ready.2.2.2
      rw [ite_eq_left final] at len
      exact store_eq inv k active many w _ _ cur (by simp [len, Term.val]) rfl rfl (fun _ => rfl)
    . rename_i file
      have len := ready.2.2.2
      rw [ite_eq_right file] at len
      refine store_eq inv k active many w _ _ ?_ ?_ rfl rfl ?_
      . simp [Term.val, Int32.sub_eq_add_neg, w, world, Symbolic.parameter, ready.1]
      . by_cases gt : 1 < st.remaining
        . simp [m,gt,Term.val, Symbolic.parameter, w,world, ltLength _ ready.2.1 gt,subLength _ len]
        . have one : st.remaining = 1 := by omega
          simp [m,one,Term.val]
      . intro x
        by_cases eq : scan v.b = true <;> simp [eq,Term.val,w,world]
  rw [first, last] at run
  unfold w at run
  rw [sameCalls _ _ _ _ _ _ (noSuffix k active v.b (bad active v))] at run
  exact run

end Gnosis.Verifier.Stream.Scan.Fold
