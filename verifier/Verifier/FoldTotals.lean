import Verifier.FoldAccess

/-! Arithmetic and failure accounting for an ordered fold. Count each
input from its own initial state, even for consecutive stdin operands. -/
namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli (Arg Result)
open Symbolic (Keys)

variable {k : Policy} {args : List Arg} {vs : List (Visit k)}

def testFor (s : Spec) (x : String) :=
  if x = s.names.x then s.first else if x = s.names.y then s.second else s.third

def subtotal (s : Spec) (x : String) (visits : List (Visit k)) :=
  (visits.map (fun v => Scan.count s.classOf (testFor s x) s.initial (bytes v))).sum

theorem bound (s : Spec) (x : String) (visits : List (Visit k)) :
    subtotal s x visits <= (inputBytes visits).length := by
  induction visits with
  | nil => exact Nat.le_refl _
  | cons v tail ih =>
    simp only [subtotal,inputBytes,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (count_le ..) ih

theorem field (s : Spec) (x : String) (xs : List UInt8) (cs : Calls) :
    (resultWorld s xs cs).longs x =
      Int64.ofNat (Scan.count s.classOf (testFor s x) s.initial xs) := by
  let .intro hx (.intro hy hz) := s.meaning xs (.start s.initial)
  simp only [resultWorld, Spec.result, hx, hy, hz, testFor]
  simp only [Counts.start, Nat.zero_add]
  split <;> first | rfl | split <;> rfl

def errors (k : Policy) (active : Keys) (many : Bool) (fin : Symbolic.Replies) :
    List (Visit k) -> Bool
  | [] => many && stop active (footer k fin)
  | v :: tail => error v.b || stop active v || errors k active many fin tail

theorem sums (s : Spec) (active : Keys) (many : Bool) (fin : Symbolic.Replies) (st : State)
    (ok : matchesArgs vs args) (x : String) :
    (run s k active many fin st vs).2.sums x =
      st.sums x + Int64.ofNat (subtotal s x (attempted active vs)) /\
    (run s k active many fin st vs).2.error = (st.error || errors k active many fin vs) := by
  induction vs generalizing args st with
  | nil =>
    cases many
    . exact .intro (Int64.add_zero _).symm (Bool.or_false _).symm
    exact .intro (Int64.add_zero _).symm rfl
  | cons v tail ih =>
    have ne : Not (v.b.kind = .finish) := fun h =>
      notFinal v.arg ((ok.2 _ (.head _)).symm.trans h)
    let .intro hx he := ih (advance s active many st v) (.intro rfl (fun y h => ok.2 y (.tail _ h)))
    simp only [run,attempted,errors]
    split
    . rename_i yes
      simp only [advance, beq_iff_eq, ne, ite_false, yes, Bool.or_true, subtotal,
        List.map_cons, List.sum_cons, bytes]
      cases scan v.b <;> simp [field, Scan.count]
    rename_i no
    simp only [hx, he]
    simp only [advance, beq_iff_eq, ne, ite_false, no, Bool.or_assoc,
      subtotal, List.map_cons, List.sum_cons, Int64.ofNat_add, bytes]
    cases scan v.b <;> simp [field, Scan.count, Int64.add_assoc]

def Accounting (s : Spec) (active : Keys) (many : Bool) (fin : Symbolic.Replies)
    (vs : List (Visit k)) (last : State) :=
  let visits := attempted active vs
  last.error = errors k active many fin vs /\
  forall x, last.sums x = Int64.ofNat (subtotal s x visits) /\
    subtotal s x visits <= (inputBytes visits).length /\
    (subtotal s x visits < 2^63 -> (last.sums x).toInt = (subtotal s x visits : Int))

theorem accounting (s : Spec) (cmd : Cli.Command) (argv : View) (r : Result)
    (fin : Symbolic.Replies) (ok : matchesArgs vs r.operands) :
    Accounting s (Gnosis.Verifier.Cli.OptionCode.Paths.flags (Gnosis.Verifier.Cli.OptionCode.options cmd) r)
      (decide (1 < r.operands.length)) fin vs (schedule s k cmd argv r fin vs).2 := by
  unfold schedule
  refine .intro ?_ (fun x => ?_)
  . exact (sums _ _ _ _ _ ok s.names.x).2
  have h := (sums s (Gnosis.Verifier.Cli.OptionCode.Paths.flags
    (Gnosis.Verifier.Cli.OptionCode.options cmd) r) (decide (1 < r.operands.length)) fin
    (initial (indexAt argv r) r.operands.length) ok x).1
  simp only [initial, Int64.zero_add] at h
  exact .intro h (.intro (bound ..) (fun small => (congrArg Int64.toInt h).trans (Int64.toInt_ofNat_of_lt small)))

end Gnosis.Verifier.Stream.Scan.Fold
