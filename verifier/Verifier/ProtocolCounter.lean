import Verifier.SymbolicLoop

/-! A logical count is a natural number on the consumed prefix.
The local representation is explicit wrapping i32 arithmetic. -/
namespace Gnosis.Verifier.Stream.ProtocolLoop
open Gnosis.Language Symbolic

inductive Result where
  | constant (status : Int32)
  | count (op : StreamOp) (reply : Option Value)
  | countAny (events : List (Prod StreamOp (Option Value)))

def Result.matchesCall : Result -> StreamCall -> Bool
  | .constant _, _ => false
  | .count op r, c => op == c.op && (r.isNone || r == some c.result)
  | .countAny events, c => events.any fun (op,r) => op == c.op && (r.isNone || r == some c.result)

def Result.measure (d : Result) (cs : Calls) := (cs.filter d.matchesCall).length

theorem Result.append (d : Result) (a b : Calls) :
    d.measure (a ++ b) = d.measure a + d.measure b := by
  simp [measure, List.filter_append]

def Result.code (d : Result) (cs : Calls) : Int32 :=
  match d with
  | .constant k => k
  | .count .. | .countAny .. => Int32.ofNat (d.measure cs)

theorem Result.exact {op : StreamOp} {reply : Option Value} {cs : Calls}
    (small : (Result.count op reply).measure cs < 2^31) :
    ((Result.count op reply).code cs).toInt = ((Result.count op reply).measure cs : Int) :=
  Int32.toInt_ofNat_of_lt small

def argc := Term.param "argc" 0 0

abbrev Metrics := List (Prod String Result)
abbrev Counts := String -> Nat

def totals (main : Result) (extra : Metrics) (cs : Calls) : Counts :=
  fun key => if key = "count" then main.measure cs
    else ((extra.lookup key).getD (.constant 0)).measure cs

theorem totals_append (main : Result) (extra : Metrics) (cs ds : Calls) :
    totals main extra (cs ++ ds) =
      fun k => totals main extra cs k + totals main extra ds k := by
  funext k
  simp only [totals, Result.append]
  split <;> rfl

theorem totals_nil (main : Result) (extra : Metrics) :
    totals main extra [] = fun _ => 0 := by
  funext k
  simp [totals, Result.measure]

def counter (key : String) (n : Nat) :=
  Term.param (String.ofList ('#' :: key.toList)) Int32.minValue (-(Int32.ofNat n))

def Result.expected : Result -> Term
  | .constant k => .lit (.i32 k)
  | .count .. | .countAny .. => counter "count" 0

def bindCount (w : World) (n : Counts) : World :=
  {w with params := fun key => match key.toList with
    | '#' :: xs => Int32.ofNat (n (String.ofList xs))
    | _ => w.params key}

theorem counter_val (w : World) (key : String) (n : Counts) (delta : Nat) :
    (counter key delta).val (bindCount w n) = .i32 (Int32.ofNat (n key + delta)) := by
  simp [Term.val, counter, bindCount, parameter, Int32.minValue_le, Int32.sub_neg, Int32.ofNat_add]

theorem Result.word (d : Result) (extra : Metrics) (cs : Calls) (w : World) :
    d.expected.val (bindCount w (totals d extra cs)) = .i32 (d.code cs) := by
  cases d with
  | constant => rfl
  | count | countAny => simp [expected, counter_val, totals, code]

inductive Cell where
  | lit (v : Value)
  | argumentCount
  | accumulated (key : String)

abbrev Row := List (Prod String Cell)

def Cell.term (k : String -> Term) : Cell -> Term
  | .lit v => .lit v
  | .argumentCount => argc
  | .accumulated name => k name

def row (g : Row) (k : String -> Term) : Cells := g.map (fun r => (r.1,r.2.term k))

theorem shift (w : World) (env : EvalEnv) (g : Row) (n delta : Counts) :
    extend (bindCount w n) env (row g (fun k => counter k (delta k))) =
    extend (bindCount w (fun k => n k + delta k)) env (row g (fun k => counter k 0)) := by
  unfold extend row
  rw [List.map_map,List.map_map]
  congr 2
  apply List.map_congr_left
  intro r _
  cases r with | mk x c =>
  cases c <;> simp only [Function.comp_apply,Cell.term, counter_val, Nat.add_zero] <;> rfl

theorem zero (w : World) (env : EvalEnv) (g : Row) (n : Counts) :
    extend (bindCount w n) env (row g (fun _ => .lit (.i32 0))) =
    extend (bindCount w (fun _ => 0)) env (row g (fun k => counter k 0)) := by
  unfold extend row
  rw [List.map_map,List.map_map]
  congr 2
  apply List.map_congr_left
  intro r _
  cases r with | mk x c =>
  cases c <;> simp only [Function.comp_apply,Cell.term, counter_val] <;> rfl

/-- At a join the left count equals the sum on the right plus the
declared offset. Check the equation over integers before word wrap. -/
structure Balance where
  lhs : String
  rhs : List String
  gap : Int

def Balance.sum (n : Counts) : List String -> Int
  | [] => 0
  | x :: xs => n x + sum n xs

def Balance.diff (b : Balance) (n : Counts) : Int := n b.lhs - sum n b.rhs

theorem Balance.add (b : Balance) (m n : Counts) :
    b.diff (fun k => m k + n k) = b.diff m + b.diff n := by
  have dist (ks : List String) :
      sum (fun k => m k + n k) ks = sum m ks + sum n ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih => simp only [sum, ih]; omega
  simp only [diff, dist]
  omega

def WordReturns (p : Program) (base : Cells) (d : Summary) (s : Stmt) (t : Trace) (k : Term) :=
  forall w, Assumes base w -> d.Valid p w ->
    Runs p s w.base (calls w t) (.returned (k.val w)) []

def checkWord (p : Program) (base : Cells) (d : Summary) (s : Stmt) (t : Trace) (k : Result)
    (book : Book p := []) :
    Except String (PLift (WordReturns p base d s t k.expected)) := do
  let .mk (.done status) [] h <- deriveUsing p book base d 512 [] t s
    | throw "expected a return and no remaining effects"
  if eq : status = k.expected then
    return .up (by subst status; exact fun w ok valid => h w ok valid)
  match k with
  | .constant v => throw s!"expected status {v}, got {repr status}"
  | .count .. | .countAny .. => throw "expected the count of the declared events modulo 2^32"

end Gnosis.Verifier.Stream.ProtocolLoop
