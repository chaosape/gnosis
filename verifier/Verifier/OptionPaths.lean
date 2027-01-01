import Verifier.SymbolicPaths
import Verifier.OptionProjection
import Verifier.EntryWitness

/-! Discharge symbolic caller assumptions at a real CLI parser exit.
The observable trace depends on option presence, never on a guessed
numeric index for a switch. -/
namespace Gnosis.Verifier.Cli.OptionCode.Paths
open Gnosis.Language Gnosis.Verifier.Stream Gnosis.Verifier.Stream.Symbolic
open Gnosis.Language.Cli (Command OptionDecl Library)
open Gnosis.Libraries.Arguments (View)

def keys (opts : Options) : Symbolic.Keys :=
  (opts.filter fun d => !(Command.isDisplay d.long)).map (fun d => d.long)

def flags (opts : Options) (r : Result) : Symbolic.Keys :=
  (keys opts).filter (fun x => (recent x r.hits).isSome)

def slot (active : Symbolic.Keys) (d : OptionDecl) : Prod String Term :=
  (d.slot, if Command.isDisplay d.long then .lit (.i32 0)
           else .index d.long (active.contains d.long))

def lengths (lower : Nat) : Option Nat -> List Term
  | some n => [.lit (.i32 (Int32.ofNat n))]
  | none =>
    let many := Term.param "length" (Int32.ofNat (max 2 lower)) 0
    if lower = 0 then [.lit (.i32 0),.lit (.i32 1),many]
    else if lower = 1 then [.lit (.i32 1),many]
    else [many]

def parameterAt (argv : View) (r : Result) (x : String) :=
  if x = "length" then Int32.ofNat r.operands.length
  else firstOperand argv r

def Covers (arity : Option Nat) (n : Nat) := arity = none \/ arity = some n

theorem length_case {argv : View} {r : Result} {arity : Option Nat}
    {lower : Nat} (min : lower <= r.operands.length)
    (small : r.operands.length < 2^31) (ok : Covers arity r.operands.length) :
    exists u, Membership.mem (lengths lower arity) u /\ forall w : World,
      u.val {w with params := parameterAt argv r} = .i32 (Int32.ofNat r.operands.length) := by
  rcases ok with eq | eq
  . subst arity
    by_cases z : r.operands.length = 0
    . have eq : lower = 0 := by omega
      exact .intro (.lit (.i32 0)) (.intro (by simp [lengths,eq]) (by intro w; rw [z]; rfl))
    by_cases o : r.operands.length = 1
    . refine .intro (.lit (.i32 1)) (.intro ?_ (by intro w; rw [o]; rfl))
      rcases (show lower = 0 \/ lower = 1 by omega) with h | h <;> simp [lengths,h]
    let lo := max 2 lower
    refine .intro (.param "length" (Int32.ofNat lo) 0) (.intro ?_ ?_)
    . simp only [lengths]; split
      . simp [lo]
      split <;> simp [lo]
    intro w
    have hi : Int32.ofNat lo <= Int32.ofNat r.operands.length := by
      unfold lo
      rw [Int32.le_iff_toInt_le, Int32.toInt_ofNat_of_lt (by omega), Int32.toInt_ofNat_of_lt small]
      omega
    simp [Term.val, parameterAt, parameter, hi]
  . subst arity; exact .intro _ (.intro (.head _) (fun w => rfl))

def base (opts : Options) (length : Term) (active : Symbolic.Keys) : Cells :=
  ("cli_left", length) :: ("cli_index", .param "cursor" 1 0) ::
    ("cli_invalid", .lit (.bool false)) ::
    opts.map (slot active)

variable {opts : Options} {argv : View} {r : Result} {vs : Values} {d : OptionDecl}
  {lib : Library} {p : Program} {cmd : Command} {path : List String}

theorem present (track : Tracks argv blank r.hits vs) (mem : List.Mem d opts)
    (ordinary : Command.isDisplay d.long = false) :
    decide (0 < vs d.long) = (flags opts r).contains d.long := by
  have found : Membership.mem (keys opts) d.long :=
    List.mem_map.mpr (.intro d (.intro (List.mem_filter.mpr
      (.intro mem (by simp [ordinary]))) rfl))
  have last := track d.long
  apply Bool.eq_iff_iff.mpr
  simp only [flags, List.contains_iff_mem, List.mem_filter, found, true_and,
    decide_eq_true_eq, Int32.lt_iff_toInt_lt, Int32.toInt_zero]
  cases h : recent d.long r.hits with
  | none => rw [h] at last; simp [last, blank]
  | some arg => rw [h] at last; exact .intro (fun _ => rfl) (fun _ => last.1)

theorem assumptions {name : String} {pos : Int64} (layout : Layout opts)
    (track : Tracks argv blank r.hits vs)
    (ordinary : r.hits.any (fun h => Command.isDisplay h.1) = false) (w : World) :
    Sized argv -> forall length : Term,
    (forall u : World, length.val {u with params := parameterAt argv r} =
      .i32 (Int32.ofNat r.operands.length)) ->
    Assumes (base opts length (flags opts r))
      {w with base := finishAt opts name argv r pos vs, ints := vs, params := parameterAt argv r} := by
  intro size length matchLength
  have f := frame layout track ordinary name pos
  intro row mem
  cases mem with
  | head =>
    rw [f.left]
    exact congrArg some (matchLength {w with base := finishAt opts name argv r pos vs, ints := vs}).symm
  | tail _ h =>
    cases h with
    | head =>
      have first : 1 <= firstOperand argv r := by
        have bound := size.1
        unfold fits at bound
        rw [Int32.le_iff_toInt_le, firstOperand, Int32.toInt_ofNat_of_lt (by omega)]
        have one : (1 : Int32).toInt = 1 := rfl
        omega
      simpa [Term.val, parameter, parameterAt, first] using f.index
    | tail _ hit =>
      cases hit with
      | head => exact f.invalid
      | tail _ hit =>
        let .intro decl (.intro member eq) := List.mem_map.mp hit
        subst row
        cases hx : Command.isDisplay decl.long with
        | true => simpa [slot, hx, Term.val] using f.display decl member hx
        | false =>
          have test := present track member hx
          simp only [slot, hx, Bool.false_eq_true, ite_false, Term.val, signed, test, ite_true]
          exact slotGet layout member

-- Headers can use the projected flags. Observable values cannot
-- depend on the hidden integers used for those projections.
def exposed : Term -> Bool
  | .index .. => false
  | _ => true

def visible : Trace -> Bool
  | [] => true
  | .block :: t | .part _ :: t | .reuse _ _ :: t | .suffix :: t => visible t
  | .call _ args v :: t => args.all exposed && exposed v && visible t

theorem independent (w : World) (env : EvalEnv) (vs : Values) (ps : String -> Int32) {t : Trace} (ok : visible t) :
    calls {w with base := env, ints := vs, params := ps} t = calls {w with params := ps} t := by
  have same (v : Term) (h : exposed v = true) :
      v.val {w with base := env, ints := vs, params := ps} = v.val {w with params := ps} := by
    cases v <;> first | rfl | contradiction
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | block | part | reuse | suffix => rw [calls, calls, ih ok]
    | call op args v =>
      simp only [visible, Bool.and_eq_true] at ok
      rw [calls, calls, same v ok.1.2, ih ok.2,
        List.map_congr_left (fun u m => same u (List.all_eq_true.mp ok.1.1 u m))]

theorem realized {name : String} {body : Stmt} {row : EntryCase} {reads : Calls}
    (typed : checkProgram p = .ok ()) (covered : Statement.covers p = true)
    (entry : lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 body))
    (valid : Statement.Argv.Checks row.argv reads)
    (run : Runs p body (arguments name row.argv.words.length) (reads ++ row.calls)
      (.returned (.i32 row.status)) []) : EntryCase.Realized p row := by
  have scope := (Statement.covers_iff p).mp covered _ (List.mem_of_find?_eq_some entry)
  let .intro n later := run.sound
  exact EntryCase.realize (fuel := n) (s := {}) typed entry scope valid
    ((Statement.application (args := row.args) entry rfl _ _ _ {}).mpr
      (later n (Nat.le_refl _))) rfl

theorem resume {e : Linked lib p p.entry cmd} {d : Summary} {t : Trace} {k : Int32}
    (typed : checkProgram p = .ok ()) (covered : Statement.covers p = true)
    (parsed : ParsedExit e argv path r)
    (size : Sized argv) (length : Term)
    (matchesLength : forall w : World, length.val {w with params := parameterAt argv r} =
      .i32 (Int32.ofNat r.operands.length))
    (ok : Returns p (base (options cmd) length (flags (options cmd) r)) d e.tail t k)
    (shown : visible t) (w : World)
    (block : forall env values ps, d.Valid p {w with base := env, ints := values, params := ps}) :
    EntryCase.Realized p (.mk argv (calls {w with params := parameterAt argv r} t) k) := by
  let .intro pos (.intro vs (.intro reads (.intro reached _))) := parsed.reached
  have tail := ok _ (assumptions (name := e.name) (pos := pos)
    e.layout reached.last parsed.ordinary w size length matchesLength) (block _ _ _)
  rw [independent w _ _ _ shown] at tail
  exact realized typed covered e.actual reached.valid (reached.resume _ _ _ tail)

end Gnosis.Verifier.Cli.OptionCode.Paths
