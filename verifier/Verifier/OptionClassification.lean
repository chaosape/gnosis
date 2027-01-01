import Verifier.OptionDispatch

/-! Compare the classifier with the reference grammar at any live
position. An option event carries the key of the matching declaration.
Operands, the terminator and unknown options all carry key zero. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Statement.Argv (value equalWord)
open Gnosis.Libraries.Arguments (View entry)
open Gnosis.Language.Cli (OptionDecl)
open Lookup (Ready assignments longHit shortHit shortRef codes)

inductive Key (opts : Options) : Symbol -> Int64 -> Prop where
  | operand : Key opts (.operand,"") 0
  | terminator : Key opts (.terminator,"") 0
  | unknown : Key opts (.unknown,"") 0
  | option {d : OptionDecl} : List.Mem d opts ->
      Key opts (symbol (some d)) (Int64.ofNat d.number)

variable {opts : Options} {argv : View} {i : Int32} {k : Nat}
  {item : Symbol} {more tail : List Arg} {pending : List Symbol}

private theorem selected (table : Ready opts) (hit test : OptionDecl -> Bool)
    (same : Lookup.scan opts hit = opts.find? test) :
    let out := assignments opts hit
    out.1 = number (symbol (opts.find? test)).1 /\ Key opts (symbol (opts.find? test)) out.2 := by
  have code := codes table hit test same
  refine .intro code.1 ?_
  cases h : opts.find? test with
  | none =>
    rw [code.2.2.mpr h]
    exact .unknown
  | some d =>
    have member := List.mem_of_find?_eq_some h
    have eq := code.2.1
    simp only [h, Option.map_some, Option.getD_some] at eq
    have key : (assignments opts hit).2 = Int64.ofNat d.number :=
      Int64.toInt_inj.mp (eq.trans (Int64.toInt_ofNat_of_lt (table.2 d member).2.2.2).symm)
    rw [key]
    exact .option member

private theorem single {s : Symbol} (h : [s].drop k = item :: pending) :
    item = s /\ pending = [] := by
  cases k <;> simp_all

private theorem atByte {bs : Arg}
    (seen : (Lookup.shortSymbols opts bs).drop k = item :: pending) :
    exists before b after, bs = before ++ b :: after /\ before.length = k /\
      item = symbol (opts.find? (shortRef b)) /\ pending = Lookup.shortSymbols opts after := by
  have bound : k < bs.length := by
    have size := congrArg List.length seen
    simp [Lookup.shortSymbols] at size
    omega
  unfold Lookup.shortSymbols at seen
  rw [<- List.map_drop] at seen
  cases h : bs.drop k with
  | nil => simp [h] at seen
  | cons b after =>
    rw [h, List.map_cons, List.cons.injEq] at seen
    refine .intro (bs.take k) (.intro b (.intro after (.intro ?_
      (.intro (by simp [Nat.min_eq_left (Nat.le_of_lt bound)]) (.intro seen.1.symm seen.2.symm)))))
    rw [<- h, List.take_append_drop]

theorem classifyAt (table : Ready opts) (room : k + 2 < 2^63)
    (current : (classify opts (entry argv i.toInt)).drop k = item :: pending) (tail : List Arg) :
    let result := answer opts argv i (Int64.ofNat (k+1)) (look [] tail)
    result.1.1 = number item.1 /\ Key opts item result.1.2 /\ result.2 = look pending tail := by
  have shape := Lookup.route_spec opts argv i
  unfold answer
  cases route : Lookup.route argv i <;> rw [route] at shape
  case operand =>
    rw [show classify opts (entry argv i.toInt) = _ from shape] at current
    let .intro eq done := single current
    subst item pending
    exact .intro rfl (.intro .operand rfl)
  case long =>
    let .intro name word := shape
    rw [Lookup.longClassify table word] at current
    let .intro eq done := single current
    subst item pending
    dsimp only [longFields]
    split
    . exact .intro rfl (.intro .terminator rfl)
    . have sel := selected table _ _ (Lookup.longLookup table word)
      rw [Lookup.longLookup table word]
      exact .intro sel.1 (.intro sel.2 rfl)
  case short =>
    let .intro c (.intro cs (.intro word ne)) := shape
    have first : Not ((c :: cs).head? = some 45) := by simpa using ne
    have all : classify opts (entry argv i.toInt) = Lookup.shortSymbols opts (c :: cs) := by
      rw [word]
      exact Lookup.cluster opts [] c cs first
    rw [all] at current
    let .intro before (.intro b (.intro after (.intro split (.intro len (.intro head rest))))) :=
      atByte current
    subst k item pending
    rw [split] at word first
    have info := Lookup.shortClassify table before b after first word room tail
    have fetch : value argv i (Int64.ofNat (before.length+1)) = Int64.ofNat b.toNat := by
      rw [<- Int64.toInt_inj, Statement.Argv.observed argv i (by omega),
        Int64.toInt_ofNat_of_lt (by have := b.toNat_lt; omega)]
      simp [Statement.Argv.contents, word]
    have sel := selected table _ _ (Lookup.shortLookup table b)
    rw [fetch]
    exact .intro sel.1 (.intro sel.2 info.2)

def classifyCode (opts : Options) (keys : Keys) :=
  Stmt.seq aheadTest (dispatch opts keys)

theorem classified {p : Program} {env : EvalEnv} (table : Ready opts) (keys : Keys)
    (ix : env.lookup? "cli_index" = some (.i32 i))
    (pos : env.lookup? "cli_pos" = some (.i64 (Int64.ofNat (k+1))))
    (left : env.lookup? "cli_left" = some (.i32 (Int32.ofNat (tail.length+1))))
    (small : tail.length+1 < 2^31) (room : k+2 < 2^63)
    (current : (classify opts (entry argv i.toInt)).drop k = item :: pending) :
    exists key, Key opts item key /\ Path p argv (classifyCode opts keys)
      (registers env 0 (0,0)) (registers env (forecast (look pending tail)) (number item.1,key)) := by
  have result := classifyAt table room current tail
  have path := (aheadPath (p := p) tail small left).seq (dispatchPath table keys argv _ ix pos)
  unfold after at path
  rw [result.2.2] at path
  refine .intro _ (.intro result.2.1 ?_)
  rw [<- result.1]
  exact path

end Gnosis.Verifier.Cli.OptionCode
