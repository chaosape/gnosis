import Verifier.ArgumentMatch
import Verifier.CliArguments

/-! The option template visits every declaration and overwrites the
event and key on a match. The reference parser uses the first match.
They agree for disjoint spellings, including unknown options. -/
namespace Gnosis.Verifier.Cli.Lookup
open Gnosis.Language Gnosis.Verifier.Stream Statement.Argv
open Gnosis.Language.Cli (OptionDecl tableReady specialize)
open Gnosis.Libraries.Arguments (View entry)

def encoded (a : OptionDecl) :=
  a.long.toList.map Char.toNat = a.long.toUTF8.data.toList.map UInt8.toNat

def Ready (opts : Options) :=
  opts.Pairwise OptionDecl.disjoint /\ forall a, List.Mem a opts ->
    encoded a /\ a.longText.toList.length < 2^63 /\ 0 < a.number /\ a.number < 2^63

theorem ready_iff (opts : Options) : tableReady opts = true <-> Ready opts := by
  simp [Ready, tableReady, List.all_eq_true, OptionDecl.fits, encoded, and_assoc]
  intro _
  rfl

theorem specialized {opts : Options} {src out rest : List String}
    (ok : (specialize opts).run src = .ok (out,rest)) : Ready opts := by
  apply (ready_iff opts).mp
  by_cases h : tableReady opts = true
  . exact h
  . rw [specialize, ite_eq_right h] at ok
    cases ok

def scan (opts : Options) (hit : OptionDecl -> Bool) :=
  opts.foldl (fun old d => if hit d then some d else old) none

private theorem skip (opts : Options) (hit : OptionDecl -> Bool)
    (miss : forall d, List.Mem d opts -> Not (hit d = true)) (init : Option OptionDecl) :
    opts.foldl (fun old d => if hit d then some d else old) init = init := by
  induction opts with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, ite_eq_right (miss a (.head _))]
    exact ih (fun d h => miss d (.tail _ h))

theorem first {opts : Options} (table : Ready opts) (hit ref : OptionDecl -> Bool)
    (same : forall a, List.Mem a opts -> hit a = ref a)
    (exclusive : forall a b, a.disjoint b -> ref a = true -> Not (ref b = true)) :
    scan opts hit = opts.find? ref := by
  induction opts with
  | nil => rfl
  | cons a rest ih =>
    have pair := List.pairwise_cons.mp table.1
    rw [scan, List.foldl_cons, List.find?_cons, same a (.head _)]
    split
    . rename_i ok
      rw [ok]
      apply skip
      intro d mem
      rw [same d (.tail _ mem)]
      exact exclusive a d (pair.1 d mem) ok
    . rename_i miss
      rw [Bool.eq_false_iff.mpr miss]
      exact ih (.intro pair.2 (fun d h => table.2 d (.tail _ h)))
        (fun d h => same d (.tail _ h))

variable {opts : Options} {argv : View} {i : Int32} {name : Arg} {d : OptionDecl}

def longHit (argv : View) (i : Int32) (d : OptionDecl) :=
  equalWord argv i d.longText.toList

theorem longTest (text : encoded d) (word : entry argv i.toInt = 45 :: 45 :: name) :
    longHit argv i d = (d.long.toUTF8.data.toList == name) := by
  unfold encoded at text
  have eq : ("--" : String).toList = ['-', '-'] := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [longHit, equalWord, contents, word, decide_eq_true_eq, OptionDecl.longText, String.toList_append,
    eq, List.cons_append, List.nil_append, List.map_cons, List.cons.injEq, text, beq_iff_eq]
  rw [List.map_inj_right (fun _ _ => UInt8.toNat_inj.mp)]
  exact .intro (fun h => h.2.2.symm) (fun h => .intro rfl (.intro rfl h.symm))

theorem longLookup (table : Ready opts) (word : entry argv i.toInt = 45 :: 45 :: name) :
    scan opts (longHit argv i) = opts.find? (fun a => a.long.toUTF8.data.toList == name) := by
  apply first table _ _ (fun a mem => longTest (table.2 a mem).1 word)
  intro a b sep x y
  exact sep.1 ((eq_of_beq x).trans (eq_of_beq y).symm)

/-- An exact long comparison in the emitted AST, with the UTF-8 bytes
from the reference grammar. Includes the final end-of-word probe. -/
theorem longRun {env : EvalEnv} {index : Expr} {key : String} (idx : Index env key index i)
    (text : encoded d) (word : entry argv i.toInt = 45 :: 45 :: name)
    (bound : d.longText.toList.length < 2^63) (rest : Calls) (z : EvalResult) (tail : Calls) :
    Statement.Argv.Runs argv .i32
      (ML.matchArg key index d.longText.toList (.return (.i32Lit 1)) (.return (.i32Lit 0)))
      env (probes argv i 0 d.longText.toList.length ++ rest) z tail <->
      z = .returned (.i32 (if d.long.toUTF8.data.toList = name then 1 else 0)) /\ tail = rest := by
  have test := longTest text word
  unfold longHit equalWord at test
  rw [Statement.Argv.compare idx argv _ bound]
  have eq := Bool.eq_iff_iff.mp test
  simp only [decide_eq_true_eq, beq_iff_eq] at eq
  simp only [eq]

def shortHit (byte : Int64) (d : OptionDecl) :=
  byte == Int64.ofNat d.shortCode

def shortRef (b : UInt8) (d : OptionDecl) :=
  d.short.any (fun ch => ch.toNat == b.toNat)

theorem shortTest (b : UInt8) (d : OptionDecl) :
    shortHit (Int64.ofNat b.toNat) d = shortRef b d := by
  apply Bool.eq_iff_iff.mpr
  have lim := b.toNat_lt
  rw [shortHit, OptionDecl.shortCode, shortRef, beq_iff_eq, <- Int64.toInt_inj, Int64.toInt_ofNat_of_lt (by omega)]
  cases d.short with
  | none =>
    change ((b.toNat : Int) = (256 : Int64).toInt) <-> false = true
    rw [show (256 : Int64).toInt = 256 by rfl]
    simp; omega
  | some ch =>
    have cap : ch.toNat < 2^32 := ch.val.toNat_lt
    change ((b.toNat : Int) = (Int64.ofNat ch.toNat).toInt) <-> (ch.toNat == b.toNat) = true
    rw [Int64.toInt_ofNat_of_lt (by omega), beq_iff_eq, Int.ofNat_inj, eq_comm]

theorem shortLookup (table : Ready opts) (b : UInt8) :
    scan opts (shortHit (Int64.ofNat b.toNat)) = opts.find? (shortRef b) := by
  apply first table _ _ (fun a _ => shortTest b a)
  intro a d sep x y
  unfold shortRef at x y
  cases ha : a.short with
  | none => simp [ha] at x
  | some ca =>
    cases hd : d.short with
    | none => simp [hd] at y
    | some cd =>
      simp [ha] at x
      simp [hd] at y
      exact sep.2.1 (by simp [ha]) (by rw [ha, hd, Char.toNat_inj.mp (x.trans y.symm)])

inductive Branch where
  | operand
  | long
  | short

def route (argv : View) (i : Int32) :=
  if value argv i 0 = 45 then
    if value argv i 1 < 0 then Branch.operand
    else if value argv i 1 = 45 then .long else .short
  else .operand

theorem route_spec (opts : Options) (argv : View) (i : Int32) :
    match route argv i with
    | .operand => classify opts (entry argv i.toInt) = [(.operand, "")]
    | .long => exists name, entry argv i.toInt = 45 :: 45 :: name
    | .short => exists b xs, entry argv i.toInt = 45 :: b :: xs /\ Not (b = 45) := by
  have one := observed argv i (off := 0) (by decide)
  have two := observed argv i (off := 1) (by decide)
  change (value argv i 0).toInt = _ at one
  change (value argv i 1).toInt = _ at two
  unfold contents at one two
  unfold route
  simp only [<- Int64.toInt_inj, Int64.lt_iff_toInt_lt, one, two,
    show (45 : Int64).toInt = 45 by rfl, Int64.toInt_zero]
  cases word : entry argv i.toInt with
  | nil => rfl
  | cons a xs =>
    have test (x : UInt8) : ((x.toNat : Int) = 45) <-> x = 45 := by
      rw [<- UInt8.toNat_inj]
      change ((x.toNat : Int) = 45) <-> x.toNat = 45
      omega
    simp only [List.map_cons, List.drop_zero, test]
    by_cases dash : a = 45
    . subst a
      cases xs with
      | nil => rfl
      | cons b bs =>
        simp only [ite_true, List.map_cons, List.drop_succ_cons, List.drop_zero, test,
          ite_eq_right (show Not ((b.toNat : Int) < 0) by omega)]
        by_cases long : b = 45
        . subst b
          exact .intro bs rfl
        . rw [ite_eq_right long]
          exact .intro b (.intro bs (.intro rfl long))
    . rw [ite_eq_right dash]
      simp [classify, dash]

/-- The terminator takes priority over every long spelling. -/
theorem longClassify (table : Ready opts) (word : entry argv i.toInt = 45 :: 45 :: name) :
    classify opts (entry argv i.toInt) =
      [if equalWord argv i ['-', '-'] then (.terminator, "") else
        symbol (scan opts (longHit argv i))] := by
  rw [longLookup table word, word]
  cases name with
  | nil => simp [equalWord, contents, word, classify]
  | cons => simp [equalWord, contents, word, classify]

def shortSymbols (opts : Options) (bs : Arg) :=
  bs.map (fun b => symbol (opts.find? (shortRef b)))

/-- Position pos ranges over the bytes after the first dash. Only
the first byte of a cluster must differ from a second dash. -/
theorem cluster (opts : Options) (before : Arg) (b : UInt8) (after : Arg)
    (ordinary : Not ((before ++ b :: after).head? = some 45)) :
    classify opts (45 :: (before ++ b :: after)) =
      shortSymbols opts before ++ symbol (opts.find? (shortRef b)) :: shortSymbols opts after := by
  have words (x : UInt8) (xs : Arg) (ok : Not (x = 45)) :
      classify opts (45 :: x :: xs) = shortSymbols opts (x :: xs) := by
    unfold classify
    split
    . rename_i eq
      cases eq
      exact False.elim (ok rfl)
    . rename_i eq
      cases eq
      exact False.elim (ok rfl)
    . rename_i eq
      cases eq
      rfl
    . rename_i contra
      exact False.elim (contra x xs rfl)
  cases before with
  | nil =>
    have ne : Not (b = 45) := by simpa using ordinary
    exact words b after ne
  | cons x xs =>
    have ne : Not (x = 45) := by simpa using ordinary
    rw [List.cons_append, words x _ ne]
    simp [shortSymbols]

private theorem atPos {before after : Arg} {b : UInt8}
    (word : entry argv i.toInt = 45 :: (before ++ b :: after))
    (small : before.length + 2 < 2^63) :
    value argv i (Int64.ofNat (before.length + 1)) = Int64.ofNat b.toNat /\
    decide (value argv i (Int64.ofNat (before.length + 2)) < 0) = after.isEmpty := by
  have drop : (contents argv i).drop (before.length+1) = b.toNat :: after.map UInt8.toNat := by
    simp [contents, word]
  have next : (contents argv i).drop (before.length+2) = after.map UInt8.toNat := by
    rw [<- List.drop_drop (j := before.length+1) (i := 1), drop]
    rfl
  constructor
  . have lim := b.toNat_lt
    rw [<- Int64.toInt_inj, observed argv i (by omega), drop, Int64.toInt_ofNat_of_lt (by omega)]
  . apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero, observed argv i small, next]
    cases after <;> simp

theorem shortClassify (table : Ready opts) (before : Arg) (b : UInt8) (after : Arg)
    (ordinary : Not ((before ++ b :: after).head? = some 45))
    (word : entry argv i.toInt = 45 :: (before ++ b :: after))
    (small : before.length + 2 < 2^63) (rest : List Arg) :
    let pos := before.length + 1
    let ch := value argv i (Int64.ofNat pos)
    let next := value argv i (Int64.ofNat pos + 1)
    classify opts (entry argv i.toInt) =
      shortSymbols opts before ++ symbol (scan opts (shortHit ch)) :: shortSymbols opts after /\
    (if next < 0 then (if rest.isEmpty then Ahead.last else .nextArg) else .nextChar) =
      look (shortSymbols opts after) rest := by
  let .intro fetched ahead := atPos word small
  dsimp only
  rw [word, cluster opts before b after ordinary, fetched, shortLookup table]
  refine .intro rfl ?_
  rw [show (1 : Int64) = Int64.ofNat 1 by rfl, <- Int64.ofNat_add]
  have eq := Bool.eq_iff_iff.mp ahead
  simp only [decide_eq_true_eq] at eq
  simp only [show before.length + 1 + 1 = before.length + 2 by rfl, eq]
  cases after <;> simp [look, shortSymbols]

/-- Numeric fields emitted for the unknown event or a declaration. -/
def fields : Option OptionDecl -> Prod Int64 Int64
  | none => (4,0)
  | some a => (Int64.ofNat a.kindCode, Int64.ofNat a.number)

def assignments (opts : Options) (hit : OptionDecl -> Bool) :=
  opts.foldl (fun old a => if hit a then fields (some a) else old) (fields none)

private theorem updates (opts : Options) (hit : OptionDecl -> Bool) (start : Option OptionDecl) :
    opts.foldl (fun old a => if hit a then fields (some a) else old) (fields start) =
      fields (opts.foldl (fun old a => if hit a then some a else old) start) := by
  induction opts generalizing start with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, List.foldl_cons]
    split <;> apply ih

theorem codes (table : Ready opts) (hit test : OptionDecl -> Bool)
    (picked : scan opts hit = opts.find? test) :
    let chosen := opts.find? test
    let out := assignments opts hit
    out.1 = Int64.ofNat (symbol chosen).1.ctorIdx /\
    out.2.toInt = ((chosen.map OptionDecl.number).getD 0 : Nat) /\
    (out.2 = 0 <-> chosen = none) := by
  have eq : assignments opts hit = fields (opts.find? test) :=
    (updates opts hit none).trans (congrArg fields picked)
  rw [eq]
  cases found : opts.find? test with
  | none => exact .intro rfl (.intro rfl (by simp [fields]))
  | some a =>
    have bounds := (table.2 a (List.mem_of_find?_eq_some found)).2.2
    have key := Int64.toInt_ofNat_of_lt bounds.2
    refine .intro ?_ (.intro key ?_)
    . simp only [fields, OptionDecl.kindCode, symbol]
      cases a.required <;> rfl
    . have nonzero : Not (Int64.ofNat a.number = 0) := by
        intro zero
        rw [zero, Int64.toInt_zero] at key
        omega
      simp [fields, nonzero]

end Gnosis.Verifier.Cli.Lookup
