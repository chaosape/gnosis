import Verifier.ReaderFrame
import Verifier.SymbolicPaths

/-! Check both guards, positive reads, EOF and every signed error.
An input table supplies the proposed effects of each byte and flag
pair. Check the proposal against both the spec and the decoded file. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream IR.Pattern
open Scan (Counts Input Spec Reads)

def Begin (site : Site) (old q new : Bool) :=
  forall (i : Input) (c : Counts), c.flag = q -> forall n, 0 < n -> n < 2^63 ->
    site.g.Pass site.read site.loop (base site.ports i c true old)
      [event (i.reply (Int64.ofNat n))] (chunk site.ports new i c 0 n)

def Again (site : Site) (old q : Bool) :=
  forall (i : Input) (c : Counts), c.flag = q -> forall off,
    site.g.Pass site.loop site.read (chunk site.ports old i c off 0) []
      (base site.ports i c true old)

def Stop (site : Site) (old q : Bool) (failed : Bool) :=
  forall (i : Input) (c : Counts), c.flag = q ->
    forall (v : Int64), (if failed then v < 0 else v = 0) ->
    site.g.Pass site.read site.leave (base site.ports i c true old)
      [event (i.reply v)] (base site.ports i c false failed)

theorem numZero : num 0 = 0 := rfl

def beginCheck (site : Site) (gas : Nat) (old q new : Bool) : Except String (PLift (Begin site old q new)) := do
  let .up step <- site.g.check gas site.read site.loop
    (header site.ports (initial q) true old) [request (.positive 0)]
    (window site.ports new (initial q) (.literal (.w64 0)) (.positive 0))
  return .up (by
    intro i c eq n pos small
    have h := step { words i c 0 with positive := positive n small pos }
    simp only [evaluateRow,window,header,initial,Counts.start,Request.event,request,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,value,words,positive,
      numZero,addZero] at h
    simp only [chunk,base,eq]
    exact h)

def againCheck (site : Site) (gas : Nat) (old q : Bool) : Except String (PLift (Again site old q)) := do
  let .up step <- site.g.check gas site.loop site.read
    (window site.ports old (initial q) (.wide 5 0) (.literal (.w64 0))) []
    (header site.ports (initial q) true old)
  return .up (by
    intro i c eq off
    have h := step (words i c off)
    simp only [evaluateRow,window,header,initial,Counts.start,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,value,words,numZero,addZero] at h
    simp only [chunk,base,eq]
    exact h)

def stopCheck (site : Site) (gas : Nat) (old q failed : Bool) :
    Except String (PLift (Stop site old q failed)) := do
  let reply := if failed then Value.negative else .literal (.w64 0)
  let .up step <- site.g.check gas site.read site.leave
    (header site.ports (initial q) true old) [request reply]
    (header site.ports (initial q) false failed)
  return .up (by
    intro i c eq v sign
    have sample : exists r : Env, r.narrow = (words i c 0).narrow /\
        r.wide = (words i c 0).wide /\ value r reply = .w64 v.toBitVec := by
      cases failed with
      | false =>
        have zero : v = 0 := sign
        subst v
        exact .intro (words i c 0) (.intro rfl (.intro rfl rfl))
      | true =>
        have neg : v < 0 := sign
        rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at neg
        exact .intro { words i c 0 with negative := .mk v.toBitVec neg }
          (.intro rfl (.intro rfl rfl))
    let .intro r (.intro narrow (.intro wide answer)) := sample
    have h := step r
    simp only [List.map_cons,Request.event,request,answer] at h
    simp only [evaluateRow,header,initial,Counts.start,
      List.map_cons,List.map_nil,value,narrow,wide,words,numZero,addZero] at h
    simp only [base,eq]
    exact h)

def Case (site : Site) (s : Spec) (rows : Scan.Table) (old q : Bool) (b : UInt8) :=
  Scan.select rows q b = some (s.delta q b) /\ Byte site old q b (s.delta q b)

structure StateSteps (site : Site) (s : Spec) (rows : Scan.Table) (old : Bool) : Prop where
  start : forall q, exists new, Scan.allowed site.assertion new /\ Begin site old q new
  next : forall q, Again site old q
  stop : forall q failed, Stop site old q failed
  byte : forall q b, Case site s rows old q b

structure Steps (site : Site) (s : Spec) (rows : Scan.Table) : Prop where
  initial : Scan.allowed site.assertion false
  state : forall old, Scan.allowed site.assertion old -> StateSteps site s rows old

def casesFor (site : Site) (gas : Nat) (s : Spec) (rows : Scan.Table) (old q : Bool) :
    Except String (PLift (forall b, Case site s rows old q b)) := do
  let .up all <- Symbolic.checkAll (q := fun j => Case site s rows old q (UInt8.ofNat j)) (fun j => do
    let b := UInt8.ofNat j
    if eq : Scan.select rows q b = some (s.delta q b) then
      let .up ok <- (checkByte site gas old q b (s.delta q b)).mapError
        (fun m => s!"byte {j}, flag {q}: {m}")
      return .up (.intro eq ok)
    throw s!"incorrect or missing case for byte {j}, flag {q}") (List.range 256)
  return .up (fun b => by simpa only [UInt8.ofNat_toNat] using all b.toNat (List.mem_range.mpr b.toNat_lt))

private def both {p : Bool -> Prop} (f : (q : Bool) -> Except String (PLift (p q))) :
    Except String (PLift (forall q, p q)) := do
  let .up x <- f false
  let .up y <- f true
  return .up (by intro q; cases q; exact x; exact y)

/-- A positive read must reestablish the invariant. Its error bit may
depend on the incoming state. The byte loop then preserves this bit. -/
def checkDispatch (site : Site) (gas : Nat) (old q : Bool) :
    Except String (PLift (exists new, Scan.allowed site.assertion new /\ Begin site old q new)) := do
  let test := fun new => do
    if ok : Scan.allowed site.assertion new then
      let .up step <- beginCheck site gas old q new
      return PLift.up (show exists v, Scan.allowed site.assertion v /\ Begin site old q v from
        .intro new (.intro ok step))
    throw "positive read violates the invariant"
  match test false with
  | .ok done => return done
  | .error e =>
    if Scan.allowed site.assertion true then test true else throw e

def checkState (site : Site) (gas : Nat) (s : Spec) (rows : Scan.Table) (old : Bool) :
    Except String (PLift (Scan.allowed site.assertion old -> StateSteps site s rows old)) := do
  if ok : Scan.allowed site.assertion old then
    let .up begin <- both (checkDispatch site gas old)
    let .up next <- both (againCheck site gas old)
    let .up stop <- both (p := fun q => forall e, Stop site old q e)
      (fun q => both (stopCheck site gas old q))
    let .up bytes <- both (p := fun q => forall b, Case site s rows old q b)
      (casesFor site gas s rows old)
    return .up (fun _ => .mk begin next stop bytes)
  else return .up (fun h => False.elim (ok h))

def checkSteps (site : Site) (gas : Nat) (s : Spec) (rows : Scan.Table) :
    Except String (PLift (Steps site s rows)) := do
  if entry : Scan.allowed site.assertion false then
    let .up states <- both (checkState site gas s rows)
    return .up (.mk entry states)
  throw "reader invariant failed at entry"

end Gnosis.Verifier.FileProof.Reader
