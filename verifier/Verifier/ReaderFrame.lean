import Compiler.IRRegion
import Verifier.ScanReplay

/-! A reader has an outer read label, a byte loop and an exit.
The offsets in the witness are checked against actual IR instructions.
Only the listed mutable registers and scratch slots can be written. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream
open IR.Pattern
open Scan (Counts Input Spec Reads)

structure Ports where
  fd : Nat
  buffer : Nat
  capacity : Nat
  running : Nat
  failed : Nat
  x : Nat
  y : Nat
  z : Nat
  flag : Nat
  block : Nat
  remaining : Nat
  offset : Nat
  byte : Nat
  deriving DecidableEq

def Ports.mutable (p : Ports) :=
  [p.running,p.failed,p.x,p.y,p.z,p.flag,p.block,p.remaining,p.offset,p.byte]

def Ports.indices (p : Ports) := [p.fd,p.buffer,p.capacity] ++ p.mutable

structure Site where
  g : Region
  assertion : Gnosis.Prover.Reasoning.Form
  ports : Ports
  limits : g.writes = ports.mutable.contains
  distinct : ports.indices.Nodup
  fits : forall j, List.Mem j ports.indices -> j < g.layout.slots.length
  read : Label g.layout
  loop : Label g.layout
  leave : Label g.layout

def num (n : Nat) := (Int64.ofNat n).toBitVec
def bit (b : Bool) := Word.bit (BitVec.ofBool b)

def base (p : Ports) (i : Input) (c : Counts) (running err : Bool) : Frame :=
  [(p.fd,.w32 i.fd.toBitVec), (p.buffer,.w64 i.handle.toBitVec),
   (p.capacity,.w64 (num i.capacity)), (p.running,bit running), (p.failed,bit err),
   (p.x,.w64 (num c.x)), (p.y,.w64 (num c.y)), (p.z,.w64 (num c.z)), (p.flag,bit c.flag)]

def chunk (p : Ports) (old : Bool) (i : Input) (c : Counts) (off len : Nat) : Frame :=
  [(p.block,.w64 i.handle.toBitVec), (p.remaining,.w64 (num len)), (p.offset,.w64 (num off))] ++
    base p i c true old

def words (i : Input) (c : Counts) (off : Nat) : Env where
  narrow := fun _ => i.fd.toBitVec
  wide := fun
    | 0 => i.handle.toBitVec
    | 1 => num i.capacity
    | 2 => num c.x
    | 3 => num c.y
    | 4 => num c.z
    | _ => num off

def initial (flag : Bool) := Counts.start flag

def header (p : Ports) (inc : Counts) (running err : Bool) : Row Value :=
  [(p.fd,.counter "" 0), (p.buffer,.wide 0 0), (p.capacity,.wide 1 0),
   (p.running,.literal (bit running)), (p.failed,.literal (bit err)),
   (p.x,.wide 2 (num inc.x)), (p.y,.wide 3 (num inc.y)), (p.z,.wide 4 (num inc.z)),
   (p.flag,.literal (bit inc.flag))]

def window (p : Ports) (old : Bool) (inc : Counts) (off len : Value) : Row Value :=
  [(p.block,.wide 0 0), (p.remaining,len), (p.offset,off)] ++ header p inc true old

def request (w : Value) : Request :=
  .mk Gnosis.Language.StreamOp.read.signature.symbol [.counter "" 0,.wide 0 0,.wide 1 0] w

def observe (b : UInt8) : Request :=
  .mk Gnosis.Language.StreamOp.bufferByte.signature.symbol [.wide 0 0,.wide 5 0]
    (.literal (.w64 (Scan.word b).toBitVec))

variable {site : Site}

theorem possible (site : Site) (i : Input) (c : Counts) :
    exists b, Matches site.g.layout (base site.ports i c true false) b := by
  have eq : (base site.ports i c true false).map Prod.fst ++
      [site.ports.block,site.ports.remaining,site.ports.offset,site.ports.byte] = site.ports.indices := rfl
  have h := site.distinct
  rw [<- eq] at h
  apply Matches.possible _ (List.nodup_append.mp h).1
  intro j m
  exact site.fits j (by rw [<- eq]; exact List.mem_append_left _ m)

def positive (n : Nat) (small : n < 2^63) (pos : 0 < n) : {w : BitVec 64 // 0 < w.toInt} :=
  .mk (num n) (by
    change 0 < (Int64.ofNat n).toInt
    rw [Int64.toInt_ofNat_of_lt small]; omega)

def Byte (site : Site) (old q : Bool) (b : UInt8) (inc : Counts) :=
  forall (i : Input) (c : Counts), c.flag = q -> forall off len, len+1 < 2^63 ->
    site.g.Pass site.loop site.loop (chunk site.ports old i c off (len+1))
      [event (.mk .bufferByte [.i64 i.handle,.i64 (Int64.ofNat off)] (.i64 (Scan.word b)))]
      (chunk site.ports old i (c.plus inc) (off+1) len)

theorem subOne (len : Nat) : num (len+1) + (0-1) = num len := by
  have h : num (len+1) = num len + 1 := by
    unfold num
    rw [Int64.ofNat_add]; rfl
  rw [h]
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem plus (a b : Nat) : num (a+b) = num a + num b := by
  unfold num
  rw [Int64.ofNat_add]; rfl

theorem addZero {n : Nat} (x : BitVec n) : x + 0 = x := by simp

def checkByte (site : Site) (gas : Nat) (old q : Bool) (b : UInt8) (inc : Counts) :
    Except String (PLift (Byte site old q b inc)) := do
  let p := site.ports
  let .up step <- site.g.check gas site.loop site.loop
    (window p old (initial q) (.wide 5 0) (.positive 0)) [observe b]
    (window p old inc (.wide 5 1) (.positive (0-1)))
  return .up (by
    intro i c eq off len small
    let r := { words i c off with positive := positive (len+1) small (by omega) }
    have h := step r
    have one : num 1 = 1 := rfl
    have zero : num 0 = 0 := rfl
    simp only [evaluateRow,window,header,initial,Counts.start,Request.event,observe,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,value,r,words,
      positive,zero,addZero,subOne] at h
    rw [plus len 1,one] at h
    simp only [chunk,base,Counts.plus,eq,plus,one]
    exact h)

end Gnosis.Verifier.FileProof.Reader
