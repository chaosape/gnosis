import Runtime.Window
import Verifier.PoolWindow

/-! Adapter agreement at the buffer returned by token lookup. Model
the allocated tail by arbitrary bytes. No call can observe them beyond
the latest count. The signed count ceiling is a platform parameter. -/
namespace Gnosis.Verifier.Stream.WindowAdapter
open Gnosis.Runtime.Window
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO (Device)
open Channel (view)

theorem source : (include_str "../../runtime/platforms/posix/window.h") =
    Gnosis.Runtime.Window.source := by decide +kernel

theorem inputCheck (b : Block) (a : Args) :
    check b a input = some (decide (0 < a.count /\ a.count.toNat <= b.data.length /\ a.count <= a.maxCount)) := by
  by_cases pos : 0 < a.count
  . by_cases cap : a.count.toNat <= b.data.length <;>
      simp [input,check,Test.eval,pos,unsigned,show Not (a.count < 0) by omega,cap] <;> split <;> simp_all
  . simp [input,check,Test.eval,pos]

theorem loadCheck (b : Block) (a : Args) :
    check b a load = some (decide (0 <= a.offset /\ a.offset.toNat < b.valid)) := by
  by_cases pos : 0 <= a.offset
  . simp [load,check,Test.eval,pos,unsigned,show Not (a.offset < 0) by omega]; split <;> simp_all
  . simp [load,check,Test.eval,pos]

theorem outputCheck (b : Block) (a : Args) :
    check b a output = some (decide (0 <= a.offset /\ 0 < a.count /\
      a.offset.toNat + a.count.toNat <= b.valid /\ a.count <= a.maxCount)) := by
  by_cases start : 0 <= a.offset
  case neg => simp [output,check,Test.eval,start]
  have sign : Not (a.offset < 0) := by omega
  by_cases index : a.offset.toNat <= b.valid
  case neg =>
    have over : Not (a.offset.toNat + a.count.toNat <= b.valid) := by omega
    simp [output,check,Test.eval,start,index,sign,unsigned,over]
  by_cases pos : 0 < a.count
  case neg => simp [output,check,Test.eval,start,index,sign,unsigned,pos]
  have same : a.count <= ((b.valid - a.offset.toNat : Nat) : Int) <->
      a.offset.toNat + a.count.toNat <= b.valid := by omega
  by_cases fits : a.offset.toNat + a.count.toNat <= b.valid <;>
    simp [output,check,Test.eval,start,index,sign,unsigned,pos,same,fits,
      show Not (a.offset.toNat > b.valid) by omega,show Not (a.count < 0) by omega] <;> split <;> simp_all

structure Matches (s : Device) (i : Nat) (b : Block) : Prop where
  live : exists old, lookup s.heap i = some old /\ b.data.length = old.length
  bound : b.valid <= b.data.length
  data : b.data.take b.valid = view i s.history
  visible : Pool.Visible s i b.valid

variable {s t : Device} {b : Block} {i off n limit maxCount : Nat} {fd : Int32} {r : Int64} {v : UInt8}

theorem Matches.slice (rep : Matches s i b) (fits : off + n <= b.valid) :
    (b.data.drop off).take n = ((view i s.history).drop off).take n := by
  rw [<- rep.data,List.drop_take,List.take_take,Nat.min_eq_left (by omega)]

theorem Matches.get (rep : Matches s i b) (atByte : (view i s.history)[off]? = some v)
    (max : Nat) : byte b (.mk off 0 max) = some v := by
  have lt := (List.getElem?_eq_some_iff.mp atByte).choose
  rw [rep.visible.1] at lt
  rw [<- rep.data,List.getElem?_take,ite_eq_left lt] at atByte
  simp [byte,loadCheck,lt,atByte]

theorem loadAgreement (rep : Matches s i b) (id : i < 2^63) (idx : off < 2^63) :
    byte b (.mk off 0 maxCount) = some v <->
      Statement.IO.Step limit s (Statement.IO.byte i off v) s := by
  constructor
  . intro h
    by_cases lt : off < b.valid
    . have hit := rep.visible.slice (off := off) (n := 1) lt
      rw [<- rep.slice lt,List.drop_eq_getElem_cons (Nat.lt_of_lt_of_le lt rep.bound)] at hit
      simp [byte,loadCheck,lt,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le lt rep.bound)] at h
      subst v
      exact .observe id idx hit
    . simp [byte,loadCheck,lt] at h
  . intro step
    exact rep.get (step.byteValue id idx) _

theorem sendAgreement (rep : Matches s i b) (id : i < 2^63) (idx : off < 2^63)
    (size : n < 2^63) (room : n <= maxCount) (bytes : List UInt8) :
    send b (.mk off n maxCount) r.toInt = some bytes <->
      Statement.IO.Step limit s (Statement.IO.output fd i off n r)
        {s with history := .accepted fd i bytes :: s.history} := by
  constructor
  . intro run
    simp [send,offer,outputCheck,room,Option.bind_eq_some_iff] at run
    let .intro part (.intro (.intro (.intro pos fits) eq) (.intro signed sent)) := run
    have le : r.toInt.toNat <= n := by omega
    have status : Statement.IO.Status r.toInt.toNat r := by
      by_cases bad : r.toInt = -1
      . exact .inr (.intro (by omega) (Int64.toInt_inj.mp bad))
      . apply Or.inl
        apply Int64.toInt_inj.mp
        rw [Int64.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt le size)]
        omega
    change part.take r.toInt.toNat = bytes at sent
    rw [<- sent,<- eq,rep.slice fits]
    exact .send id idx size pos le status (rep.visible.slice fits)
  . intro step
    let .intro bs (.intro range (.intro pos (.intro status (.intro le eq)))) := step.write id idx size
    have fits := range.1
    rw [rep.visible.1] at fits
    have signed : -1 <= r.toInt /\ r.toInt <= n := by
      rcases status with yes | bad
      . have norm := Int64.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt le size)
        have same := congrArg Int64.toInt yes
        omega
      . rw [bad.2]
        change -1 <= (-1 : Int) /\ (-1 : Int) <= n
        omega
    have val : bytes = bs.take r.toInt.toNat := by
      simpa using eq
    simp [send,offer,outputCheck,pos,room,fits,signed.1,signed.2,rep.slice fits,val,range.2.1]

theorem receiveAgreement (rep : Matches s i b) (id : i < 2^63)
    (size : n < 2^63) (room : n <= maxCount)
    (step : Statement.IO.Step limit s (Statement.IO.input fd i n r) t) :
    exists bs next, t.history = .received fd i bs :: s.history /\
      receive b (.mk 0 n maxCount) bs r.toInt = some next /\
      Matches t i next /\ next.valid = r.toInt.toNat /\
      next.data.drop next.valid = b.data.drop next.valid := by
  let .intro bs (.intro log (.intro store (.intro status (.intro le (.intro pos
    (.intro old (.intro found fits))))))) := step.read id size
  let .intro data (.intro dst (.intro oldLive (.intro newLive (.intro _ (.intro len _))))) :=
    write_safe store
  let .intro previous (.intro live capacity) := rep.live
  have same : data = old := Option.some.inj (oldLive.symm.trans found)
  have prev : previous = old := Option.some.inj (live.symm.trans found)
  subst data previous
  have count := status.count (Nat.lt_of_le_of_lt le size)
  have bound : bs.length <= b.data.length := by omega
  let next := Block.mk (bs ++ b.data.drop bs.length) bs.length
  have equal : next.data.length = old.length := by
    simp only [next,List.length_append,List.length_drop]
    omega
  refine .intro bs (.intro next (.intro log (.intro ?_ (.intro ?_ (.intro count.symm ?_)))))
  . have can : n <= b.data.length := by omega
    rcases status with ok | bad
    . rw [ok,Int64.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt le size)]
      simp [Runtime.Window.receive,inputCheck,pos,room,can,le,next]
    . have nil := List.length_eq_zero_iff.mp bad.1
      rw [bad.2,nil]
      simp [Runtime.Window.receive,inputCheck,pos,room,can,next,nil]
  . refine .mk (.intro dst (.intro newLive (equal.trans len.symm))) ?_ ?_ ?_
    . rw [equal]; exact Nat.le_trans le fits
    . simp [next,log,view]
    . rw [show next.valid = r.toInt.toNat from count.symm]
      exact (Pool.effect step id size).visible
  . simp [next]

/-- Every response accepted by the simulator has an actual SL successor
with this exact payload. This direction makes no SL execution assumption. -/
theorem receiveSound {bs : List UInt8} {next : Block} (rep : Matches s i b) (id : i < 2^63)
    (size : n < 2^63) (room : n <= maxCount)
    (run : Runtime.Window.receive b (.mk 0 n maxCount) bs r.toInt = some next) :
    exists t, Statement.IO.Step limit s (Statement.IO.input fd i n r) t /\
      t.history = .received fd i bs :: s.history /\ Matches t i next := by
  simp [Runtime.Window.receive,inputCheck,room] at run
  let .intro (.intro pos cap) (.intro (.intro len result) eq) := run
  have status : Statement.IO.Status bs.length r := by
    rcases result with hit | err
    . exact .inl (Int64.toInt_inj.mp (hit.trans
        (Int64.toInt_ofNat_of_lt (Nat.lt_of_le_of_lt len size)).symm))
    . exact .inr (.intro (by rw [err.2]; rfl) (Int64.toInt_inj.mp err.1))
  let .intro old (.intro live oldLen) := rep.live
  have ready : Statement.IO.Ready s i n := .intro old (.intro live (by omega))
  let .intro t (.intro step (.intro _ (.intro _ log))) :=
    ready.fill (limit := limit) id size pos fd bs len status
  let .intro bytes (.intro out (.intro same (.intro good (.intro after _)))) :=
    receiveAgreement rep id size room step
  rw [log] at same
  have val : bs = bytes := by simpa using same
  subst bytes
  have nextEq : out = next := by
    simp [Runtime.Window.receive,inputCheck,pos,cap,room,len] at good
    exact good.2.symm.trans eq
  subst out
  exact .intro t (.intro step (.intro log after))

end Gnosis.Verifier.Stream.WindowAdapter
