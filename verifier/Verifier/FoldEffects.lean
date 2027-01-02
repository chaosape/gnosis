import Verifier.FoldEntry
import Verifier.DescriptorTrace

/-! Project an ordered list of operand visits onto descriptors and buffer
transfers. Display calls can be silent on those projections while still
producing output. FoldAccess accounts for them on the same history. -/
namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language Gnosis.Libraries
open Symbolic.Resource (Segment memory Accounted)
open Symbolic (World Keys Every Replies)
open Statement.IO (Device received joinPath splitPath)
variable {k : Policy} {s : Spec} {active : Keys} {many : Bool}
  {st : State} {v : Visit k} {limit : Nat}

def tracks (e : StreamCall) : Bool :=
  match e.op with
  | .newBuffer | .freeBuffer | .openInput | .close | .read | .write => true
  | _ => false

def replay (state : Streams.State) (cs : Calls) := Copy.scan state (cs.filter tracks)

theorem join {x y z : Streams.State} {cs ds : Calls}
    (a : replay x cs = some y) (b : replay y ds = some z) : replay x (cs ++ ds) = some z := by
  unfold replay Copy.scan at *
  rw [List.filter_append, List.map_append]
  generalize (cs.filter tracks).map Copy.descriptorEvent = first at *
  induction first generalizing x with
  | nil => cases a; exact b
  | cons e t ih =>
    rw [List.cons_append,Streams.replay]
    rw [Streams.replay] at a
    cases h : Streams.advance Copy.stdinCode x e with
    | none => rw [h] at a; contradiction
    | some q => rw [h] at a; exact ih a

def Quiet (cs : Calls) := cs.filter tracks = [] /\ cs.filter memory = []

theorem quietAppend {cs ds : Calls} (h : Quiet cs) (k : Quiet ds) : Quiet (cs ++ ds) := by
  simp [Quiet,List.filter_append,h.1,h.2,k.1,k.2]

theorem silentOffers (l : Echo.Layout) (i : Int32) (bad : Nat -> Bool) (n : Nat)
    (xs : List UInt8) : Quiet (Echo.offers l i bad n xs) := by
  induction xs generalizing n with
  | nil => exact .intro rfl rfl
  | cons b bs ih => exact ih (n+1)

theorem silentRow (w : World) (fd : Int32) (n : Nat) (failed : Bool) (off : Nat)
    (xs : List Offer) : Quiet (Symbolic.calls w (offers fd n failed off xs)) := by
  induction xs with
  | nil => exact .intro rfl rfl
  | cons x xs ih => cases x <;> exact ih

theorem quietDisplay (s : Spec) (active : Keys) (st : State) (v : Visit k) :
    Quiet (Symbolic.calls (world s st v) (display k.print active v.b (bad active v))) := by
  unfold display
  split
  . exact .intro rfl rfl
  simp only [Symbolic.append]
  refine quietAppend (quietAppend (quietAppend (silentRow ..) ?_) ?_) ?_
  . split
    . exact .intro rfl rfl
    change Quiet (emit st.cursor v ++ [])
    rw [List.append_nil]
    exact silentOffers (label k.print) st.cursor v.labelErrors 0 v.arg
  . exact .intro rfl rfl
  split <;> exact .intro rfl rfl

theorem quietProbes (w : World) (b : Branch) : Quiet (Symbolic.calls w (probes b)) := by
  unfold probes
  split <;> exact .intro rfl rfl

theorem memoryRecord (s : Spec) (active : Keys) (st : State) (v : Visit k) :
    (record s active st v).filter memory = if scan v.b then v.cs else [] := by
  let w := world s st v
  have acq : (Symbolic.calls w (acquire v.b)).filter memory = [] := by unfold acquire; split <;> rfl
  have inner : (Symbolic.calls w (process v.b)).filter memory = if scan v.b then v.cs else [] := by
    have read : w.segment.filter memory = v.cs := (v.run.preserve []).1
    unfold process
    split
    . rename_i miss
      simp [scan, miss, Symbolic.calls, report, call, memory]
    split
    . rw [Symbolic.append,Symbolic.append,List.filter_append,List.filter_append]
      simp only [Symbolic.calls,List.append_nil,read]
      repeat' first | split | rfl | simp [Symbolic.calls, report, call, memory]
    rfl
  change (Symbolic.calls w (events k active v.b (bad active v))).filter memory = _
  have silent : Quiet (Symbolic.calls w (display k.print active v.b (bad active v))) := quietDisplay s active st v
  simp only [events, Symbolic.append,List.filter_append, (quietProbes w v.b).2,silent.2,
    acq,inner,List.nil_append,List.append_nil]

theorem segmentNil (limit cap : Nat) : Segment limit cap [] [] := by
  refine .intro rfl (.intro ?_ ?_)
  . intro x y run; cases run; simp
  intro x live
  exact .intro x (.intro (.nil _) (.intro live (.intro rfl (by simp))))

theorem segmentJoin {cap : Nat} {cs ds : Calls} {xs ys : List UInt8}
    (a : Segment limit cap cs xs) (b : Segment limit cap ds ys) :
    Segment limit cap (cs ++ ds) (xs ++ ys) := by
  refine .intro (by rw [List.filter_append,a.1,b.1]) (.intro ?_ ?_)
  . intro x z path
    let .intro y (.intro left right) := splitPath _ _ path
    rw [b.2.1 _ _ right, a.2.1 _ _ left,List.append_assoc]
  intro x live
  let .intro y (.intro l (.intro ready (.intro size before))) := a.2.2 x live
  let .intro z (.intro r (.intro done (.intro last after))) := b.2.2 y ready
  exact .intro z (.intro (joinPath l r) (.intro done (.intro (last.trans size)
    (by rw [after,before,List.append_assoc]))))

def canonical (v : Visit k) :=
  v.b.failed = true -> Canonical ({k.channel with fd := useFD v.b v.desc} : Channel).input v.cs

def bytes (v : Visit k) := if scan v.b then v.input else []

theorem piece (s : Spec) (active : Keys) (st : State) (v : Visit k)
    (handle : k.channel.handle = 1) (codes : canonical v) :
    Segment limit k.channel.capacity ((record s active st v).filter memory) (bytes v) := by
  rw [memoryRecord,bytes]
  split
  . exact v.run.segment handle codes limit
  exact segmentNil ..

theorem release {cs : Calls} {xs : List UInt8} (h : k.channel.capacity <= limit)
    (used : Segment limit k.channel.capacity (cs.filter memory) xs) :
    Accounted limit (entryCalls k cs) xs := by
  let w : World := {
    base := {}, ints := fun _ => 0, longs := fun _ => 0, bits := fun _ => false,
    segment := cs.filter memory}
  let t := outside k
  have ok : Symbolic.Resource.Safe k.channel.capacity .empty t :=
    .new (.use (.drop (.inr rfl) (.done (.inr rfl))))
  have result := ok.accounted (w := w) k.channel.positive k.channel.small h used
  have eq : (Symbolic.calls w t).filter memory = (entryCalls k cs).filter memory := by
    change (entryCalls k (cs.filter memory)).filter memory = _
    simp only [entryCalls, List.filter_cons,List.filter_append,used.1]
  change Accounted limit _ xs at result
  unfold Accounted Symbolic.Resource.Transfer at result
  rw [eq] at result
  exact result


theorem quietReplay {x : Streams.State} {cs : Calls} (q : Quiet cs) :
    replay x cs = some x := by rw [replay,q.1]; rfl

theorem readsReplay {i : Input} {cs : Calls} {xs : List UInt8} {err : Bool} {x : Streams.State}
    (run : Reads i cs xs err) (handle : i.handle = 1)
    (step : Streams.advance Copy.stdinCode x (.read (ApiCode.int32 i.fd)) = some x) :
    replay x cs = some x := by
  have head (v : Int64) : replay x [i.reply v] = some x := by
    unfold replay Copy.scan
    simp [Input.reply,List.filter_cons,tracks,Streams.replay,Copy.descriptorEvent,handle,step]
  have load (bs : List UInt8) (off : Nat) : replay x (loads i.handle off bs) = some x := by
    induction bs generalizing off with
    | nil => rfl
    | cons _ _ ih => exact ih (off+1)
  induction run with
  | eof | error => exact head _
  | @more bs _ _ _ _ _ _ ih => exact join (head _) (join (load bs 0) ih)

def held (b : Branch) (d : Int32) : Streams.State :=
  if file b && !b.missing then .owned (ApiCode.int32 d) else .ready

theorem fdValue (s : Spec) (st : State) (v : Visit k) :
    (fd v.b).val (world s st v) = .i32 (useFD v.b v.desc) := by
  simp [fd, useFD]
  split
  . simp [Symbolic.Term.val, Symbolic.parameter, world,v.owned]
  rfl

theorem acquireReplay (s : Spec) (st : State) (v : Visit k) :
    replay .ready (Symbolic.calls (world s st v) (acquire v.b)) = some (held v.b v.desc) := by
  unfold acquire held
  by_cases f : file v.b = true
  . by_cases miss : v.b.missing = true
    . simp only [f,miss,ite_true]
      rfl
    have pos : 0 <= v.desc := Int32.le_trans (by decide) v.owned
    simp only [f,ite_true,ite_eq_right miss,Symbolic.calls,List.map_cons,List.map_nil,fdValue]
    simp [useFD,f,miss,replay,Copy.scan,List.filter_cons,tracks,Copy.descriptorEvent,cursor,Symbolic.Term.val,
      pos,Streams.replay,Streams.advance]
  simp [f]; rfl

theorem processReplay (s : Spec) (st : State) (v : Visit k) (handle : k.channel.handle = 1) :
    replay (held v.b v.desc) (Symbolic.calls (world s st v) (process v.b)) = some .ready := by
  unfold process
  split
  . rename_i miss
    rw [show held v.b v.desc = .ready by simp [held,miss]]
    rfl
  rename_i present
  split
  . rw [Symbolic.append,Symbolic.append]
    apply join (y := held v.b v.desc)
    . apply join (y := held v.b v.desc)
      . rw [Symbolic.calls,Symbolic.calls,List.append_nil]
        apply readsReplay v.run handle
        change Streams.advance _ _ (.read (ApiCode.int32 (useFD v.b v.desc))) = _
        by_cases f : file v.b = true <;> simp [held,useFD,f,present,Streams.advance,Copy.stdinCode]
      split <;> rfl
    split
    . rename_i f
      rw [Symbolic.append]
      apply join (y := .ready)
      . simp only [Symbolic.calls, call,List.map_cons,List.map_nil,fdValue]
        simp [held,f,present,replay,Symbolic.Term.val,List.filter_cons,tracks,
          useFD,Copy.scan,Copy.descriptorEvent,Streams.replay,Streams.advance]
      split <;> rfl
    . rename_i no
      rw [show held v.b v.desc = .ready by simp [held,no]]
      rfl
  rename_i endAt
  have kind : v.b.kind = .finish := by simpa [scan,present] using endAt
  rw [show held v.b v.desc = .ready by simp [held,file,kind]]
  rfl

theorem replayRecord (s : Spec) (active : Keys) (st : State) (v : Visit k)
    (handle : k.channel.handle = 1) :
    replay .ready (record s active st v) = some .ready := by
  unfold record events
  rw [Symbolic.append,Symbolic.append,Symbolic.append]
  exact join (join (join (quietReplay (quietProbes ..)) (acquireReplay ..))
    (processReplay s st v handle)) (quietReplay (quietDisplay ..))

def Live (k : Policy) (limit : Nat) (cs : Calls) (xs : List UInt8) :=
  replay .ready cs = some .ready /\ Segment limit k.channel.capacity (cs.filter memory) xs

def inputBytes (vs : List (Visit k)) := vs.flatMap bytes

theorem live (s : Spec) (active : Keys) (many : Bool) (fin : Replies) (st : State) (vs : List (Visit k))
    (handle : k.channel.handle = 1) (codes : Every (attempted active vs) canonical) :
    Live k limit (run s k active many fin st vs).1 (inputBytes (attempted active vs)) := by
  induction vs generalizing st with
  | nil =>
    cases many
    . exact .intro rfl (segmentNil ..)
    . exact .intro (replayRecord s active st (footer k fin) handle)
        (piece s active st (footer k fin) handle (by intro h; contradiction))
  | cons v vs ih =>
    simp only [run,attempted] at codes |-
    split
    . simp only [Live,inputBytes,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact .intro (replayRecord _ _ _ v handle) (piece _ _ _ v handle (codes _ (.head _)))
    rename_i no
    rw [ite_eq_right no] at codes
    let .intro later seg := ih (advance s active many st v) (fun x h => codes x (.tail _ h))
    simp only [Live, inputBytes,List.flatMap_cons,List.filter_append]
    exact .intro (join (replayRecord s active st v handle) later)
      (segmentJoin (piece s active st v handle (codes _ (.head _))) seg)

def Resources (k : Policy) (cs : Calls) (vs : List (Visit k)) :=
  Copy.Descriptors (cs.filter tracks) /\
  forall limit, k.channel.capacity <= limit -> Every vs canonical ->
    Accounted limit cs (inputBytes vs)

theorem resources (s : Spec) (active : Keys) (many : Bool) (fin : Replies) (st : State) (vs : List (Visit k))
    (handle : k.channel.handle = 1) :
    Resources k (entryCalls k (run s k active many fin st vs).1) (attempted active vs) := by
  refine .intro ?_ (fun limit room codes => release room (live s active many fin st vs handle codes).2)
  apply (Copy.descriptors_iff _).mpr
  have done (init : State) : replay .ready (run s k active many fin init vs).1 = some .ready := by
    induction vs generalizing init with
    | nil =>
      cases many
      . rfl
      exact replayRecord _ _ _ _ handle
    | cons v vs ih =>
      simp only [run]
      split
      . exact replayRecord _ _ _ v handle
      exact join (replayRecord _ _ _ v handle) (ih _)
  exact join (cs := [Statement.Buffers.request (Int64.ofNat k.channel.capacity) 1])
    (y := .ready) rfl (join (done st) (ds := [Statement.Buffers.release 1]) rfl)

end Gnosis.Verifier.Stream.Scan.Fold
