import Verifier.ProtocolBase

/-! A finite control path fixes allocation decisions and transfer counts.
Replay selects each observation from the actual input, while retaining
the same control path and all other service outcomes. -/
namespace Gnosis.Verifier.Stream.ProtocolLoop
open Gnosis.Language Gnosis.Libraries Symbolic
open Statement.IO (Device layout updateLayout pathLayout)
open Resource (memory Transfer transfer_iff)

variable {p : Program} {d : Spec} {inv : Invariant} {cap : Nat}

def Expanded (d : Spec) :=
  Every d.observations fun o => forall v, List.Mem (o.edge v) d.edges

def expansion (d : Spec) : Except String (PLift (Expanded d)) := do
  let rows := d.observations.flatMap Observation.expand
  if eq : d.edges.drop (d.edges.length - rows.length) = rows then
    return .up (by
      intro o m v
      have hit : Membership.mem rows (o.edge v) := by
        apply List.mem_flatMap.mpr
        refine .intro o (.intro m (List.mem_map.mpr (.intro v.toNat
          (.intro (List.mem_range.mpr v.toNat_lt) ?_))))
        rw [UInt8.ofNat_toNat]
      rw [<- eq] at hit
      exact List.mem_of_mem_drop hit)
  throw "incomplete byte alternatives"

def Realize (cap : Nat) (d : Spec) (inv : Invariant) (e : Edge) :=
  forall limit, cap <= limit -> forall s : Device, layout s.heap = inv.heap e.src ->
    Pool.Tracks s (inv.visible e.src) -> forall src, exists actual t,
      SameSchedule e.calls actual /\ Step d e.src actual e.dst /\
      Api.Path (Pool.Delivered src limit) s (actual.filter memory) t /\
      layout t.heap = inv.heap e.dst /\ Pool.Tracks t (inv.visible e.dst)

structure WindowEdge (cap : Nat) (d : Spec) (inv : Invariant) (e : Edge) : Prop where
  shape : (e.calls.filter memory).foldl updateLayout (inv.heap e.src) = inv.heap e.dst
  available : forall s, layout s.heap = inv.heap e.src -> Available d e s
  realize : Realize cap d inv e

private theorem noBatch {e : Edge} (direct : d.via e = none) (s : Device) :
    Available d e s := by
  intro b hit
  rw [direct] at hit
  contradiction

private def observed (cap : Nat) (d : Spec) (inv : Invariant) (full : Expanded d)
    (e : Edge) (v : UInt8) : Except String (PLift (Realize cap d inv e)) := do
  let test := fun o : Observation => decide (o.edge v = e)
  if hit : (d.observations.find? test).isSome then
    let o := (d.observations.find? test).get hit
    have found : d.observations.find? test = some o := (Option.some_get hit).symm
    have yes := List.find?_some found
    have eq : o.edge v = e := of_decide_eq_true yes
    if bounds : o.handle < 2^63 /\ o.offset < 2^63 /\
        Pool.InBounds (inv.visible o.src) o.handle o.offset 1 then
      if next : inv.heap o.src = inv.heap o.dst /\
          (inv.visible o.dst).all (inv.visible o.src).contains then
        return .up (by
          rw [<- eq]
          intro limit _ s shape tracked src
          let .intro _ (.intro visible room) := tracked.range bounds.2.2
          let .intro w (.intro _ load) := visible.load (src := src) (limit := limit)
            (off := o.offset) room bounds.1 bounds.2.1
          refine .intro (o.script w) (.intro s (.intro (.observe o v w)
            (.intro (full o (List.mem_of_find?_eq_some found) w) (.intro ?_
              (.intro (shape.trans next.1) (tracked.weaken next.2))))))
          rw [Observation.memory]
          exact .cons load (.nil _))
      throw "byte observation changes ownership or invents a readable prefix"
    throw s!"bufferByte at {e.src} exceeds latest readable prefix"
  throw "bufferByte requires a continuation for every supplied byte"

def windowEdge (cap : Nat) (d : Spec) (inv : Invariant) (chain : Helpers.ChainCheck)
    (full : Expanded d) (e : Edge) (member : List.Mem e d.edges) :
    Except String (PLift (WindowEdge cap d inv e)) := do
  let projected := e.calls.filter memory
  if shape : projected.foldl updateLayout (inv.heap e.src) = inv.heap e.dst then
    let ws := projected.foldl Pool.update (inv.visible e.src)
    if views : (inv.visible e.dst).all ws.contains then
      if direct : d.via e = none then
        match first : projected with
        | [.mk .bufferByte _ (.i64 r)] =>
          let .up ok <- observed cap d inv full e (UInt8.ofNat r.toInt.toNat)
          return .up (.mk shape (fun s _ => noBatch direct s) ok)
        | [c] =>
          if c.op == .write then
            let .up possible <- Pool.send (inv.visible e.src) c
            return .up (by
              refine .mk shape (fun s _ => noBatch direct s) ?_
              intro limit _ s start tracked src
              let .intro t send := possible s tracked src limit
              have path : Api.Path (Pool.Delivered src limit) s projected t := by
                rw [first]; exact .cons send (.nil _)
              exact .intro _ (.intro t (.intro (.fixed _) (.intro member (.intro path
                (.intro (by rw [pathLayout (Pool.plain path),start,shape])
                  ((tracked.path (Pool.plain path)).weaken views)))))))
        | _ => pure ()
      let .up ok <- frameEdge cap d inv chain e
      return .up (by
        refine .mk shape ok.2 ?_
        intro limit room s start tracked src
        let .intro t (.intro path last) := ok.1 limit room s start src
        exact .intro _ (.intro t (.intro (.fixed _) (.intro member (.intro path
          (.intro last ((tracked.path (Pool.plain path)).weaken views)))))))
    throw s!"unjustified readable prefix from {e.src} to {e.dst}"
  throw s!"incorrect buffer layout from {e.src} to {e.dst}"

theorem windowShape (all : Every d.edges (WindowEdge cap d inv))
    {x y : String} {cs : Calls} (path : Path d x cs y) :
    (cs.filter memory).foldl updateLayout (inv.heap x) = inv.heap y := by
  induction path with
  | done => rfl
  | more edge _ ih => rw [List.filter_append,List.foldl_append,(all _ edge).shape,ih]

theorem replayWindows (all : Every d.edges (WindowEdge cap d inv))
    {x y : String} {cs : Calls} (path : Path d x cs y)
    {limit : Nat} (room : cap <= limit) {s : Device} (shape : layout s.heap = inv.heap x)
    (ok : Pool.Tracks s (inv.visible x)) (src : Pool.Supply) :
    exists actual t, SameSchedule cs actual /\ Path d x actual y /\
      Api.Path (Pool.Delivered src limit) s (actual.filter memory) t /\
      layout t.heap = inv.heap y /\ Pool.Tracks t (inv.visible y) := by
  induction path generalizing s with
  | done =>
    exact .intro [] (.intro s (.intro (.fixed _) (.intro .done (.intro (.nil _) (.intro shape ok)))))
  | more edge _ ih =>
    let .intro a (.intro u (.intro first (.intro step (.intro run (.intro mid views))))) :=
      (all _ edge).realize limit room s shape ok src
    let .intro b (.intro t (.intro rest (.intro walk (.intro tail last)))) := ih mid views
    refine .intro (a ++ b) (.intro t (.intro (.append first rest)
      (.intro (.more step walk) (.intro ?_ last))))
    rw [List.filter_append]
    exact Statement.IO.joinPath run tail

def checkWindows (d : Spec) (inv : Invariant) (chain : Helpers.ChainCheck)
    (cap : Nat) (mode : d.windows = some cap) (separate : d.pool = none) :
    Except String (PLift (PoolSafety d)) := do
  let .up full <- expansion d
  let .up first <- Pool.check cap [] d.before (inv.heap d.start)
  let initial := (d.before.filter memory).foldl Pool.update []
  if start : (inv.visible d.start).all initial.contains then
    let .up checked <- checkAll (q := fun e => WindowEdge cap d inv e.val)
      (fun e => windowEdge cap d inv chain full e.val e.property) d.edges.attach
    have all : Every d.edges (WindowEdge cap d inv) :=
      fun e m => checked (.mk e m) (List.mem_attach ..)
    let .up replies <- checkAll (fun e : Edge =>
      Pool.checkReplies (d.permitted e.src) (inv.heap e.src) e.calls) d.edges
    let .up before <- Pool.outputValid d.before
    let .up outputs <- checkAll (fun e : Edge => Pool.outputValid e.calls) d.edges
    let .up after <- Pool.outputValid d.after
    let out := (d.after.filter memory).foldl updateLayout (inv.heap d.stop)
    let .up last <- Pool.check cap (inv.heap d.stop) d.after out
    if clear : out.all Option.isNone then
      return .up (by
        have layoutAt {cs : Calls} {x : String} (walk : Path d d.start cs x) :
            ((d.before ++ cs).filter memory).foldl updateLayout (layout ({} : Device).heap) = inv.heap x := by
          let .intro _ (.intro path shape) := first cap (Nat.le_refl _) {} rfl .zeros
          rw [pathLayout (Pool.plain path)] at shape
          rw [List.filter_append,List.foldl_append,shape,windowShape all walk]
        constructor
        . intro n hn cs path limit room src
          rw [mode] at hn
          cases hn
          let .intro s (.intro pre shape) := first limit room {} rfl src
          have empty : Pool.Tracks {} [] := by intro _ _ m; cases m
          have ready := (empty.path (Pool.plain pre)).weaken start
          let .intro actual (.intro t (.intro same (.intro walk (.intro main (.intro final _))))) :=
            replayWindows all path room shape ready src
          let .intro u (.intro post _) := last limit room t final src
          have run : Api.Path (Pool.Delivered src limit) {}
              ((d.before ++ actual ++ d.after).filter memory) u := by
            rw [List.filter_append,List.filter_append]
            exact Statement.IO.joinPath (Statement.IO.joinPath pre main) post
          refine .intro actual (.intro same (.intro walk (.intro
            (.intro u (.intro ((transfer_iff ..).mpr (Pool.plain run)) run))
            (.intro ?_ (.intro (Pool.effects limit _) (.intro (Pool.accesses limit _)
              (Pool.outputAppend (Pool.outputAppend before (poolOutput outputs walk)) after).guarantee))))))
          intro t transfer
          apply Pool.noLive
          rw [pathLayout ((transfer_iff ..).mp transfer),List.filter_append,List.foldl_append,layoutAt walk]
          exact clear
        . intro _ hc; rw [separate] at hc; contradiction
        . intro _ _ e m cs path pre c tail split limit s past v answer
          apply replies _ m pre c tail split s _ v answer
          rw [pathLayout ((transfer_iff ..).mp past),List.filter_append,List.foldl_append,layoutAt path]
        . intro _ hc; rw [separate] at hc; contradiction
        . intro e m cs path limit s pre
          apply (all e m).available
          rw [pathLayout ((transfer_iff ..).mp pre),layoutAt path])
    throw "live buffers at return"
  throw "unjustified initial readable prefix"

end Gnosis.Verifier.Stream.ProtocolLoop
