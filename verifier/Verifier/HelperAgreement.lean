import Verifier.HelperContract

/-! The exported guarantees use the embedded SL statement and service
queries. A caller chooses the initial bytes and remaining script. -/
namespace Gnosis.Verifier.Stream.Helpers
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Symbolic

def MemoryRun (limit : Nat) (s : Statement.IO.Device) (cs : Calls) (t : Statement.IO.Device) :=
  Effects.Checks (Transfers.theory limit) Transfers.stepSlot (Channel.code s)
    (Embedded.calls (cs.filter Resource.memory)) (Embedded.calls []) (Channel.code t)

theorem memory_iff (limit : Nat) (s : Statement.IO.Device) (cs : Calls) (t : Statement.IO.Device) :
    MemoryRun limit s cs t <->
      Api.Path (Statement.IO.Step limit) s (cs.filter Resource.memory) t := by
  rw [MemoryRun, (Statement.IO.agreement limit).paths]
  simp

def Preserved (pre post : Handles) (cs : Calls) :=
  forall limit s, Owns s pre ->
    (exists t, MemoryRun limit s cs t) /\
    forall t, MemoryRun limit s cs t -> Delta pre post s t

theorem Frame.preserved {pre post : Handles} {cs : Calls}
    (rule : Frame pre (cs.filter Resource.memory) post) : Preserved pre post cs := by
  intro limit s own
  simp only [memory_iff]
  exact rule limit s own

def Applied (limit : Nat) (s : Statement.IO.Device) (pre post : Handles) (cs : Calls) :=
  (forall src, exists t, MemoryRun limit s cs t /\
      Api.Path (Pool.Delivered src limit) s (cs.filter Resource.memory) t) /\
    forall t, MemoryRun limit s cs t -> ChangeSet pre post (cs.filter Resource.memory) s t

def Guarantee (pre post : Handles) (cs : Calls) :=
  (Quiet (cs.filter Resource.memory) -> Preserved pre post cs) /\
  forall limit s, Owns s pre -> Fits s (cs.filter Resource.memory) -> Applied limit s pre post cs

theorem Footprint.meaning {pre post : Handles} {cs : Calls}
    (rule : Footprint pre (cs.filter Resource.memory) post) : Guarantee pre post cs := by
  refine .intro (fun quiet => (rule.unchanged quiet).preserved) ?_
  intro limit s live fits
  let .intro runs all := rule.effect limit s live fits
  refine .intro ?_ (fun t run => all t ((memory_iff ..).mp run))
  intro src
  let .intro t path := runs src
  exact .intro t (.intro ((memory_iff ..).mpr (Pool.plain path)) path)

def Meaning (p : Program) (bs : List Binding) (d : Contract) :=
  exists f, resolve p bs d = some f /\ d.branches.isEmpty = false /\ d.InhabitedInputs /\
    Every d.branches fun b => forall a, d.admits a ->
      ProtocolLoop.Covered (d.graph a) "in" [] (instantiate a b.script) /\
      OutputTrace.Guarantee (instantiate a b.script) /\
      Guarantee (ids a d.pre) (ids a b.post) (instantiate a b.script) /\
      forall rest, Statement.Finishes .i32 f.code
        (f.target.frame (d.args.left.val (world a)) (d.args.right.val (world a)))
        (instantiate a b.script ++ rest) (.returned (.i32 b.status)) rest

theorem Holds.meaning {p : Program} {bs : List Binding} {d : Contract}
    (proved : Holds p bs d) : Meaning p bs d := by
  let .intro f (.intro found (.intro someCase (.intro distinct checks))) := proved
  refine .intro f (.intro found (.intro someCase (.intro distinct ?_)))
  intro b mem a legal
  have ok := checks _ mem
  refine .intro (ok.covered a) (.intro (ok.output a) (.intro (ok.framed a legal.2).meaning ?_))
  intro rest
  exact (Statement.eventual ok.scope p).mpr (ok.executes a rest).sound

/-- Every SL result of every call supplies the precondition of the
next call. Each service path exists at the actual intermediate heap. -/
def AtCalls (limit : Nat) (s : Statement.IO.Device) : List Use -> Prop
  | [] => True
  | x :: xs =>
    Owns s x.pre /\ Fits s (x.script.filter Resource.memory) /\
    Applied limit s x.pre x.post x.script /\
    forall t, MemoryRun limit s x.script t -> AtCalls limit t xs

theorem Linked.atCalls {steps : List Use} {h : Handles} {s : Statement.IO.Device}
    (links : Linked h steps) (limit : Nat) (live : Owns s h)
    (fits : Fits s ((steps.flatMap Use.script).filter Resource.memory)) :
    AtCalls limit s steps := by
  induction steps generalizing s h with
  | nil => trivial
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,Fits,List.all_append,Bool.and_eq_true_iff] at fits
    have owns : Owns s x.pre := fun i m => live i (links.1 m)
    refine .intro owns (.intro fits.1
      (.intro (links.2.1.meaning.2 limit s owns fits.1) ?_))
    intro t run
    have mid := (links.2.1.extend links.1).meaning.2 limit s live fits.1
    have actual := mid.2 t run
    exact ih links.2.2 actual.live (actual.fits fits.2)

end Gnosis.Verifier.Stream.Helpers

namespace Gnosis.Verifier.Stream.ProtocolLoop
open Gnosis.Language Symbolic

/-- The same helper frame applies after every history into this
caller. The helper receives live handles in the actual SL heap. -/
def FramedCalls (d : Spec) :=
  Every d.edges fun e => forall pre, Path d d.start pre e.src ->
    forall limit s, Resource.Transfer limit (d.before ++ pre) s ->
    forall batch, d.via e = some batch ->
      e.calls = batch.script ++ batch.after /\ Helpers.Owns s batch.inputs /\
      Helpers.AtCalls limit s batch.steps /\
      Helpers.Applied limit s batch.inputs batch.outputs batch.script /\
      (Helpers.Quiet (batch.script.filter Resource.memory) ->
        forall t, Helpers.MemoryRun limit s batch.script t ->
          Helpers.Delta batch.inputs batch.outputs s t)

theorem Holds.framed {p : Program} {d : Spec} (h : Holds p d) : FramedCalls d := by
  intro e m pre path limit s prefixRun batch chosen
  let .intro script (.intro live (.intro fits links)) :=
    h.poolSafety.ready e m pre path limit s prefixRun batch chosen
  have overall := Helpers.Footprint.meaning (cs := batch.script) links.frame
  exact .intro script (.intro live (.intro (links.atCalls limit live fits)
    (.intro (overall.2 limit s live fits) (fun quiet => (overall.1 quiet limit s live).2))))

end Gnosis.Verifier.Stream.ProtocolLoop
