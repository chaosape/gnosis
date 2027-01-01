import Libraries.Output
import Verifier.OutputTrace
import Verifier.ProgramEmbedding

/-! Relate the ordered SL service to all acknowledged output histories.
The reverse direction decodes arbitrary result trees. -/
namespace Gnosis.Verifier.Stream.OutputTrace
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Arguments (word)

def encodeRequest : Request -> Data
  | .report i => Output.report (ApiCode.int32 i)
  | .offer fd bytes r => Output.offer (ApiCode.int32 fd) (ApiCode.int32 r) (word bytes)

def encodeEvent : Event -> Data
  | .report i => Output.report (ApiCode.int32 i)
  | .accepted fd bytes => Output.accepted (ApiCode.int32 fd) (word bytes)

def encode := ApiCode.list encodeEvent

private theorem word_inj {xs ys : Bytes} (h : word xs = word ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      have eq := Data.fork.inj h
      have same : x = y := UInt8.toNat_inj.mp (Scalar.code_inj (Data.fork.inj eq.1).2)
      rw [same, ih eq.2]

theorem encode_inj {xs ys : List Event} (h : encode xs = encode ys) : xs = ys := by
  refine ApiCode.list_injective (encode := encodeEvent) ?_ h
  intro x y eq
  cases x <;> cases y <;> simp only [encodeEvent, Output.report, Output.accepted,
    Data.fork.injEq, and_true, true_and] at eq
  . rw [ApiCode.int32_injective eq.1, word_inj eq.2]
  . cases eq.1
  . cases eq.1
  . rw [ApiCode.int32_injective eq]

private theorem response (bs : Bytes) (r : Int32) (d : Data) :
    ((ApiCode.int32 r = Scalar.signedCode 0 /\ word bs = d) \/
      (ApiCode.int32 r = Scalar.signedCode (-1) /\ Output.Strict (word bs) d)) <->
      exists out, d = word out /\ Outcome bs r out := by
  rw [Output.strict]
  constructor
  . intro h
    rcases h with ok | bad
    . exact .intro bs (.intro ok.2.symm (.inl (.intro (ApiCode.int32_injective (right := 0) ok.1) rfl)))
    let .intro pre (.intro tail (.intro split (.intro ne same))) := bad.2
    exact .intro pre (.intro same (.inr (.intro (ApiCode.int32_injective (right := -1) bad.1)
      (.intro tail (.intro ne split)))))
  . intro h
    let .intro out (.intro same allowed) := h
    rcases allowed with ok | bad
    . rw [ok.1, same, ok.2]
      exact .inl (.intro rfl rfl)
    let .intro tail (.intro ne split) := bad.2
    rw [bad.1]
    exact .inr (.intro rfl (.intro out (.intro tail (.intro split (.intro ne same)))))

def Permitted (qs : List Request) (d : Data) :=
  ApiEmbedding.quoted Output.theory Output.traceSlot (.fork (ApiCode.list encodeRequest qs) d)

theorem decode (qs : List Request) (d : Data) :
    Permitted qs d <-> exists es, d = encode es /\ Path Outcome qs es := by
  rw [Permitted, ApiEmbedding.quoted_iff, Api.adequate]
  change Output.Trace _ _ <-> _
  induction qs generalizing d with
  | nil =>
    rw [ApiCode.list, Output.empty]
    constructor
    . intro eq; exact .intro [] (.intro eq .nil)
    . intro h
      let .intro _ (.intro eq path) := h
      cases path
      exact eq
  | cons q qs ih =>
    cases q with
    | report i =>
      rw [ApiCode.list, encodeRequest, Output.diagnostic]
      constructor
      . intro h
        let .intro rest (.intro eq tail) := h
        let .intro log (.intro same path) := (ih rest).mp tail
        rw [eq, same]
        exact .intro (.report i :: log) (.intro rfl (.report path))
      . intro h
        let .intro _ (.intro eq path) := h
        cases path with
        | @report _ _ es tail =>
          exact .intro (encode es) (.intro eq ((ih _).mpr (.intro es (.intro rfl tail))))
    | offer fd bs r =>
      rw [ApiCode.list, encodeRequest, Output.put]
      constructor
      . intro h
        let .intro out (.intro rest (.intro eq (.intro step tail))) := h
        let .intro pre (.intro payload accepted) := (response bs r out).mp step
        let .intro log (.intro same path) := (ih rest).mp tail
        rw [eq, same, payload]
        exact .intro (.accepted fd pre :: log) (.intro rfl (.offer accepted path))
      . intro h
        let .intro _ (.intro eq path) := h
        cases path with
        | @offer _ _ _ pre _ es step tail =>
          exact .intro (word pre) (.intro (encode es) (.intro eq
            (.intro ((response ..).mpr (.intro pre (.intro rfl step)))
              ((ih _).mpr (.intro es (.intro rfl tail))))))

theorem agreement (qs : List Request) (es : List Event) :
    Permitted qs (encode es) <-> Path Send qs es := by
  rw [decode, Path.exact]
  constructor
  . intro h
    let .intro log (.intro eq path) := h
    rw [encode_inj eq]
    exact path
  exact fun h => .intro es (.intro rfl h)

end Gnosis.Verifier.Stream.OutputTrace
