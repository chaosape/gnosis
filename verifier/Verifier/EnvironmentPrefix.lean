import Verifier.EnvironmentProgress

/-! Read and accepted bytes are independent projections of event labels.
A rejected write leaves a lost suffix. A prefix that ends in the middle
of a write still has a live suffix. -/
namespace Gnosis.Verifier.Stream.Copy.Environment

def input : Event -> Data
  | .mk _ (.read bs) => bs
  | _ => []

def output : Event -> Data
  | .mk _ (.write bs) => bs
  | _ => []

def lost : Event -> Data
  | .mk _ (.stop bs) => bs
  | _ => []

def live : State -> Data
  | .writing _ _ x xs => x :: xs
  | .diagnostic _ next => live next
  | _ => []

private def Cleanup : State -> Prop
  | .done | .freeing | .closing _ 0 _ => True
  | .diagnostic _ next => Cleanup next
  | _ => False

variable {cap n : Nat} {s t u : State} {e : Event} {es : List Event}

private theorem cleanupStep (h : Step cap s e t) (endPhase : Cleanup s) :
    Cleanup t /\ input e = [] /\ output e = [] /\ lost e = [] := by
  cases h with
  | @closed i n fd | @closeError i n fd =>
    cases n with
    | zero => exact .intro trivial (.intro rfl (.intro rfl rfl))
    | succ => contradiction
  | report | free => exact .intro endPhase (.intro rfl (.intro rfl rfl))
  | _ => contradiction

private theorem finished (h : Cleanup s) : live s = [] := by
  induction s with
  | diagnostic _ _ ih => exact ih h
  | _ => first | rfl | contradiction

private theorem quiet (h : Run cap s es t) (endPhase : Cleanup s) :
    es.flatMap input = [] /\ es.flatMap output = [] /\ es.flatMap lost = [] /\ live t = [] := by
  induction h with
  | nil =>
    exact .intro rfl (.intro rfl (.intro rfl (finished endPhase)))
  | cons step _ ih =>
    let .intro good (.intro i (.intro o l)) := cleanupStep step endPhase
    let .intro a (.intro b (.intro c d)) := ih good
    simp [i, o, l, a, b, c, d]

private theorem stopped (src : InputRef) : Cleanup (.diagnostic 0 (finish src true)) := by
  cases src <;> trivial

theorem Run.observations (h : Run cap s es t) :
    (result es).received = es.flatMap input /\ (result es).accepted = es.flatMap output /\
      (result es).pending = es.flatMap lost := by
  induction h with
  | nil => exact .intro rfl (.intro rfl rfl)
  | cons step more ih =>
    cases step with
    | @blocked src _ _ _ _ _ =>
      let .intro a (.intro b (.intro c _)) := quiet more (stopped src)
      simp [result, Effect.apply, a, b, c, input, output, lost]
    | _ => simp [result, Effect.apply, Result.push, Result.fault, ih.1, ih.2.1, ih.2.2, input, output, lost]

private theorem liveFiles (i n : Nat) : live (files i n) = [] := by cases n <;> rfl
private theorem liveEnd (src : InputRef) : live (finish src false) = [] := by cases src <;> rfl
private theorem liveFlush (src : InputRef) (off : Nat) (bs : Data) :
    live (flush src off bs) = bs := by cases bs <;> rfl

theorem Run.conservation (h : Run cap s es t) :
    live s ++ es.flatMap input = es.flatMap output ++ (es.flatMap lost ++ live t) := by
  induction h with
  | nil => simp
  | cons step more ih =>
    cases step with
    | @blocked src _ _ _ _ _ =>
      let .intro a (.intro b (.intro c d)) := quiet more (stopped src)
      simp [a,b,c,d,live,input,output,lost]
    | @sent src off x xs k _ _ =>
      rw [liveFlush] at ih
      simp only [List.flatMap_cons, input, output, lost, List.nil_append, live]
      rw [List.append_assoc, <- ih, <- List.append_assoc, List.take_append_drop]
    | _ => simpa [live, input, output, lost, liveFiles, liveEnd] using ih

theorem Run.balance (h : Run cap (.start n) es t) :
    es.flatMap output ++ (es.flatMap lost ++ live t) = es.flatMap input :=
  h.conservation.symm

theorem volume_eq (es : List Event) : bytes es = (es.flatMap input).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | mk _ effect => cases effect <;> simp [bytes, volume, input, ih]

end Gnosis.Verifier.Stream.Copy.Environment
