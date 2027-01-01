import Verifier.ServiceSchedule
import Libraries.Api.Frame

/-! A single sequence of labeled transitions accounts for descriptor and
buffer ownership. The observable call history is ordered even when the
resources are rearranged. The frame must fit all intermediate states. -/
namespace Gnosis.Verifier.Stream.Schedule
open Gnosis.Language Gnosis.Libraries WindowAdapter Symbolic.Resource

structure State where
  handles : Handles
  buffers : Linked.State
  trace : Calls

inductive Key where
  | view | supply | history
  | input (fd : Int32)
  | buffer (i : Nat)

inductive Fact where
  | view (count : Nat) (selected : Bool)
  | supply (issued : Nat)
  | history (trace : Calls) (transfers : List Memory.Channel.Event)
  | input
  | buffer (block : Gnosis.Runtime.Window.Block)

abbrev Context := Api.Store Key Fact

def own (s : State) : Context
  | .view => some (.view s.handles.count s.handles.selected)
  | .supply => some (.supply s.buffers.issued)
  | .history => some (.history s.trace s.buffers.history)
  | .input fd => if s.handles.inputs.contains fd then some .input else none
  | .buffer i => (Gnosis.Runtime.Registry.lookup i s.buffers.nodes).map Fact.buffer

def Step (s : State) (c : StreamCall) (t : State) :=
  handle s.handles c = some t.handles /\ OutputTrace.Good c /\
  t.trace = c :: s.trace /\
  if memory c then exists x, Linked.step ceiling s.buffers x = some (c,t.buffers)
  else t.buffers = s.buffers

def Linear := Api.Framed (Api.Store.pcm Key Fact) own Step

theorem frame {a b f af bf : Context} {c : StreamCall} (move : Linear a c b)
    (before : Api.Store.Join a f af) (after : Api.Store.Join b f bf) : Linear af c bf :=
  Api.frame (Api.Store.pcm Key Fact) move before after

theorem framePath {a b f af bf : Context} {cs : Calls}
    (path : Api.Path (fun x c y => Linear x c y /\ exists z, Api.Store.Join y f z) a cs b)
    (before : Api.Store.Join a f af) (after : Api.Store.Join b f bf) :
    Api.Path Linear af cs bf :=
  Api.framePath (Api.Store.pcm Key Fact) path before after

theorem project {s t : State} {cs : Calls} (steps : Api.Path Step s cs t) :
    Api.Path Linear (own s) cs (own t) := by
  induction steps with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (Api.localStep (Api.Store.pcm Key Fact) h) ih

private theorem uncons {x : Command} {xs : List Command} {start stop : Linked.State} {cs : Calls}
    (run : Linked.run ceiling start (x :: xs) = some (cs,stop)) :
    exists c mid tail, cs = c :: tail /\ Linked.step ceiling start x = some (c,mid) /\
      Linked.run ceiling mid xs = some (tail,stop) := by
  cases h : Linked.step ceiling start x with
  | none => simp [Linked.run,h] at run
  | some pair =>
    cases t : Linked.run ceiling pair.2 xs with
    | none => simp [Linked.run,h,t] at run
    | some z =>
      simp [Linked.run,h,t] at run
      exact .intro pair.1 (.intro pair.2 (.intro z.1
        (.intro run.1.symm (.intro rfl (by rw [t,<- run.2])))))

private theorem joint {cs : Calls} {cmds : List Command} {s t : Handles}
    {before after : Linked.State} (hs : cs.foldlM handle s = some t)
    (out : OutputTrace.Valid cs)
    (mem : Linked.run ceiling before cmds = some (cs.filter memory,after)) (trace : Calls) :
    Api.Path Step (.mk s before trace) cs (.mk t after (cs.reverse ++ trace)) := by
  induction cs generalizing cmds s before trace with
  | nil =>
    simp at hs
    subst t
    cases cmds with
    | nil => simp [Linked.run] at mem; subst before; exact .nil _
    | cons x xs =>
      let .intro _ (.intro _ (.intro _ (.intro bad _))) := uncons mem
      simp at bad
  | cons c cs ih =>
    simp only [List.foldlM_cons,bind,Option.bind] at hs
    cases step : handle s c with
    | none => rw [step] at hs; contradiction
    | some mid =>
      rw [step] at hs
      have good := out _ (.head _)
      have rest : OutputTrace.Valid cs := fun _ h => out _ (.tail _ h)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      rw [List.filter_cons] at mem
      split at mem
      . rename_i yes
        cases cmds with
        | nil => simp [Linked.run] at mem
        | cons x xs =>
          let .intro event (.intro b (.intro events (.intro eq (.intro run finished)))) := uncons mem
          let .intro e es := List.cons.inj eq
          subst event
          subst events
          exact .cons (.intro step (.intro good (.intro rfl
            (by simp only [yes,ite_true]; exact .intro x run)))) (ih hs rest finished _)
      . rename_i no
        exact .cons (.intro step (.intro good (.intro rfl (by simp [no])))) (ih hs rest mem _)

def initial (n : Nat) : State := .mk {count := n} {} []

theorem Legal.linear {n : Nat} {cs : Calls} (h : Legal n cs) :
    exists last, Api.Path Step (initial n) cs last /\
      Api.Path Linear (own (initial n)) cs (own last) /\ last.trace = cs.reverse /\
      (forall i, own last (.buffer i) = none) /\ forall fd, own last (.input fd) = none := by
  let .intro t (.intro handles closed) := h.1
  let .intro cmds (.intro final (.intro run empty)) := h.2.2
  have path := joint handles h.2.1.1 run []
  rw [List.append_nil] at path
  refine .intro _ (.intro path (.intro (project path) (.intro rfl (.intro ?_ ?_))))
  . simp [own,empty,Gnosis.Runtime.Registry.lookup]
  . simp [own,closed]

end Gnosis.Verifier.Stream.Schedule
