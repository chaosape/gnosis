import Verifier.ApiBinding

/-! A complete service history is matched against a typed external
model independently of how the program and its proof were produced. -/
namespace Gnosis.Verifier.ApiTheory
open Gnosis.Language (StreamCall)
open Gnosis.Prover.Reasoning
open Gnosis.Verifier.Stream

variable {api : Spec} {binding : String}

namespace External

def Allows (link : External api binding) (s : String) (calls : List StreamCall) :=
  exists es t, es.map link.call = calls.map some /\ Trace api.model s es t

/-- Work backwards, retaining all states that allow the suffix and
finish in a state satisfying the specified postcondition. -/
def pre (link : External api binding) (calls : List StreamCall) (post : String -> Bool) :=
  calls.reverse.foldl (fun dst c =>
    let sources := (api.model.edges.filter fun e =>
      link.call e.event == some c && dst e.dst).map Edge.src
    fun s => sources.contains s) post

theorem pre_iff (link : External api binding) (s : String) (calls : List StreamCall)
    (post : String -> Bool) :
    link.pre calls post s = true <-> exists es t,
      es.map link.call = calls.map some /\ Trace api.model s es t /\ post t = true := by
  induction calls generalizing s with
  | nil =>
    constructor
    . exact fun h => .intro [] (.intro s (.intro rfl (.intro (.nil _) h)))
    . intro ok
      let .intro es (.intro t (.intro same (.intro path done))) := ok
      cases es with
      | nil => cases path; exact done
      | cons => contradiction
  | cons c cs ih =>
    have eq : link.pre (c :: cs) post s = true <-> exists e, List.Mem e api.model.edges /\
        link.call e.event = some c /\ link.pre cs post e.dst = true /\ e.src = s := by
      simp only [pre, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.contains_iff_mem, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq, and_assoc]
      rfl
    rw [eq]
    constructor
    . intro ok
      let .intro e (.intro hit (.intro call (.intro rest start))) := ok
      let .intro es (.intro t (.intro same (.intro path done))) := (ih _).mp rest
      rw [<- start]
      exact .intro (e.event :: es) (.intro t (.intro (by simp [call,same])
        (.intro (.cons (.intro e.name hit) path) done)))
    . intro ok
      let .intro es (.intro t (.intro same (.intro path done))) := ok
      cases path with
      | nil => contradiction
      | @cons _ u _ e tail step rest =>
        let .intro k hit := step
        simp only [List.map_cons, List.cons.injEq] at same
        exact .intro (.mk k s e u) (.intro hit (.intro same.1
          (.intro ((ih u).mpr (.intro tail (.intro t (.intro same.2 (.intro rest done))))) rfl)))

def accepts (link : External api binding) (s : String) (calls : List StreamCall) :=
  link.pre calls (fun _ => true) s

theorem accepts_iff (link : External api binding) (s : String) (calls : List StreamCall) :
    link.accepts s calls = true <-> link.Allows s calls := by
  simp [accepts, pre_iff, Allows]

end External

/-- Change the interpretation of each selected premise from P to
P and Q, then reuse the submitted R derivations. In particular an
implication or a disjunction keeps its original logical structure. -/
def extendFacts {A : Type} {P Q : A -> Prop} (t : Ground.Theory A)
    (check : (a : A) -> P a -> Except String (PLift (Q a))) :
    (ctx : Context) -> Ground.Supported (t.meaning P) ctx ->
    Except String (PLift (Ground.Supported (t.meaning fun a => P a /\ Q a) ctx))
  | [], _ => .ok (.up (fun _ h => nomatch h))
  | (name,.atom i) :: tail, known => do
    have h : t.meaning P i := known _ (.head _)
    match ix : t.atoms[i]? with
    | none => throw "unbound execution premise"
    | some (_,a) =>
      have hp : P a := by unfold Ground.Theory.meaning at h; rw [ix] at h; exact h
      let .up hq <- (check a hp).mapError (fun msg => s!"fact '{name}': {msg}")
      let .up rest <- extendFacts t check tail (fun _ m => known _ (.tail _ m))
      return .up (by
        intro e hit
        cases hit with
        | head =>
          change t.meaning _ i
          unfold Ground.Theory.meaning
          rw [ix]
          exact .intro hp hq
        | tail _ hit => exact rest _ hit)
  | _ :: _, _ => .error "expected an atomic execution premise"

end Gnosis.Verifier.ApiTheory
