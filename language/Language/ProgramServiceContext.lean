import Language.ProgramContext

namespace Gnosis.Language.ProgramMachine.Linear

open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic
open ApiCorrespondence


/-- The footprint of a typed event. Reads require and reissue a fact.
Idle RNG denotes the interface with no allocated handle. -/
inductive Uses : Option Event -> Context -> Context -> Prop where
  | silent : Uses none [] []
  | openRng (n h) : Uses (some (.rngOpen n h)) [rng none] [rng h]
  | draw (h r) : Uses (some (.draw h r)) [rng (some h)] [rng (some h)]
  | close (h r) : Uses (some (.rngClose h r)) [rng (some h)] [rng none]
  | alloc (p issued) : Uses (some (.alloc (some p))) [allocator p.id issued]
      [allocator (p.id + 1) (p.id :: issued), cell p.id .raw]
  | denied (k issued) : Uses (some (.alloc none)) [allocator k issued] [allocator k issued]
  | writeValue (p x) : Uses (some (.storeValue p x)) [cell p.id .raw] [cell p.id (.value x)]
  | writeNext (p q x) : Uses (some (.storeNext p q)) [cell p.id (.value x)]
      [cell p.id (.ready x q)]
  | readValue (p x) (v : Node) (seen : v.value? = some x) :
      Uses (some (.loadValue p x)) [cell p.id v] [cell p.id v]
  | readNext (p q) (v : Node) (seen : v.next? = some q) :
      Uses (some (.loadNext p q)) [cell p.id v] [cell p.id v]
  | release (p v) : Uses (some (.release p)) [cell p.id v] []
  | write (bs r n old) (accepted : acceptedPrefix bs r = some n) :
      Uses (some (.stdoutWrite bs r)) [stdout old] [stdout (old ++ bs.take n)]

private theorem changeCell {id : Nat} {f : Node -> Option Node} {xs ys : Heap}
    (h : apiUpdateNode id f xs = some ys) :
    exists a b, f a = some b /\ Replace [cell id a] [cell id b] (cells xs) (cells ys) := by
  induction xs generalizing ys with
  | nil => cases h
  | cons kv xs ih =>
    cases kv with
    | mk k node =>
      by_cases eq : k = id
      . subst k
        cases act : f node with
        | none => simp [apiUpdateNode, act] at h
        | some new =>
          simp [apiUpdateNode, act] at h
          subst ys
          exact .intro node (.intro new (.intro act (.intro (cells xs) (.intro .rfl .rfl))))
      . cases act : apiUpdateNode id f xs with
        | none => simp [apiUpdateNode, eq, act] at h
        | some tail =>
          simp [apiUpdateNode, eq, act] at h
          subst ys
          let .intro a (.intro b (.intro ok r)) := ih act
          exact .intro a (.intro b (.intro ok (r.left [cell k node])))

private theorem removeCell {id : Nat} {xs ys : Heap} (h : apiRemoveNode id xs = some ys) :
    exists v, Replace [cell id v] [] (cells xs) (cells ys) := by
  induction xs generalizing ys with
  | nil => cases h
  | cons kv xs ih =>
    cases kv with
    | mk k node =>
      by_cases eq : k = id
      . subst k
        simp [apiRemoveNode] at h
        subst ys
        exact .intro node (.intro (cells xs) (.intro .rfl .rfl))
      . cases act : apiRemoveNode id xs with
        | none => simp [apiRemoveNode, eq, act] at h
        | some tail =>
          simp [apiRemoveNode, eq, act] at h
          subst ys
          let .intro v r := ih act
          exact .intro v (r.left [cell k node])

private theorem readCell {id k : Nat} {xs : Heap} {v : Node}
    (h : xs.find? (fun entry => entry.1 == id) = some (k, v)) :
    Replace [cell id v] [cell id v] (cells xs) (cells xs) := by
  have found := List.find?_some h
  have eq : k = id := beq_iff_eq.mp found
  subst k
  let .intro l (.intro r same) := List.append_of_mem (List.mem_of_find?_eq_some h)
  rw [same]
  simp only [cells, List.map_append, List.map_cons]
  exact ((Replace.exactChange [cell id v] _).right (cells r)).left (cells l)

def header (s : ApiState) := [allocator s.nextId s.used, rng s.openRng, stdout s.stdout]

theorem serviceChange {s t : ApiState} {e : Event} (step : ApiStep s e t) :
    exists u v, Uses (some e) u v /\ Replace u v (services s) (services t) := by
  cases step with
  | openSuccess h _ closed =>
    refine .intro _ (.intro _ (.intro (.openRng h (some h)) ?_))
    unfold services
    rw [closed]
    exact ((Replace.exactChange [rng none] [rng (some h)]).right
      (stdout s.stdout :: cells s.heap)).left [allocator s.nextId s.used]
  | openFailure r _ closed =>
    refine .intro _ (.intro _ (.intro (.openRng r none) ?_))
    unfold services
    rw [closed]
    exact ((Replace.exactChange [rng none] [rng none]).right
      (stdout s.stdout :: cells s.heap)).left [allocator s.nextId s.used]
  | draw h r opened =>
    refine .intro _ (.intro _ (.intro (.draw h r) ?_))
    unfold services
    rw [opened]
    exact ((Replace.exactChange [rng (some h)] [rng (some h)]).right
      (stdout s.stdout :: cells s.heap)).left [allocator s.nextId s.used]
  | close h r opened =>
    refine .intro _ (.intro _ (.intro (.close h r) ?_))
    unfold services
    rw [opened]
    exact ((Replace.exactChange [rng (some h)] [rng none]).right
      (stdout s.stdout :: cells s.heap)).left [allocator s.nextId s.used]
  | allocFailure =>
    exact .intro _ (.intro _ (.intro (.denied s.nextId s.used)
      (.intro (rng s.openRng :: stdout s.stdout :: cells s.heap) (.intro .rfl .rfl))))
  | allocSuccess p eq _ _ =>
    refine .intro _ (.intro _ (.intro (.alloc p s.used)
      (.intro (rng s.openRng :: stdout s.stdout :: cells s.heap) ?_)))
    have move : ([rng s.openRng, stdout s.stdout] ++ cell p.id .raw :: cells s.heap).Perm
        (cell p.id .raw :: ([rng s.openRng, stdout s.stdout] ++ cells s.heap)) :=
      List.perm_middle
    rw [eq] at move
    rw [eq]
    exact .intro .rfl (.cons _ move)
  | storeValue p x _ ok =>
    let .intro a (.intro b (.intro acted r)) := changeCell ok
    cases a <;> simp at acted
    subst b
    exact .intro _ (.intro _ (.intro (.writeValue p x) (r.left (header s))))
  | storeNext p q _ ok =>
    let .intro a (.intro b (.intro acted r)) := changeCell ok
    cases a <;> simp at acted
    subst b
    exact .intro _ (.intro _ (.intro (.writeNext p q _) (r.left (header s))))
  | release p _ ok =>
    let .intro a r := removeCell ok
    exact .intro _ (.intro _ (.intro (.release p a) (r.left (header s))))
  | loadValue p x a _ hit seen =>
    exact .intro _ (.intro _ (.intro (.readValue p x a seen) ((readCell hit).left (header s))))
  | loadNext p q a _ hit seen =>
    exact .intro _ (.intro _ (.intro (.readNext p q a seen) ((readCell hit).left (header s))))
  | stdoutWrite bs r n _ ok =>
    exact .intro _ (.intro _ (.intro (.write bs r n s.stdout ok)
      (((Replace.exactChange [stdout s.stdout] [stdout (s.stdout ++ bs.take n)]).right
        (cells s.heap)).left [allocator s.nextId s.used, rng s.openRng])))

end Gnosis.Language.ProgramMachine.Linear
