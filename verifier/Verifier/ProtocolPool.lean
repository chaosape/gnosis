import Verifier.SymbolicLoop
import Verifier.HelperEffect

/-! Compact layouts for callers. Each position is an issued identity.
A retired position cannot be reused. The checker never builds a
payload of the declared allocation size. -/
namespace Gnosis.Verifier.Stream.Pool
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO
open Statement.Buffers (release request)
open Symbolic.Resource (memory Transfer transfer_iff)

abbrev Shape := List (Option Nat)

def Fits (sh : Shape) (i : Nat) :=
  0 < i && (sh[i-1]?.join).isSome

theorem live {s : Device} {sh : Shape} (eq : layout s.heap = sh) {i : Nat}
    (hit : Fits sh i) : exists old, lookup s.heap i = some old := by
  subst sh
  cases i with
  | zero => contradiction
  | succ i =>
    simp [Fits,layout,List.getElem?_map] at hit
    rw [lookup]
    cases h : s.heap[i]? with
    | none => simp [h] at hit
    | some x => cases x <;> simp_all

def Follows (cap : Nat) (a : Shape) (cs : Calls) (b : Shape) :=
  forall limit, cap <= limit -> forall s : Device, layout s.heap = a ->
    forall src, exists t, Api.Path (Delivered src limit) s (cs.filter memory) t /\ layout t.heap = b

variable {cap : Nat} {a b c : Shape} {cs ds : Calls}

theorem Follows.append (x : Follows cap a cs b) (y : Follows cap b ds c) :
    Follows cap a (cs ++ ds) c := by
  intro limit room s shape src
  let .intro t (.intro first eq) := x limit room s shape src
  let .intro u (.intro last out) := y limit room t eq src
  rw [List.filter_append]
  exact .intro u (.intro (joinPath first last) out)

theorem Follows.reuse {pre post : Helpers.Handles}
    (rule : Helpers.Footprint pre (cs.filter memory) post)
    (sizes : (cs.filter memory).all (Helpers.sized a))
    (owns : pre.all (Fits a)) (eq : (cs.filter memory).foldl updateLayout a = b) :
    Follows cap a cs b := by
  intro limit _ s shape src
  have fits : Helpers.Fits s (cs.filter memory) := by rw [Helpers.Fits,shape]; exact sizes
  let .intro t path := (rule.effect limit s
    (fun i m => live shape (List.all_eq_true.mp owns i m)) fits).1 src
  exact .intro t (.intro path (by rw [pathLayout (plain path),shape,eq]))

private def Enabled (cap : Nat) (a : Shape) (e : StreamCall) :=
  forall limit, cap <= limit -> forall s : Device, layout s.heap = a ->
    forall src, exists t, Delivered src limit s e t

private def available (cap : Nat) (a : Shape) (e : StreamCall) :
    Except String (PLift (Enabled cap a e)) := do
  match he : e with
  | .mk .newBuffer [.i64 size] (.i64 id) =>
    let n := size.toInt.toNat
    if good : 0 < n /\ n < 2^63 /\ Int64.ofNat n = size then
      if refused : id = -1 then
        return .up (by
          intro limit _ s _ _
          rw [he,refused]
          exact .intro _ (.intro (.buffer (.refused .rfl .rfl)) (by intro h; cases h)))
      if ready : n <= cap /\ a.length + 1 < 2^63 /\ id = Int64.ofNat (a.length + 1) then
        return .up (by
          intro limit room s shape _
          rw [he,<- good.2.2,ready.2.2]
          have len : s.heap.length = a.length := by simpa [layout] using congrArg List.length shape
          refine .intro {s with heap := s.heap ++ [some (List.replicate n none)]}
            (.intro (.buffer (.alloc good.2.1 ready.2.1 good.1
              ((Language.Memory.transition_iff .rfl .rfl).mpr ?_))) (by intro h; cases h))
          simp [Allocator.perform,malloc,issue,next,Allocator.allocated,len,Nat.le_trans ready.1 room])
    throw "invalid buffer size, capacity or fresh identity"
  | .mk .freeBuffer [.i64 id] .unit =>
    let i := id.toInt.toNat
    if good : i < 2^63 /\ Int64.ofNat i = id /\ Fits a i then
      return .up (by
        intro limit _ s shape _
        rw [he,<- good.2.1]
        exact .intro _ (.intro (Helpers.liveRelease good.1 (live shape good.2.2)) (by intro h; cases h)))
    throw s!"release of unowned or stale buffer {id}"
  | .mk .read [.i32 fd,.i64 handle,.i64 size] (.i64 r) =>
    let i := handle.toInt.toNat
    let n := size.toInt.toNat
    let k := r.toInt.toNat
    if bounds : i < 2^63 /\ Int64.ofNat i = handle /\ n < 2^63 /\
        Int64.ofNat n = size /\ 0 < n /\ 0 < i /\ n <= (a[i-1]?.join).getD 0 then
      if response : k <= n /\ (r = Int64.ofNat k \/ k = 0 /\ r = -1) then
        return .up (by
          intro limit _ s shape src
          let .intro hi (.intro ei (.intro hn (.intro en (.intro pos fits)))) := bounds
          rw [he,<- ei,<- en]
          exact deliver src fd hi hn pos (ready shape fits pos) response.1 response.2)
      throw "invalid streamRead count"
    throw "streamRead needs a live buffer and a positive size within its allocation"
  | _ => throw "unsupported memory operation in buffer pool"

private def replay (cap : Nat) (a : Shape) : (xs : Calls) ->
    Except String (PLift (forall limit, cap <= limit -> forall s : Device, layout s.heap = a ->
      forall src, exists t, Api.Path (Delivered src limit) s xs t))
  | [] => .ok (.up (fun _ _ s _ _ => .intro s (.nil _)))
  | e :: xs => do
    let .up head <- available cap a e
    let .up tail <- replay cap (updateLayout a e) xs
    return .up (by
      intro limit room s shape src
      let .intro u first := head limit room s shape src
      let .intro t rest := tail limit room u (by rw [stepLayout first.1,shape]) src
      exact .intro t (.cons first rest))

def check (cap : Nat) (a : Shape) (cs : Calls) (b : Shape) :
    Except String (PLift (Follows cap a cs b)) := do
  let .up run <- replay cap a (cs.filter memory)
  if eq : (cs.filter memory).foldl updateLayout a = b then
    return .up (by
      intro limit room s shape src
      let .intro t path := run limit room s shape src
      exact .intro t (.intro path (by rw [pathLayout (plain path),shape,eq])))
  throw "incorrect buffer layout at boundary"

def Accounted (limit : Nat) (cs : Calls) :=
  (exists t, Transfer limit cs t) /\
  (forall t, Transfer limit cs t -> forall i, lookup t.heap i = none) /\
  ReadEffects limit cs /\
  forall src, exists t, Transfer limit cs t /\
    Api.Path (Delivered src limit) {} (cs.filter memory) t

theorem clean (ok : Follows cap [] cs b) (clear : b.all Option.isNone)
    (limit : Nat) (room : cap <= limit) : Accounted limit cs := by
  let .intro t (.intro path last) := ok limit room {} rfl .zeros
  refine .intro (.intro t ((transfer_iff ..).mpr (plain path))) (.intro ?_ (.intro (effects limit cs) ?_))
  case refine_2 =>
    intro src
    let .intro u (.intro actual _) := ok limit room {} rfl src
    exact .intro u (.intro ((transfer_iff ..).mpr (plain actual)) actual)
  intro u h i
  have same : layout u.heap = b := by
    rw [pathLayout ((transfer_iff ..).mp h), <- pathLayout (plain path),last]
  rw [<- same] at clear
  cases i with
  | zero => rfl
  | succ i =>
    rw [lookup]
    cases eq : u.heap[i]? with
    | none => rfl
    | some x =>
      have empty := List.all_eq_true.mp clear _ (List.mem_map_of_mem (List.mem_of_getElem? eq))
      cases x with
      | none => rfl
      | some => contradiction

end Gnosis.Verifier.Stream.Pool

namespace Gnosis.Verifier.Stream.Helpers
open Gnosis.Language Symbolic

structure Use where
  key : String
  pre : Handles
  post : Handles
  script : Calls
  actuals : Actuals := []
  deriving DecidableEq

structure Rule (p : Program) where
  call : CallRule p
  pre : Handles
  post : Handles
  framed : Footprint pre (call.script.filter Resource.memory) post

abbrev Rules (p : Program) := List (Rule p)

end Gnosis.Verifier.Stream.Helpers
