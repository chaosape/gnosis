import Libraries.Memory.Lifetime
import Libraries.Api.Composition

namespace Gnosis.Libraries.Memory

namespace Allocator

open Api Object
open Services (vector)

/-- Requests contain no proposed answer. The target limit is fixed for
the whole history. A rejected request has no successful transition. -/
inductive Request where
  | malloc (n : Nat)
  | calloc (count width : Nat)
  | free (p : Address)
  | realloc (p : Address) (n : Nat)
  | read (p : Address) (n : Nat)
  | write (p : Address) (bytes : List UInt8)
  deriving DecidableEq, Repr

inductive Reply where
  | done
  | address (p : Address)
  | bytes (bs : List UInt8)
  deriving DecidableEq, Repr

abbrev Record := Prod Request Reply

def allocated (r : Prod Heap Address) := (r.1, Reply.address r.2)

def perform (limit : Nat) (h : Heap) : Request -> Option (Prod Heap Reply)
  | .malloc n => (malloc limit h n).map allocated
  | .calloc c w => (calloc limit h c w).map allocated
  | .free p => (free h p).map (fun t => (t, .done))
  | .realloc p n => (realloc limit h p n).map allocated
  | .read p n => (Memory.read h p n).map (fun bs => (h, .bytes bs))
  | .write p bs => (write h p bs).map (fun t => (t, .done))

def replay (limit : Nat) : Heap -> List Record -> Option Heap
  | h, [] => some h
  | h, (op, expected) :: rest => do
    let (t, actual) <- perform limit h op
    if actual = expected then replay limit t rest else none

theorem replay_cons (limit : Nat) (h t : Heap) (op : Request) (r : Reply) (es : List Record) :
    replay limit h ((op,r) :: es) = some t <->
      exists u, perform limit h op = some (u,r) /\ replay limit u es = some t := by
  cases eq : perform limit h op with
  | none => simp [replay, eq]
  | some result =>
    cases result with
    | mk u actual =>
      by_cases ok : actual = r <;> simp [replay, eq, ok]

theorem changed {limit h t op r} (ok : perform limit h op = some (t,r)) :
    Change limit h t := by
  cases op <;> simp only [perform, Option.map_eq_some_iff] at ok
  all_goals
    let .intro x (.intro success eq) := ok
    cases eq
    first | exact .allocate success | exact .zero success | exact .release success
          | exact .resize success | exact .store success | exact .unchanged _

theorem historyChanges {limit h t es} (ok : replay limit h es = some t) :
    Changes limit h t := by
  induction es generalizing h with
  | nil => cases ok; exact .done _
  | cons pair es ih =>
    cases pair
    let .intro u (.intro first rest) := (replay_cons ..).mp ok
    exact .cons (changed first) (ih rest)

def entry : Option Bytes -> Data
  | none => .leaf
  | some xs => .fork .leaf (encode xs)

def heap (h : Heap) := vector entry h

def address (p : Address) := Data.fork (natCode p.id) (natCode p.offset)

def request : Request -> Data
  | .malloc n => taggedCode 0 (natCode n)
  | .calloc c w => taggedCode 1 (.fork (natCode c) (natCode w))
  | .free p => taggedCode 2 (address p)
  | .realloc p n => taggedCode 3 (.fork (address p) (natCode n))
  | .read p n => taggedCode 4 (.fork (address p) (natCode n))
  | .write p bs => taggedCode 5 (.fork (address p) (encode (initialized bs)))

/-- Read results carry plain bytes, in the same order and format used
by stream events. Initialization markers belong to storage. -/
def payload (bs : List UInt8) := vector (fun b : UInt8 => natCode b.toNat) bs

def reply : Reply -> Data
  | .done => .leaf
  | .address p => taggedCode 0 (address p)
  | .bytes vs => taggedCode 1 (payload vs)

def answer (t : Heap) (r : Reply) := Data.fork (heap t) (reply r)
def record (e : Record) := Data.fork (request e.1) (reply e.2)

private theorem num_inj {i j} (eq : natCode i = natCode j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> first | rfl | cases eq
  | succ i ih =>
    cases j with
    | zero => cases eq
    | succ j => exact congrArg Nat.succ (ih (Data.fork.inj eq).2)

private theorem payload_inj {xs ys} (eq : payload xs = payload ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases eq
  | cons a xs ih =>
    cases ys with
    | nil => cases eq
    | cons b ys =>
      have parts := Data.fork.inj eq
      have same : a = b := UInt8.toNat_inj.mp (num_inj parts.1)
      rw [same, ih parts.2]

theorem heap_inj {s t} (eq : heap s = heap t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> first | rfl | cases eq
  | cons a s ih =>
    cases t with
    | nil => cases eq
    | cons b t =>
      have parts := Data.fork.inj eq
      rw [ih parts.2]
      have head := parts.1
      cases a <;> cases b <;> first | rfl | cases head |
        rw [encodeInjective (Data.fork.inj head).2]

theorem reply_inj {r s} (eq : reply r = reply s) : r = s := by
  cases r <;> cases s <;> first | rfl | (solve | cases eq) | skip
  . have both := Data.fork.inj (Data.fork.inj eq).2
    congr 1
    exact Address.mk.injEq .. |>.mpr (.intro (num_inj both.1) (num_inj both.2))
  . exact congrArg Reply.bytes (payload_inj (Data.fork.inj eq).2)

theorem answer_inj {h t r s} (eq : answer h r = answer t s) : h = t /\ r = s :=
  .intro (heap_inj (Data.fork.inj eq).1) (reply_inj (Data.fork.inj eq).2)

end Allocator

end Gnosis.Libraries.Memory
