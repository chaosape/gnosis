import Verifier.PointerLinks
import Language.MemoryLayout

/-! A little-endian image of the registry's incoming links. The head
object holds one pointer. A live node has next at offset 0 and id at
offset 8. The rest of the bytes are opaque to unlink. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes
open Gnosis.Runtime.Registry Gnosis.Language
open Gnosis.Language.Memory (little little_length little_roundTrip number)
open Gnosis.Runtime.Window (Block)

abbrev Image := Location -> Option (List UInt8)

def minimum : Location -> Nat
  | none => 8
  | some _ => headerSize

def owner (loc : Location) (tail : List UInt8) :=
  if loc.isSome then number (tail.take 8) else 0

def load (loc : Location) (bs : List UInt8) : Option Cell :=
  if minimum loc <= bs.length then some (owner loc (bs.drop 8), number (bs.take 8))
  else none

def inspect (h : Image) : Store := fun loc => (h loc).bind (load loc)

def pack (loc : Location) (v : Cell) : List UInt8 :=
  little 8 v.2 ++ if loc.isSome then little 8 v.1 ++ List.replicate (headerSize - 16) 0 else []

theorem roundTrip {loc : Location} {k p : Nat} (id : k < 2^64)
    (fits : p < 2^64) (head : loc = none -> k = 0) :
    load loc (pack loc (k,p)) = some (k,p) := by
  have ptr := little_roundTrip (n := p) (k := 8) fits
  have token := little_roundTrip (n := k) (k := 8) id
  cases loc with
  | none =>
    simp [pack, load, owner, minimum, little_length, ptr, head rfl,
      List.take_of_length_le (show (little 8 p).length <= 8 by simp [little_length])]
  | some a =>
    have take (n : Nat) (tail : List UInt8) :
        (little 8 n ++ tail).take 8 = little 8 n := by
      exact List.take_left' (little_length 8 n)
    have drop (n : Nat) (tail : List UInt8) :
        (little 8 n ++ tail).drop 8 = tail := by
      exact List.drop_left' (little_length 8 n)
    simp [pack, load, owner, minimum, headerSize, little_length, take, drop, ptr, token]

variable {a : Layout} {m : Store} {loc : Location} {xs : Chain}
  {s t : State} {limit token : Nat} {c : StreamCall} {h : Image}

def initial (a : Layout) (xs : Chain) : Image := fun j => (encode a none 0 xs j).map (pack j)

private theorem packChain (bound : forall x, List.Mem x xs -> x.1 < 2^64 /\ a x.1 < 2^64)
    (k : Nat) (small : k < 2^64) (head : loc = none -> k = 0) (j : Location) :
    ((encode a loc k xs j).map (pack j)).bind (load j) = encode a loc k xs j := by
  induction xs generalizing k loc with
  | nil =>
    by_cases same : j = loc
    . subst j
      simpa [encode] using roundTrip (p := 0) small (by decide) head
    . simp [encode,same]
  | cons x xs ih =>
    let .mk i b := x
    have sizes := bound _ (.head _)
    by_cases same : j = loc
    . subst j
      simpa [encode] using roundTrip small sizes.2 head
    . simpa [encode,same] using
        ih (loc := some (a i)) (fun x mem => bound x (.tail _ mem)) i sizes.1 (by simp)

/-- A nonempty domain of byte realizations. Issued identifiers must
fit in a machine word. Address bounds follow from the placement. -/
theorem initialModels (ok : Placed a s) (issued : s.issued < 2^64) :
    Models a (inspect (initial a s.nodes)) none 0 s.nodes := by
  apply (initialStore ok).frame
  intro j _
  refine packChain ?_ 0 (by decide) (fun _ => rfl) j
  intro x mem
  let .mk i b := x
  have size := (ok.fits i b (present ok.tokens.1 mem)).bounded
  unfold sizeMax at size
  exact .intro (Nat.lt_of_le_of_lt (ok.tokens.2 _ mem).2 issued) (by dsimp; omega)

private theorem fits (xs : List UInt8) (n : Nat) (le : xs.length <= n) :
    number xs < 256^n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,number]
  | succ n ih =>
    rw [Nat.pow_succ]
    cases xs with
    | nil =>
      have := Nat.pow_pos (n := n) (by decide : 0 < 256)
      simp only [number]
      omega
    | cons b bs =>
      have := ih bs (by simpa using le)
      have byte := b.toNat_lt
      rw [number]
      omega

theorem loadBound {k p : Nat} (hit : inspect h loc = some (k,p)) : p < 2^64 := by
  let .intro bs (.intro _ ok) := Option.bind_eq_some_iff.mp hit
  unfold load at ok
  split at ok
  . cases ok
    exact fits _ 8 (by rw [List.length_take]; exact Nat.min_le_left ..)
  . contradiction

/-- The store writes only the first eight bytes. It retains all
remaining header and payload bytes supplied by the caller. -/
def storeNext (p : Nat) (bs : List UInt8) : List UInt8 := little 8 p ++ bs.drop 8

theorem storeLoad {k old p : Nat} {bs : List UInt8} (hit : load loc bs = some (k,old))
    (bound : p < 2^64) :
    load loc (storeNext p bs) = some (k,p) /\
    (storeNext p bs).length = bs.length /\ (storeNext p bs).drop 8 = bs.drop 8 := by
  unfold load at hit
  split at hit
  . rename_i enough
    cases hit
    have lower : 8 <= minimum loc := by cases loc <;> simp [minimum, headerSize]
    have len : (storeNext p bs).length = bs.length := by
      simp only [storeNext,List.length_append,little_length,List.length_drop]
      omega
    have tail : (storeNext p bs).drop 8 = bs.drop 8 := List.drop_left' (little_length ..)
    have word : (storeNext p bs).take 8 = little 8 p := List.take_left' (little_length ..)
    refine .intro ?_ (.intro len tail)
    rw [load, len, ite_eq_left enough, tail, word, little_roundTrip (k := 8) bound]
  . contradiction

def commit (u : Update) (h : Image) : Image := fun j =>
  if j = some u.victim then none else
  if j = u.link then (h j).map (storeNext u.successor) else h j

theorem commit_agrees {u : Update} (src : inspect h u.link = some (u.owner,u.victim))
    (dst : inspect h (some u.victim) = some (token,u.successor)) :
    inspect (commit u h) = u.commit (inspect h) := by
  funext j
  by_cases victim : j = some u.victim
  . simp [inspect,commit,Update.commit,victim]
  by_cases link : j = u.link
  . subst j
    let .intro bs (.intro hit valid) := Option.bind_eq_some_iff.mp src
    have wrote := (storeLoad valid (loadBound dst)).1
    simp [inspect,commit,Update.commit,victim,hit,wrote]
  . simp [inspect,commit,Update.commit,victim,link]

def release (h : Image) (token fuel : Nat) : Option (Prod Update Image) := do
  let u <- find (inspect h) token fuel none
  return (u,commit u h)

structure Released (a : Layout) (s t : State) (token : Nat)
    (h : Image) (u : Update) (out : Image) : Prop where
  victim : u.victim = a token
  dead : out (some u.victim) = none
  retired : lookup token t.nodes = none
  update : exists src dst,
    h u.link = some src /\ out u.link = some dst /\
    load u.link src = some (u.owner,u.victim) /\
    load u.link dst = some (u.owner,u.successor) /\
    dst.length = src.length /\ dst.drop 8 = src.drop 8
  unchanged : forall j, Not (j = u.link) -> Not (j = some u.victim) -> out j = h j
  chain : Models a (inspect out) none 0 t.nodes
  placed : Placed a t
  payload : exists b, Live s token b /\ forall ptr x,
    Readable a t ptr x <-> Readable a s ptr x /\ Not (region u.victim b ptr)

/-- The byte traversal and unlink implement every successful modeled
release for any matching image, with an arbitrary unrelated frame. -/
theorem free (ok : Placed a s) (matchImage : Models a (inspect h) none 0 s.nodes)
    (move : step limit s (.free token) = some (c,t)) :
    exists u out, release h token s.nodes.length = some (u,out) /\
      Released a s t token h u out := by
  let .intro u (.intro b (.intro found (.intro victim (.intro src (.intro dst
    (.intro wrote (.intro dead (.intro _ (.intro chain (.intro placed (.intro live bytes))))))))))) :=
    Links.free ok matchImage move
  have diff : Not (u.link = some u.victim) := by
    intro eq
    rw [eq,dead] at wrote
    contradiction
  refine .intro u (.intro (commit u h) (.intro (by simp [release,found])
    (.mk victim (by simp [commit]) ?_ ?_ ?_ ?_ placed (.intro b (.intro live bytes)))))
  . simp [step,Option.bind_eq_some_iff] at move
    rw [<- move.2.2.2]
    exact (change ok.tokens.1 live none token).trans (by simp)
  . let .intro data (.intro hit valid) := Option.bind_eq_some_iff.mp src
    exact .intro data (.intro (storeNext u.successor data) (.intro hit
      (.intro (by simp [commit,diff,hit]) (.intro valid (storeLoad valid (loadBound dst))))))
  . intro j a b
    simp [commit,a,b]
  . rw [commit_agrees src dst]
    exact chain

private theorem absent {k : Nat} (path : Models a m loc k xs)
    (miss : lookup token xs = none) (fuel : Nat) : find m token fuel loc = none := by
  induction xs generalizing k loc fuel with
  | nil =>
    have cell := path.first
    cases fuel <;> simp [find,cell,head]
  | cons pair xs ih =>
    let .mk j b := pair
    by_cases eq : token = j
    . simp [lookup,eq] at miss
    rw [lookup,ite_eq_right eq] at miss
    cases fuel with
    | zero => rfl
    | succ n =>
      have next := path.2.2
      have pos : a j > 0 := path.2.1
      simp [find,path.1, Nat.ne_of_gt pos, next.first, eq, ih next miss n]

theorem Released.noRepeat {u : Update} {out : Image}
    (ok : Released a s t token h u out) (fuel : Nat) :
    release out token fuel = none := by
  simp [release, absent ok.chain ok.retired fuel]

end Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes
