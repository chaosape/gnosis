import Verifier.PhysicalWitness

/-! A field-level machine for the buffer_free traversal. The head
variable is a separate location. Each other location is the physical
base address of the header containing its id and next fields. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links
open Gnosis.Runtime.Registry Gnosis.Language
open Gnosis.Runtime.Window (Block)

abbrev Location := Option Nat
abbrev Cell := Prod Nat Nat
abbrev Store := Location -> Option Cell

def slots (a : Layout) (xs : Chain) : List Location :=
  xs.map (fun node => some (a node.1))

def head (a : Layout) : Chain -> Nat
  | [] => 0
  | (i,_) :: _ => a i

def Models (a : Layout) (m : Store) (loc : Location) (owner : Nat) : Chain -> Prop
  | [] => m loc = some (owner,0)
  | (i,_) :: xs => m loc = some (owner,a i) /\ a i > 0 /\
      Models a m (some (a i)) i xs

structure Update where
  link : Location
  owner : Nat
  victim : Nat
  successor : Nat

/-- Search only through physical fields. Neither the symbolic list nor
the token-to-address layout is an input to this algorithm. -/
def find (m : Store) (token : Nat) : Nat -> Location -> Option Update
  | 0,_ => none
  | fuel+1,link => do
    let (owner,p) <- m link
    if p = 0 then return <- none
    let (k,q) <- m (some p)
    if token = k then return .mk link owner p q
    find m token fuel (some p)

def Update.commit (u : Update) (m : Store) : Store := fun loc =>
  if loc = some u.victim then none else
  if loc = u.link then some (u.owner,u.successor) else m loc

variable {a : Layout} {m n : Store} {loc : Location} {owner token : Nat} {xs : Chain}
  {b : Block} {s t : State} {limit : Nat} {c : StreamCall}

theorem Models.first (h : Models a m loc owner xs) : m loc = some (owner,head a xs) := by
  cases xs with
  | nil => exact h
  | cons x xs => exact h.1

theorem Models.frame (h : Models a m loc owner xs)
    (agree : forall j, List.Mem j (loc :: slots a xs) -> n j = m j) :
    Models a n loc owner xs := by
  induction xs generalizing loc owner with
  | nil => exact (agree loc (.head _)).trans h
  | cons x xs ih =>
    exact .intro ((agree loc (.head _)).trans h.1)
      (.intro h.2.1 (ih h.2.2 (fun j hit => agree j (.tail _ hit))))

def encode (a : Layout) (loc : Location) (owner : Nat) : Chain -> Store
  | [] => fun p => if p = loc then some (owner,0) else none
  | (i,_) :: xs =>
    let tail := encode a (some (a i)) i xs
    fun p => if p = loc then some (owner,a i) else tail p

theorem encode_ok (distinct : (loc :: slots a xs).Nodup)
    (positive : forall x, List.Mem x xs -> 0 < a x.1) :
    Models a (encode a loc owner xs) loc owner xs := by
  induction xs generalizing loc owner with
  | nil => simp [Models,encode]
  | cons x xs ih =>
    let .mk i d := x
    have nd := List.nodup_cons.mp distinct
    refine .intro (by simp [encode]) (.intro (positive _ (.head _)) ?_)
    apply (ih nd.2 (fun y hit => positive _ (.tail _ hit))).frame
    intro j hit
    have diff : Not (j = loc) := by intro eq; subst j; exact nd.1 hit
    simp [encode,diff]

theorem splice (path : Models a m loc owner xs) (distinct : (loc :: slots a xs).Nodup)
    (hit : lookup token xs = some b) :
    exists u, find m token xs.length loc = some u /\ u.victim = a token /\
      List.Mem u.link (loc :: slots a xs) /\ List.Mem (some u.victim) (slots a xs) /\
      Not (u.link = some u.victim) /\ m u.link = some (u.owner,u.victim) /\
      m (some u.victim) = some (token,u.successor) /\
      Models a (u.commit m) loc owner (edit token none xs) := by
  induction xs generalizing loc owner with
  | nil => cases hit
  | cons x xs ih =>
    let .mk i d := x
    have nd := List.nodup_cons.mp distinct
    have nonnull := Nat.ne_of_gt path.2.1
    have next := path.2.2.first
    by_cases same : token = i
    . subst token
      let u := Update.mk loc owner (a i) (head a xs)
      have diff : Not (loc = some (a i)) := by
        intro eq
        exact nd.1 (by rw [eq]; exact .head _)
      refine .intro u (.intro ?_ (.intro rfl (.intro (.head _) (.intro (.head _)
        (.intro diff (.intro path.1 (.intro next ?_)))))))
      . simp [find,path.1,next,nonnull,u]
      rw [edit,ite_eq_left rfl]
      have changed : u.commit m loc = some (owner,head a xs) := by
        simp [Update.commit,u,diff]
      cases xs with
      | nil => exact changed
      | cons y ys =>
        have tail := path.2.2.2.2
        refine .intro changed (.intro path.2.2.2.1 (tail.frame ?_))
        intro j mem
        have other : Not (j = some (a i)) := by
          intro eq
          subst j
          exact (List.nodup_cons.mp nd.2).1 mem
        have away : Not (j = loc) := by
          intro eq
          subst j
          exact nd.1 (.tail _ mem)
        simp [Update.commit,u,other,away]
    . rw [lookup,ite_eq_right same] at hit
      let .intro u (.intro found (.intro victim (.intro link (.intro removed
        (.intro diff (.intro src (.intro dst valid))))))) := ih path.2.2 nd.2 hit
      refine .intro u (.intro ?_ (.intro victim (.intro (.tail _ link) (.intro (.tail _ removed)
        (.intro diff (.intro src (.intro dst ?_)))))))
      . simp [find,path.1,next,nonnull,same,found]
      rw [edit,ite_eq_right same]
      have away : Not (loc = u.link) := by intro eq; exact nd.1 (by rw [eq]; exact link)
      have other : Not (loc = some u.victim) := by
        intro eq
        exact nd.1 (by rw [eq]; exact .tail _ removed)
      exact .intro (by simp [Update.commit,away,other,path.1]) (.intro path.2.1 valid)

theorem present (nd : (xs.map Prod.fst).Nodup) (mem : List.Mem (token,b) xs) :
    lookup token xs = some b := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    let .mk i d := x
    cases mem with
    | head => simp [lookup]
    | tail _ found =>
      have ne : Not (token = i) := by
        intro eq
        subst i
        exact (List.nodup_cons.mp nd).1 (show List.Mem token (xs.map Prod.fst) from List.mem_map_of_mem (f := Prod.fst) found)
      rw [lookup,ite_eq_right ne]
      exact ih (List.nodup_cons.mp nd).2 found

private theorem separate (h : Placed a s) (nd : (xs.map Prod.fst).Nodup)
    (inside : forall x, List.Mem x xs -> List.Mem x s.nodes) :
    (slots a xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    let .mk i d := x
    have split := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr (.intro ?_ (ih split.2 (fun _ hit => inside _ (.tail _ hit))))
    intro clash
    let .intro y (.intro hit eq) := List.mem_map.mp clash
    let .mk j e := y
    have same : a j = a i := Option.some.inj eq
    have ne : Not (i = j) := by
      intro eq
      subst j
      exact split.1 (show List.Mem i (xs.map Prod.fst) from List.mem_map_of_mem (f := Prod.fst) hit)
    exact h.apart i d j e (present h.tokens.1 (inside _ (.head _)))
      (present h.tokens.1 (inside _ (.tail _ hit))) ne (a i)
      (by unfold region headerSize; omega) (by unfold region headerSize; omega)

theorem initialStore (h : Placed a s) :
    Models a (encode a none 0 s.nodes) none 0 s.nodes := by
  apply encode_ok
  . refine List.nodup_cons.mpr (.intro ?_ (separate h h.tokens.1 (fun _ mem => mem)))
    simp [slots]
  . intro x mem
    exact (h.fits x.1 x.2 (present h.tokens.1 mem)).nonnull

/-- A successful free writes one incoming pointer and retires one
header. The payload theorem uses the very same placement. The store
can have arbitrary unrelated cells. -/
theorem free (h : Placed a s) (link : Models a m none 0 s.nodes)
    (move : step limit s (.free token) = some (c,t)) :
    exists u b, find m token s.nodes.length none = some u /\
      u.victim = a token /\ m u.link = some (u.owner,u.victim) /\
      m (some u.victim) = some (token,u.successor) /\
      u.commit m u.link = some (u.owner,u.successor) /\
      u.commit m (some u.victim) = none /\
      (forall j, Not (j = u.link) -> Not (j = some u.victim) -> u.commit m j = m j) /\
      Models a (u.commit m) none 0 t.nodes /\ Placed a t /\ Live s token b /\
      (forall ptr x, Readable a t ptr x <-> Readable a s ptr x /\ Not (region u.victim b ptr)) := by
  have distinct : (none :: slots a s.nodes).Nodup := by
    exact List.nodup_cons.mpr (.intro (by simp [slots]) (separate h h.tokens.1 (fun _ mem => mem)))
  let .intro b (.intro hit (.intro placed (.intro bytes _))) := freed h move
  let .intro u (.intro found (.intro victim (.intro _ (.intro _
    (.intro diff (.intro src (.intro dst valid))))))) := splice link distinct hit
  refine .intro u (.intro b (.intro found (.intro victim (.intro src (.intro dst
    (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro placed (.intro hit ?_)))))))))))
  . simp [Update.commit,diff]
  . simp [Update.commit]
  . intro j left right
    simp [Update.commit,left,right]
  . simp [step,Option.bind_eq_some_iff] at move
    rw [<- move.2.2.2]
    exact valid
  . rw [victim]
    exact bytes

end Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links
