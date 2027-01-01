import Verifier.OptionIteration

/-! Execute the checked ML option loop for an arbitrary successful
reference parse. The cursor points at the unconsumed suffix. A slot
for a value option points to the bytes of its last argument. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View entry)

def Sized (argv : View) := fits argv /\ forall w, List.Mem w argv.words -> w.length + 2 < 2^63

structure Remaining (argv : View) (off : Nat) (xs : List Arg) : Prop where
  count : off + xs.length = argv.words.length
  words : argv.words.drop off = xs

variable {argv : View} {off k : Nat} {x : Arg} {xs : List Arg}
  {opts : Options} {s : Symbol} {ss : List Symbol} {r : Result} {vs ws : Values}

theorem Remaining.next (h : Remaining argv off (x :: xs)) : Remaining argv (off+1) xs := by
  refine .mk (by have := h.count; simp at this; omega) ?_
  rw [<- List.drop_drop, h.words]
  rfl

theorem Remaining.index (h : Remaining argv off (x :: xs)) (size : Sized argv) :
    0 < (Int32.ofNat (off+1)).toInt /\ (Int32.ofNat (off+1)).toInt <= argv.words.length /\
    entry argv (Int32.ofNat (off+1)).toInt = x := by
  have eq := h.count
  simp only [List.length_cons] at eq
  have small := size.1
  unfold fits at small
  rw [Int32.toInt_ofNat_of_lt (by omega)]
  refine .intro (by omega) (.intro (by omega) ?_)
  have atIndex := congrArg List.head? h.words
  rw [List.head?_drop] at atIndex
  simp [entry, atIndex]; omega

def aligned (opts : Options) (xs : List Arg) (ss : List Symbol) (k : Nat) :=
  match ss with
  | [] => k = 0
  | _ :: _ => exists x tail, xs = x :: tail /\ (classify opts x).drop k = ss

theorem pending (h : aligned opts (x :: xs) (s :: ss) k) :
    (classify opts x).drop k = s :: ss := by
  let .intro _ (.intro _ (.intro eq ok)) := h
  cases eq
  exact ok

theorem room (size : Sized argv) (h : Remaining argv off (x :: xs))
    (seen : aligned opts (x :: xs) (s :: ss) k) :
    xs.length + 1 < 2^31 /\ k+2 < 2^63 /\
      (classify opts (entry argv (Int32.ofNat (off+1)).toInt)).drop k = s :: ss := by
  have n := h.count
  simp only [List.length_cons] at n
  have size' := size.1
  unfold fits at size'
  have live := pending seen
  rw [(h.index size).2.2]
  have small := size.2 x (List.mem_of_mem_drop (i := off) (by rw [h.words]; exact .head _))
  have bound : (classify opts x).length <= x.length + 1 := by
    unfold classify
    split <;> simp
    all_goals omega
  have inside := congrArg List.length live
  simp at inside
  exact .intro (by omega) (.intro (by omega) live)

def recent (key : String) : List Hit -> Option (Option Arg)
  | [] => none
  | (name, arg) :: rest =>
    match recent key rest with
    | none => if key = name then some arg else none
    | some v => some v

def Holds (argv : View) (arg : Option Arg) (idx : Int32) :=
  0 < idx.toInt /\ idx.toInt <= argv.words.length /\
    forall word, arg = some word -> entry argv idx.toInt = word

def Tracks (argv : View) (vs : Values) (hits : List Hit) (ws : Values) :=
  forall name, match recent name hits with
  | none => ws name = vs name
  | some arg => Holds argv arg (ws name)

theorem Tracks.push {n : String} {v : Option Arg} {i : Int32} {hits : List Hit}
    (ok : Tracks argv (record vs n i) hits ws) (valid : Holds argv v i) :
    Tracks argv vs ((n,v) :: hits) ws := by
  intro key
  have old := ok key
  rw [recent]
  cases h : recent key hits <;> rw [h] at old
  . rw [old, record]
    by_cases same : key = n
    . simpa [same] using valid
    . simp [same]
  . exact old

theorem Tracks.absent {hits : List Hit} (ok : Tracks argv vs hits ws) {key : String}
    (no : forall h, List.Mem h hits -> Not (h.1 = key)) : ws key = vs key := by
  have miss : recent key hits = none := by
    clear ok
    induction hits with
    | nil => rfl
    | cons h rest ih =>
      cases h
      simp [recent, ih (fun z m => no z (.tail _ m)), Ne.symm (no _ (.head _))]
  have found := ok key
  rw [miss] at found
  exact found

theorem bump (off n k : Nat) :
    (atWord off (n+1) k).next .takeOne = atWord (off+1) n 0 := by
  simp [Cursor.next, Cursor.bump, atWord, Int32.ofNat_add]

theorem twice (off n k : Nat) :
    (atWord off (n+2) k).next .takeTwo = atWord (off+2) n 0 := by
  change ((atWord off (n+1+1) k).next .takeOne).next .takeOne = _
  rw [bump, bump]

theorem shift (off n k : Nat) :
    (atWord off n k).next .continueCluster = atWord off n (k+1) := by
  simp [Cursor.next, atWord, Int64.ofNat_add]

private theorem finish (off n k : Nat) :
    (atWord off (n+1) k).next .stop = finished (off+1) n 1 := by
  simp [Cursor.next, Cursor.bump, atWord, finished, Int32.ofNat_add]

variable {li ls lb lp : String} {p : Program} {base : EvalEnv}

theorem one (l : Layout opts) (v : Verified li ls lb lp) (keys : Keys)
    (size : Sized argv) (start : Remaining argv off (x :: xs))
    (here : aligned opts (x :: xs) (s :: ss) k) {act : Action}
    (choice : policy s.1 (look ss xs) = act) (ok : Not (act = .reject)) :
    let c := atWord off (xs.length+1) k
    Path p argv (step opts keys v.lib.body) (state opts base c vs)
      (state opts base (c.next act) (remember s c vs)) := by
  have bound := room size start here
  rw [<- choice] at ok
  have h := iteration (p := p) (base := base) (vs := vs) l v keys off
    bound.1 bound.2.1 bound.2.2 ok
  dsimp only at h
  rw [choice] at h
  exact h

/-- From any aligned cursor, execute all remaining iterations. The
final cursor and slot observations depend on the reference parse. -/
theorem parseLoop (l : Layout opts) (v : Verified li ls lb lp) (keys : Keys)
    (size : Sized argv) (parse : Parsed opts xs ss r)
    (start : Remaining argv off xs) (here : aligned opts xs ss k) (vs : Values) :
    exists pos ws, Tracks argv vs r.hits ws /\
      Path p argv (loop opts keys v.lib.body) (state opts base (atWord off xs.length k) vs)
        (state opts base (finished (argv.words.length - r.operands.length) r.operands.length pos) ws) := by
  induction parse generalizing off k vs with
  | empty =>
    change k = 0 at here
    have e : argv.words.length = off := by simpa using start.count.symm
    subst k
    refine .intro 1 (.intro vs (.intro (fun _ => rfl) ?_))
    rw [e]
    exact empty l off keys _
  | @load x xs r _ ih =>
    change k = 0 at here
    subst k
    apply ih start _ vs
    have ne := classify_nonempty opts x
    unfold aligned
    cases h : classify opts x with
    | nil => rfl
    | cons y ys => exact .intro x (.intro xs (.intro rfl h))
  | @leave x xs =>
    have eq : argv.words.length - (x :: xs).length = off := by have := start.count; omega
    have h := one (p := p) (base := base) (vs := vs) l v keys size start here
      (act := .leave) rfl (by decide)
    refine .intro (Int64.ofNat (k+1)) (.intro vs (.intro (fun _ => rfl) ?_))
    dsimp only
    rw [eq]
    exact again l rfl h (exit l keys _ rfl)
  | @stop x xs =>
    have eq : argv.words.length - xs.length = off+1 := by have := start.next.count; omega
    have h := one (p := p) (base := base) (vs := vs) l v keys size start here
      (act := .stop) rfl (by decide)
    dsimp only at h
    rw [finish] at h
    refine .intro 1 (.intro vs (.intro (fun _ => rfl) ?_))
    dsimp only
    rw [eq]
    exact again l rfl h (exit l keys _ rfl)
  | @flag x xs name r _ ih =>
    have h := one (p := p) (base := base) (vs := vs) l v keys size start here
      (act := .takeOne) (by cases xs <;> rfl) (by decide)
    dsimp only at h
    rw [bump] at h
    let .intro pos (.intro ws (.intro tracked path)) :=
      ih start.next (k := 0) rfl (record vs name (Int32.ofNat (off+1)))
    have valid := start.index size
    exact .intro pos (.intro ws (.intro
      (tracked.push (.intro valid.1 (.intro valid.2.1 (by intro _ eq; cases eq)))) (again l rfl h path)))
  | @cluster x xs name y ys r _ ih =>
    have h := one (p := p) (base := base) (vs := vs) l v keys size start here
      (act := .continueCluster) rfl (by decide)
    dsimp only at h
    rw [shift] at h
    have next : aligned opts (x :: xs) (y :: ys) (k+1) := by
      refine .intro x (.intro xs (.intro rfl ?_))
      rw [<- List.drop_drop, pending here]
      rfl
    let .intro pos (.intro ws (.intro tracked path)) :=
      ih start next (record vs name (Int32.ofNat (off+1)))
    have valid := start.index size
    exact .intro pos (.intro ws (.intro
      (tracked.push (.intro valid.1 (.intro valid.2.1 (by intro _ eq; cases eq)))) (again l rfl h path)))
  | @value x word xs name r _ ih =>
    have eq : (atWord off (xs.length+2) k).index + 1 = Int32.ofNat (off+2) := by
      simp [atWord, Int32.ofNat_add, Int32.add_assoc]
    have changeSlot : remember (.value,name) (atWord off (xs.length+2) k) vs =
        record vs name (Int32.ofNat (off+2)) := by simp [remember, eq]
    have stepRun := one (p := p) (base := base) (vs := vs) l v keys size start here
      (act := .takeTwo) rfl (by decide)
    dsimp only [List.length_cons] at stepRun
    rw [twice, changeSlot] at stepRun
    let .intro pos (.intro ws (.intro tracked path)) :=
      ih start.next.next (k := 0) rfl (record vs name (Int32.ofNat (off+2)))
    have valid := start.next.index size
    exact .intro pos (.intro ws (.intro
      (tracked.push (.intro valid.1 (.intro valid.2.1 (by intro w eq; cases eq; exact valid.2.2))))
      (again l rfl stepRun path)))

end Gnosis.Verifier.Cli.OptionCode
