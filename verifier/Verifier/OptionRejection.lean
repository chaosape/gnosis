import Verifier.OptionPosition

/-! A rejection has an exact offending word, a live argv index, and
all option slots set by the prefix before that word or cluster member. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (Command)
open Gnosis.Libraries.Arguments (View entry)

variable {argv : View} {off k : Nat} {xs : List Arg} {ss : List Symbol} {opts : Options}
  {li ls lb lp : String} {p : Program} {base : EvalEnv} {f : Fault}

structure Offense (argv : View) (opts : Options) (f : Fault) where
  cursor : Cursor
  key : Int64
  matchesKey : Key opts f.item key
  live : 0 < cursor.index.toInt
  word : entry argv cursor.index.toInt = f.word

def Offense.env (o : Offense argv opts f) (base : EvalEnv) (ws : Values) :=
  failed opts base o.cursor ws o.key f.ahead

theorem rejectLoop (l : Layout opts) (v : Verified li ls lb lp) (keys : Keys)
    (size : Sized argv) (parse : Rejected opts xs ss f)
    (start : Remaining argv off xs) (here : aligned opts xs ss k) (vs : Values) :
    exists (o : Offense argv opts f) (ws : Values),
      StopsAt opts xs ss off o.cursor.index /\ Tracks argv vs f.hits ws /\
      Path p argv (loop opts keys v.lib.body) (state opts base (atWord off xs.length k) vs)
        (o.env base ws) := by
  induction parse generalizing off k vs with
  | @bad x xs sym more reject =>
    have bound := room size start here
    let .intro key (.intro hit path) := refused (p := p) (base := base) (vs := vs) l v keys
      off bound.1 bound.2.1 bound.2.2 reject
    have live := start.index size
    exact .intro (.mk (atWord off (xs.length+1) k) key hit live.1 live.2.2)
      (.intro vs (.intro (.bad reject) (.intro (fun _ => rfl) path)))
  | @load x xs f _ ih =>
    change k = 0 at here
    subst k
    have next : aligned opts (x :: xs) (classify opts x) 0 := by
      unfold aligned
      cases h : classify opts x with
      | nil => rfl
      | cons y ys => exact .intro x (.intro xs (.intro rfl h))
    let .intro pos (.intro ws (.intro atIndex rest)) := ih start next vs
    exact .intro pos (.intro ws (.intro (.load atIndex) rest))
  | @flag x xs name f _ ih =>
    have h := one (p := p) (base := base) (vs := vs) l v keys size start here
      (act := .takeOne) (by cases xs <;> rfl) (by decide)
    dsimp only at h
    rw [bump] at h
    let .intro pos (.intro ws (.intro atIndex (.intro tracked path))) :=
      ih start.next (k := 0) rfl (record vs name (Int32.ofNat (off+1)))
    have valid := start.index size
    exact .intro (.mk pos.cursor pos.key pos.matchesKey pos.live pos.word)
      (.intro ws (.intro (.flag atIndex) (.intro
        (tracked.push (.intro valid.1 (.intro valid.2.1 (by intro _ eq; cases eq)))) (again l rfl h path))))
  | @cluster x xs name y ys f _ ih =>
    have h := one (p := p) (base := base) (vs := vs) l v keys size start here
      (act := .continueCluster) rfl (by decide)
    dsimp only at h
    rw [shift] at h
    have next : aligned opts (x :: xs) (y :: ys) (k+1) := by
      refine .intro x (.intro xs (.intro rfl ?_))
      rw [<- List.drop_drop, pending here]
      rfl
    let .intro pos (.intro ws (.intro atIndex (.intro tracked path))) :=
      ih start next (record vs name (Int32.ofNat (off+1)))
    have valid := start.index size
    exact .intro (.mk pos.cursor pos.key pos.matchesKey pos.live pos.word)
      (.intro ws (.intro (.cluster atIndex) (.intro
        (tracked.push (.intro valid.1 (.intro valid.2.1 (by intro _ eq; cases eq)))) (again l rfl h path))))
  | @value x word xs name f _ ih =>
    have eq : (atWord off (xs.length+2) k).index + 1 = Int32.ofNat (off+2) := by
      simp [atWord, Int32.ofNat_add, Int32.add_assoc]
    have changeSlot : remember (.value,name) (atWord off (xs.length+2) k) vs =
        record vs name (Int32.ofNat (off+2)) := by simp [remember, eq]
    have stepRun := one (p := p) (base := base) (vs := vs) l v keys size start here
      (act := .takeTwo) rfl (by decide)
    dsimp only [List.length_cons] at stepRun
    rw [twice, changeSlot] at stepRun
    let .intro pos (.intro ws (.intro atIndex (.intro tracked path))) :=
      ih start.next.next (k := 0) rfl (record vs name (Int32.ofNat (off+2)))
    have valid := start.next.index size
    exact .intro (.mk pos.cursor pos.key pos.matchesKey pos.live pos.word)
      (.intro ws (.intro (.value atIndex) (.intro
        (tracked.push (.intro valid.1 (.intro valid.2.1 (by intro w eq; cases eq; exact valid.2.2))))
        (again l rfl stepRun path))))

end Gnosis.Verifier.Cli.OptionCode
