import Verifier.StreamEnvironment

/-! Reconstruct the big-step session by working backwards from a terminal
environment state. No guarantee about a program is used here. -/
namespace Gnosis.Verifier.Stream.Copy.Environment
open Gnosis.Language

private def Continue (cap i n : Nat) (a : Result) (cs : Calls) (r : Result) :=
  if a.stopped then cs = [release] /\ r = a
  else exists b, Inputs cap (i+2) n cs [release] b /\ r = a.thenDo b

private def After (cap : Nat) (src : InputRef) (a : Result) (cs : Calls) (r : Result) :=
  match src with
  | .stdin => cs = [release] /\ r = a
  | .file i n fd => exists tail,
      (cs = closeFile fd 0 :: tail /\ Continue cap i n a tail r) \/
      (cs = closeFile fd (-1) :: report (Int32.ofNat (i+1)) :: tail /\
        Continue cap i n a.fault tail r)

private def Read (cap : Nat) (src : InputRef) (cs : Calls) (r : Result) :=
  exists mid a, Reads cap src.index src.fd cs mid a /\ After cap src a mid r

private def stopped (out pending : Data) : Result :=
  {accepted := out, pending, failed := true, stopped := true}

private def Write (cap : Nat) (src : InputRef) (off : Nat) (bs : Data) (cs : Calls) (r : Result) :=
  exists tail out pending, Drain off bs cs tail out pending /\
    ((pending = [] /\ exists a, Read cap src tail a /\ r = a.push [] out) \/
      (Not (pending = []) /\ After cap src (stopped out pending) tail r))

private def Future (cap : Nat) : State -> Calls -> Result -> Prop
  | .start n, cs, r => Session cap n cs r
  | .opening i n, cs, r => Inputs cap (i+1) (n+1) cs [release] r
  | .reading src, cs, r => Read cap src cs r
  | .writing src off b bs, cs, r => Write cap src off (b :: bs) cs r
  | .closing i n fd, cs, r => After cap (.file i n fd) {} cs r
  | .diagnostic i s, cs, r =>
    exists tail a, cs = report i :: tail /\ Future cap s tail a /\ r = a.fault
  | .freeing, cs, r => cs = [release] /\ r = {}
  | .done, cs, r => cs = [] /\ r = {}

variable {cap i n off : Nat} {src : InputRef} {cs tail : Calls}
  {a r : Result} {bs : Data} {s t : State} {e : Event}

private theorem Continue.push (h : Continue cap i n a cs r) (x y : Data) :
    Continue cap i n (a.push x y) cs (r.push x y) := by
  unfold Continue at *
  simp only [Result.push] at *
  split at h <;> rename_i flag
  . simp [flag, h.1, h.2]
  . let .intro b (.intro next eq) := h
    simp only [flag]
    exact .intro b (.intro next (by rw [eq]; simp [Result.thenDo, Result.push, List.append_assoc]))

private theorem After.push (h : After cap src a cs r) (x y : Data) :
    After cap src (a.push x y) cs (r.push x y) := by
  cases src with
  | stdin => exact .intro h.1 (congrArg (fun t : Result => t.push x y) h.2)
  | file =>
    let .intro tail options := h
    refine .intro tail ?_
    rcases options with good | bad
    . exact .inl (.intro good.1 (good.2.push x y))
    . exact .inr (.intro bad.1 (bad.2.push x y))

private theorem Continue.fault (h : Continue cap i n a cs r) :
    Continue cap i n a.fault cs r.fault := by
  unfold Continue at *
  simp only [Result.fault]
  split at h <;> rename_i flag
  . simp [flag, h.1, h.2]
  . let .intro b (.intro next eq) := h
    simp only [flag]
    exact .intro b (.intro next (by rw [eq]; rfl))

private theorem After.fault (h : After cap src a cs r) :
    After cap src a.fault cs r.fault := by
  cases src with
  | stdin => exact .intro h.1 (congrArg Result.fault h.2)
  | file =>
    let .intro tail options := h
    refine .intro tail ?_
    rcases options with good | bad
    . exact .inl (.intro good.1 good.2.fault)
    . exact .inr (.intro bad.1 bad.2.fault)

private theorem later (h : Future cap (files i n) cs r) : Inputs cap (i+1) n cs [release] r := by
  cases n with
  | zero =>
    let .intro eq obs := h
    subst cs r
    exact .done _ _
  | succ => exact h

private theorem continuing (h : Future cap (finish src false) cs r) : After cap src {} cs r := by
  cases src <;> exact h

private theorem interrupted (h : Future cap (finish src true) cs r) (pending : Data) :
    After cap src (stopped [] pending) cs (stopped [] pending) := by
  cases src with
  | stdin => exact .intro h.1 rfl
  | file =>
    let .intro tail options := h
    refine .intro tail ?_
    rcases options with good | bad
    . let .intro b (.intro rest _) := good.2
      cases rest
      exact .inl (.intro good.1 (.intro rfl rfl))
    . let .intro b (.intro rest _) := bad.2
      cases rest
      exact .inr (.intro bad.1 (.intro rfl rfl))

private theorem join (one : Input cap (i+1) cs tail a) (next : Continue cap i n a tail r) :
    Inputs cap (i+1) (n+1) cs [release] r := by
  unfold Continue at next
  split at next <;> rename_i flag
  . let .intro eq obs := next
    subst tail r
    exact .stop one flag
  . let .intro b (.intro rest obs) := next
    subst r
    exact .next one (by simpa using flag) rest

private theorem draining (h : Future cap (flush src off bs) cs r) :
    Write cap src off bs cs r := by
  cases bs with
  | cons => exact h
  | nil => exact .intro cs (.intro [] (.intro [] (.intro (.done _ _)
      (.inl (.intro rfl (.intro r (.intro h rfl)))))))

private theorem Write.read (h : Write cap src 0 bs cs r) (pos : 0 < bs.length)
    (fits : bs.length <= cap) :
    Read cap src (receive cap src.fd (Int64.ofNat bs.length) :: cs) (r.push bs []) := by
  let .intro tail (.intro out (.intro pending (.intro drain cases))) := h
  rcases cases with good | bad
  . let .intro emp (.intro next (.intro read eq)) := good
    subst pending r
    let .intro mid (.intro a (.intro later post)) := read
    exact .intro mid (.intro _ (.intro (.more pos fits drain later) (post.push bs out)))
  . exact .intro tail (.intro _ (.intro (.abort pos fits bad.1 drain) (by
      simpa only [Result.push, stopped, List.append_nil, List.nil_append] using bad.2.push bs [])))

private theorem Write.sent {k : Nat} (pos : 0 < k) (le : k <= bs.length)
    (h : Write cap src (off+k) (bs.drop k) cs r) :
    Write cap src off bs (send off bs.length (Int64.ofNat k) :: cs) (r.push [] (bs.take k)) := by
  let .intro tail (.intro out (.intro pending (.intro drain cases))) := h
  refine .intro tail (.intro _ (.intro pending (.intro (.step pos le drain) ?_)))
  rcases cases with good | bad
  . let .intro emp (.intro next (.intro read eq)) := good
    subst r
    exact .inl (.intro emp (.intro next (.intro read (by simp [Result.push, List.append_assoc]))))
  . exact .inr (.intro bad.1 (bad.2.push [] (bs.take k)))

private theorem drained {idx fd : Int32} (h : Reads cap idx fd cs tail a) :
    a.stopped = false -> a.pending = [] := by
  induction h with
  | eof | error => exact fun _ => rfl
  | abort => intro eq; contradiction
  | more _ _ _ _ ih => exact ih

private theorem pull (step : Step cap s e t) (h : Future cap t cs r) :
    Future cap s (e.call :: cs) (e.effect.apply r) := by
  cases step with
  | failed =>
    let .intro tail (.intro a (.intro eq (.intro endPath obs))) := h
    let .intro emp zero := endPath
    subst cs r tail a
    exact Session.noMemory
  | stdin =>
    let .intro mid (.intro a (.intro reads (.intro eq obs))) := h
    subst mid r
    apply Session.stdin rfl
    cases flag : a.stopped with
    | true => exact .stop (.stdin reads) flag
    | false =>
      have last := Inputs.next (.stdin reads) flag (.done _ [release])
      change Inputs cap 0 1 _ [release] a
      have eq : a.thenDo {} = a := by
        have clear := drained reads flag
        cases a
        simp [Result.thenDo, Result.push] at flag clear |-
        exact .intro clear flag
      rw [eq] at last
      exact last
  | paths => exact Session.files (Nat.succ_pos _) h
  | @missing i n =>
    let .intro tail (.intro a (.intro eq (.intro next obs))) := h
    subst cs r
    exact Inputs.next (.missing _ (Nat.succ_pos i)) rfl (later next)
  | opened valid =>
    let .intro mid (.intro a (.intro reads (.intro tail options))) := h
    rcases options with good | bad
    . rw [good.1] at reads
      exact join (.file (Nat.succ_pos _) valid reads) good.2
    . rw [bad.1] at reads
      exact join (.closeError (Nat.succ_pos _) valid reads) bad.2
  | eof => exact Exists.intro cs (.intro {} (.intro (.eof _) (continuing h)))
  | error =>
    let .intro tail (.intro a (.intro eq (.intro later obs))) := h
    subst cs r
    exact Exists.intro tail (.intro _ (.intro (.error _) (continuing later).fault))
  | chunk fits => exact Write.read h (Nat.succ_pos _) fits
  | sent pos le => exact Write.sent pos le (draining h)
  | blocked bad =>
    let .intro tail (.intro a (.intro eq (.intro later _))) := h
    subst cs
    exact Exists.intro tail (.intro [] (.intro _ (.intro (.stop (Nat.succ_pos _) bad)
      (.inr (.intro (by simp) (interrupted later _))))))
  | closed => exact Exists.intro cs (.inl (.intro rfl (.intro r (.intro (later h) rfl))))
  | closeError =>
    let .intro tail (.intro a (.intro eq (.intro next obs))) := h
    subst cs r
    exact Exists.intro tail (.inr (.intro rfl (.intro a (.intro (later next) rfl))))
  | report => exact Exists.intro cs (.intro r (.intro rfl (.intro h rfl)))
  | free =>
    let .intro eq obs := h
    subst cs r
    exact And.intro rfl rfl

private theorem future {es : List Event} (run : Run cap s es t) (done : t = .done) :
    Future cap s (calls es) (result es) := by
  induction run with
  | nil => subst_vars; exact And.intro rfl rfl
  | cons step _ ih => exact pull step (ih done)

theorem Run.session {es : List Event} (run : Run cap (.start n) es .done) :
    Session cap n (calls es) (result es) := future run rfl

theorem Complete.session (h : Complete cap (.start n) cs r) : Session cap n cs r := by
  let .intro es (.intro run (.intro eq obs)) := h
  subst cs r
  exact run.session

end Gnosis.Verifier.Stream.Copy.Environment
