import Verifier.SessionDerivation

/-! Layer-specific eliminators for proofs of the R session judgment.
In other layers the motive is true. Retain the actual R proof of each
child, so that a caller can use a different motive for an inner loop. -/
namespace Gnosis.Verifier.Stream.Copy.Protocol
variable {cap off i n : Nat} {idx fd : Int32} {cs tail : Calls}
  {bs out pending : Data} {r : Result}

private theorem descend (P : Node -> Prop) {a : Node} (h : Proves a)
    (root : forall {f x}, Base f x -> P x)
    (step : forall {f x y}, Next f x y -> Proves y -> P y -> P x)
    (join : forall {x y z}, Join x y z -> Proves y -> P y -> Proves z -> P z -> P x) :
    P a := by
  have stable : Stable (fun x => Proves x /\ P x) :=
    { empty := fun e => .intro e.proves (root e)
      blocked := fun e => .intro e.proves (root e)
      emit := fun e b => .intro (e.proves b.1) (step e b.1 b.2)
      fault := fun e b => .intro (e.proves b.1) (step e b.1 b.2)
      join := fun e b c => .intro (e.proves b.1 c.1) (join e b.1 b.2 c.1 c.2) }
  exact (h.induct stable).2

abbrev Drains (off : Nat) (bs : Data) (cs tail : Calls) (out pending : Data) :=
  Proves (.drain off bs cs tail out pending)
abbrev Reading (cap : Nat) (i fd : Int32) (cs tail : Calls) (r : Result) :=
  Proves (.reads cap i fd cs tail r)
abbrev Single (cap i : Nat) (cs tail : Calls) (r : Result) :=
  Proves (.input cap i cs tail r)
abbrev Sequence (cap i n : Nat) (cs tail : Calls) (r : Result) :=
  Proves (.inputs cap i n cs tail r)
abbrev Admitted (cap n : Nat) (cs : Calls) (r : Result) :=
  Proves (.session cap n cs r)

theorem drainInduction {off : Nat} {bs : Data} {cs tail : Calls} {out pending : Data}
    {motive : forall off bs cs tail out pending,
      Drains off bs cs tail out pending -> Prop}
    (h : Drains off bs cs tail out pending)
    (done : forall off tail, motive _ _ _ _ _ _ (Base.done off tail).proves)
    (stop : forall {off : Nat} {bs : Data} {tail : Calls} {r : Int64}
      (pos : bs.length > 0) (bad : r <= 0),
      motive _ _ _ _ _ _ (Base.stop (off := off) (tail := tail) pos bad).proves)
    (step : forall {off k : Nat} {bs : Data} {cs tail out pending}
      (pos : 0 < k) (le : k <= bs.length)
      (sub : Drains (off+k) (bs.drop k) cs tail out pending),
      motive _ _ _ _ _ _ sub ->
      motive _ _ _ _ _ _ ((Next.step (off := off) pos le).proves sub)) :
    motive off bs cs tail out pending h := by
  have aux := descend (fun
    | .drain o b xs ys u v => forall d, motive o b xs ys u v d
    | _ => True) h
  refine aux ?_ ?_ ?_ h
  . intro _ _ e
    cases e with
    | done => intro _; exact done _ _
    | stop pos bad => intro _; exact stop pos bad
    | _ => trivial
  . intro _ _ _ e sub ih
    cases e with
    | step pos le => intro _; exact step pos le sub (ih sub)
    | _ => trivial
  . intro _ _ _ e _ _ _ _
    cases e <;> trivial

private theorem start : Proves origin := (Base.done 0 []).proves

theorem readInduction {motive : forall cs tail r, Reading cap idx fd cs tail r -> Prop}
    (h : Reading cap idx fd cs tail r)
    (eof : forall tail, motive _ _ _ (Base.eof cap idx fd tail).proves)
    (error : forall tail, motive _ _ _ ((Next.error cap idx fd tail).proves start))
    (abort : forall {bs : Data} {cs tail out pending}
      (pos : 0 < bs.length) (le : bs.length <= cap) (ne : Not (pending = []))
      (d : Drains 0 bs cs tail out pending),
      motive _ _ _ ((Next.abort pos le ne).proves d))
    (more : forall {bs : Data} {cs mid tail out r}
      (pos : 0 < bs.length) (le : bs.length <= cap) (d : Drains 0 bs cs mid out [])
      (sub : Reading cap idx fd mid tail r), motive _ _ _ sub ->
      motive _ _ _ ((Join.more pos le).proves d sub)) :
    motive cs tail r h := by
  have aux := descend (fun
    | .reads k i f xs ys u => k = cap -> i = idx -> f = fd -> forall d, motive xs ys u d
    | _ => True) h
  refine aux ?_ ?_ ?_ rfl rfl rfl h
  . intro _ _ e
    cases e with
    | eof => intro eq ei ef _; subst_vars; exact eof _
    | _ => trivial
  . intro _ _ _ e sub _
    cases e with
    | error => intro eq ei ef _; subst_vars; exact error _
    | abort pos le ne => intro eq ei ef _; subst_vars; exact abort pos le ne sub
    | _ => trivial
  . intro _ _ _ e sub _ rest ih
    cases e with
    | more pos le =>
      intro eq ei ef _
      subst_vars
      exact more pos le sub rest (ih rfl rfl rfl rest)
    | _ => trivial

theorem inputCases {motive : forall i cs tail r, Single cap i cs tail r -> Prop}
    (h : Single cap i cs tail r)
    (stdin : forall {cs tail r} (sub : Reading cap 0 0 cs tail r),
      motive _ _ _ _ (Next.stdin.proves sub))
    (missing : forall {i : Nat} (tail) (pos : 0 < i),
      motive _ _ _ _ ((Next.missing tail pos).proves start))
    (file : forall {i : Nat} {cs tail r} {fd : Int32} (pos : 0 < i) (ok : 0 <= fd)
      (sub : Reading cap (Int32.ofNat i) fd cs (closeFile fd 0 :: tail) r),
      motive _ _ _ _ ((Next.file pos ok).proves sub))
    (closeError : forall {i : Nat} {cs tail r} {fd : Int32} (pos : 0 < i) (ok : 0 <= fd)
      (sub : Reading cap (Int32.ofNat i) fd cs (closeFile fd (-1) :: report (Int32.ofNat i) :: tail) r),
      motive _ _ _ _ ((Next.closeError pos ok).proves sub)) :
    motive i cs tail r h := by
  have aux := descend (fun
    | .input k j xs ys u => k = cap -> forall d, motive j xs ys u d
    | _ => True) h
  refine aux ?_ ?_ ?_ rfl h
  . intro _ _ e
    cases e <;> trivial
  . intro _ _ _ e sub _
    cases e with
    | stdin => intro eq _; subst cap; exact stdin sub
    | missing _ pos => intro eq _; subst cap; exact missing _ pos
    | file pos ok => intro eq _; subst cap; exact file pos ok sub
    | closeError pos ok => intro eq _; subst cap; exact closeError pos ok sub
    | _ => trivial
  . intro _ _ _ e _ _ _ _
    cases e <;> trivial

theorem inputsInduction {motive : forall i n cs tail r, Sequence cap i n cs tail r -> Prop}
    (h : Sequence cap i n cs tail r)
    (done : forall i tail, motive _ _ _ _ _ (Base.doneInputs cap i tail).proves)
    (stop : forall {i n cs tail r} (sub : Single cap i cs tail r) (bad : r.stopped = true),
      motive _ _ _ _ _ ((Next.stop (n := n) bad).proves sub))
    (next : forall {i n cs mid tail a b} (sub : Single cap i cs mid a) (ok : a.stopped = false)
      (rest : Sequence cap (i+1) n mid tail b), motive _ _ _ _ _ rest ->
      motive _ _ _ _ _ ((Join.next ok).proves sub rest)) :
    motive i n cs tail r h := by
  have aux := descend (fun
    | .inputs k j m xs ys u => k = cap -> forall d, motive j m xs ys u d
    | _ => True) h
  refine aux ?_ ?_ ?_ rfl h
  . intro _ _ e
    cases e with
    | doneInputs => intro _ _; exact done _ _
    | _ => trivial
  . intro _ _ _ e sub _
    cases e with
    | stop bad => intro eq _; subst cap; exact stop sub bad
    | _ => trivial
  . intro _ _ _ e sub _ rest ih
    cases e with
    | next keep => intro eq _; subst cap; exact next sub keep rest (ih rfl rest)
    | _ => trivial

theorem sessionCases {n : Nat}
    {motive : forall cs r, Admitted cap n cs r -> Prop}
    (h : Admitted cap n cs r)
    (noMemory : motive _ _ ((Next.noMemory cap n).proves start))
    (stdin : forall {cs r} (z : n = 0) (sub : Sequence cap 0 1 cs [release] r),
      motive _ _ ((Next.initial z).proves sub))
    (files : forall {cs r} (pos : n > 0) (sub : Sequence cap 1 n cs [release] r),
      motive _ _ ((Next.files pos).proves sub)) :
    motive cs r h := by
  have aux := descend (fun
    | .session k count xs u => k = cap -> count = n -> forall d, motive xs u d
    | _ => True) h
  refine aux ?_ ?_ ?_ rfl rfl h
  . intro _ _ e
    cases e <;> trivial
  . intro _ _ _ e sub _
    cases e with
    | noMemory => intro eq _ _; subst cap; exact noMemory
    | initial z => intro eq en _; subst cap n; exact stdin z sub
    | files pos => intro eq en _; subst cap n; exact files pos sub
    | _ => trivial
  . intro _ _ _ e _ _ _ _
    cases e <;> trivial

end Gnosis.Verifier.Stream.Copy.Protocol
