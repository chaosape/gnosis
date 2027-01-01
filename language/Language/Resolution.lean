import Language.Linking

/-! A successful closed type check identifies the exact definition at
every invocation, including sites in a callee or under a loop. -/
namespace Gnosis.Language.Linking

def Resolved (p : Program) : Stmt -> Prop
  | .invoke t _ _ _ f k =>
    lookupFunction p t.name = some (.mk t.name t.params .i32 f) /\ Resolved p k
  | .bind _ _ k | .local _ _ _ k | .effect _ k => Resolved p k
  | .seq a b | .ite _ a b | .whileDo _ a b => Resolved p a /\ Resolved p b
  | .unresolved => False
  | _ => True

private theorem success {A B : Type} {x : Except String A} {f : A -> Except String B} {b}
    (h : (x >>= f) = .ok b) : exists a, x = .ok a /\ f a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact .intro a (.intro rfl h)

variable {p : Program} {ty : Ty} {s : Stmt} {env : List (Prod String Ty)}

private theorem pair {a b : Except String Unit}
    (h : (a >>= fun _ => b) = .ok ()) : a = .ok () /\ b = .ok () := by
  let .intro _ ok := success h
  exact ok

theorem resolvedStmt (h : checkStmt p ty env s = .ok ()) : Resolved p s := by
  induction s generalizing env <;> simp only [Resolved] <;> rw [checkStmt] at h
  case bind ih =>
    split at h
    . contradiction
    let .intro _ (.intro _ body) := success h
    exact ih body
  . rename_i ih
    split at h
    . contradiction
    let .intro _ (.intro _ body) := success h
    split at body
    . exact ih body
    contradiction
  case effect ih =>
    let .intro _ (.intro _ body) := success h
    exact ih body
  case invoke _ jh =>
    dsimp only at h
    split at h
    . contradiction
    split at h
    . contradiction
    rename_i eq
    simp at eq
    refine .intro eq ?_
    split at h
    . split at h
      . contradiction
      . exact jh (pair h).2
    . exact jh (pair h).2
  case seq ih jh => exact .intro (ih (pair h).1) (jh (pair h).2)
  case unresolved => contradiction
  case ite ih jh =>
    let .intro _ (.intro _ body) := success h
    split at body
    . contradiction
    exact .intro (ih (pair body).1) (jh (pair body).2)
  case whileDo ih jh =>
    let .intro _ (.intro _ body) := success h
    split at body
    . contradiction
    exact .intro (ih (pair body).1) (jh (pair body).2)
  all_goals trivial

private theorem each {fs : List Function}
    (h : (do for f in fs do checkFunction p f) = (.ok () : Except String Unit)) :
    forall f, List.Mem f fs -> checkFunction p f = .ok () := by
  induction fs with
  | nil => intro _ hit; cases hit
  | cons f fs ih =>
    rw [List.forIn_cons] at h
    cases head : checkFunction p f with
    | error => rw [head] at h; contradiction
    | ok u =>
      cases u
      rw [head] at h
      intro g hit
      cases hit with
      | head => exact head
      | tail _ mem => exact ih h _ mem

theorem resolved {name : String} {f : Function} (h : checkProgram p = .ok ())
    (found : lookupFunction p name = some f) : Resolved p f.body := by
  unfold checkProgram at h
  dsimp only at h
  split at h
  . contradiction
  split at h
  . contradiction
  have good := each (p := p) (fs := p.functions) h f (List.mem_of_find?_eq_some found)
  unfold checkFunction at good
  dsimp only at good
  split at good
  . contradiction
  let .intro _ (.intro ok _) := success good
  exact resolvedStmt ok

end Gnosis.Language.Linking
