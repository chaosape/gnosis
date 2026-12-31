import Libraries.Statements

/-! A program query with the depth bound existentially quantified in
SL. Require a genuine unary natural even for a shallow successful path. -/
namespace Gnosis.Libraries.Statements.Completion
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1)

abbrev slots : Slots := [U] :: [U] :: Statements.slots
def entry : Slot slots [U] := .here
def natural : Slot slots [U] := .there .here
def inheritSlot : Labels Statements.slots slots := fun i => .there (.there i)

private def naturalBody : Body slots [U] :=
  .either (.equal v0 .leaf)
    (.someValue (.both (.equal v1 (.fork .leaf v0)) (.call natural v0)))

private def body : Body slots [U] :=
  .someValue (.both (.call natural v0) (.call (inheritSlot runSlot) (.fork v0 v1)))

def theory : Program slots where
  body := fun i => match i with
    | .here => body
    | .there .here => naturalBody
    | .there (.there j) => (Statements.theory.body j).map inheritSlot

def query (a env s r t : Data) :=
  Data.fork a (.fork env (.fork s (.fork r t)))

theorem natural_iff (d : Data) : Holds theory natural d <-> exists n, d = natCode n := by
  have peel (v : Data) : Holds theory natural v <->
      v = .leaf \/ exists x, v = .fork .leaf x /\ Holds theory natural x := by
    change Run _ (single _) naturalBody <-> _
    simp [naturalBody, Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke,
      Expr.get, single, Api.bind, v0, v1]
  constructor
  . induction d with
    | leaf => exact fun _ => .intro 0 rfl
    | fork l r _ ih =>
      intro h
      rw [peel] at h
      rcases h with bad | step
      . cases bad
      let .intro x (.intro eq sub) := step
      cases eq
      let .intro n same := ih sub
      exact .intro (n+1) (by rw [natCode, same])
  . intro h
    let .intro n eq := h
    clear h
    subst d
    induction n with
    | zero => exact (peel _).mpr (.inl rfl)
    | succ n ih => exact (peel _).mpr (.inr (.intro _ (.intro rfl ih)))

theorem exact (a env s r t : Data) :
    Provable theory entry (query a env s r t) <->
    exists n, RunAt n a env s r t := by
  have imported (d : Data) :
      Holds theory (inheritSlot runSlot) d <-> Holds Statements.theory runSlot d := by
    rw [<- adequate, <- adequate]
    apply transport (f := @inheritSlot)
    intro K j
    cases j <;> repeat' first | rfl | (rename_i i; cases i)
  rw [adequate]
  change Run _ (single _) body <-> _
  simp [body, query, RunAt, Statements.query, Run.pair, Run.existsValue, Run.invoke,
    Expr.get, single, Api.bind, v0, v1, imported, natural_iff]
  constructor
  . intro h
    let .intro x (.intro (.intro n eq) run) := h
    subst x
    exact .intro n run
  . intro h
    let .intro n run := h
    exact .intro _ (.intro (.intro n rfl) run)

end Gnosis.Libraries.Statements.Completion
