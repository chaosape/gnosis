import Libraries.Operators
import Libraries.Api.Composition
import Libraries.Api.Rule

/-! Lexical environments in SL. To skip a binding the two name trees
must differ at some constructor. In particular a matching binding
cannot be skipped to read or write a shadowed value. -/
namespace Gnosis.Libraries.Lexical
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (event pack3 pack4)

abbrev slots : Slots := [U] :: [U] :: [U] :: [U] :: (Evaluation.slots ++ Operators.slots)
def diffSlot : Slot slots [U] := .here
def readSlot : Slot slots [U] := .there .here
def writeSlot : Slot slots [U] := .there (.there .here)
def rowsSlot : Slot slots [U] := .there (.there (.there .here))
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Slots

def inject : Labels (Evaluation.slots ++ Operators.slots) slots :=
  fun i => .there (.there (.there (.there i)))
def includeEval : Labels Evaluation.slots slots := fun i => inject (left Operators.slots i)
def includeOp : Labels Operators.slots slots := fun i => inject (right Evaluation.slots i)
def linked := Evaluation.theory.link Operators.theory

private def diffBody : Body slots [U] :=
  .either (ruleFor q with a b => .equal q (.fork .leaf (.fork a b)))
    (.either (ruleFor q with a b => .equal q (.fork (.fork a b) .leaf))
      (ruleFor q with a b c d =>
        .both (.equal q (.fork (.fork a b) (.fork c d)))
          (.either (.call diffSlot (.fork a c)) (.call diffSlot (.fork b d)))))

private def readBody : Body slots [U] :=
  ruleFor q with y v tail x z =>
    .both (.equal q (pack3 (.fork (.fork y v) tail) x z))
      (.either (.both (.equal x y) (.equal z v))
        (.both (.call diffSlot (.fork x y)) (.call readSlot (pack3 tail x z))))

private def writeBody : Body slots [U] :=
  .either (ruleFor q with x old tail v =>
    .equal q (pack4 (.fork (.fork x old) tail) x v (.fork (.fork x v) tail)))
    (ruleFor q with y old tail x v out =>
      .both (.equal q (pack4 (.fork (.fork y old) tail) x v (.fork (.fork y old) out)))
        (.both (.call diffSlot (.fork x y)) (.call writeSlot (pack4 tail x v out))))

/- The evaluation table is chosen in SL. Every row must come from
a closed operator derivation or the nearest binding in this environment. -/
private def rowsBody : Body slots [U] :=
  .either (ruleFor q with env => .equal q (.fork env .leaf))
    (.either (ruleFor q with env row tail =>
      .both (.equal q (.fork env (.fork row tail)))
        (.both (.call (includeOp Operators.opSlot) row)
          (.call rowsSlot (.fork env tail))))
      (ruleFor q with env x v tail =>
        .both (.equal q (.fork env (.fork (event 0 (.fork x v)) tail)))
          (.both (.call readSlot (pack3 env x v)) (.call rowsSlot (.fork env tail)))))

def theory : Program slots where
  body := fun i => match i with
    | .here => diffBody
    | .there .here => readBody
    | .there (.there .here) => writeBody
    | .there (.there (.there .here)) => rowsBody
    | .there (.there (.there (.there j))) => (linked.body j).map inject

private theorem importedLink (i : Slot (Evaluation.slots ++ Operators.slots) [U]) (d : Data) :
    Provable theory (inject i) d <-> Provable linked i d := by
  apply transport (f := @inject)
  intro K j
  cases j <;> repeat' first | rfl | (rename_i i; cases i)

theorem imported (i : Slot Evaluation.slots [U]) (d : Data) :
    Holds theory (includeEval i) d <-> Holds Evaluation.theory i d := by
  rw [<- adequate, <- adequate, includeEval, importedLink, linked, linkLeft]

theorem operator (d : Data) :
    Holds theory (includeOp Operators.opSlot) d <-> Operators.Accept d := by
  rw [Operators.Accept, <- adequate, <- adequate, includeOp, importedLink, linked, linkRight]

def Read (env x v : Data) := Holds theory readSlot (.fork env (.fork x v))
def Write (env x v out : Data) := Holds theory writeSlot (.fork env (.fork x (.fork v out)))
def Rows (env rows : Data) :=
  Holds theory rowsSlot (.fork env rows)
def Allowed (env row : Data) :=
  Operators.Accept row \/ exists x v, row = Evaluation.lookup x v /\ Read env x v

local macro "openRule" : tactic => `(tactic|
  simp only [Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke,
    pack4, pack3, event, Services.pair, Services.fork, Services.tagTerm, Services.quote,
    Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq, and_assoc, exists_and_left,
    operator, exists_eq_left, exists_eq_left', true_and, and_true,
    and_false, false_and, true_or, or_true, false_or, or_false])

theorem different (x y : Data) : Holds theory diffSlot (.fork x y) <-> Not (x = y) := by
  induction x generalizing y with
  | leaf =>
    cases y <;> change Run _ (single _) diffBody <-> _
    all_goals unfold diffBody; openRule
    all_goals simp
  | fork l r a b =>
    cases y <;> change Run _ (single _) diffBody <-> _
    all_goals unfold diffBody; openRule
    all_goals simp_all
    grind

variable {x y v w env out : Data}

theorem readNil : Not (Read .leaf x v) := by
  change Not (Run _ (single _) readBody)
  unfold readBody
  openRule
  simp

theorem readCons :
    Read (.fork (.fork y w) env) x v <->
    (x = y /\ v = w) \/ (Not (x = y) /\ Read env x v) := by
  change Run _ (single _) readBody <-> _
  unfold readBody Read
  openRule
  simp [different]

theorem writeNil : Not (Write .leaf x v out) := by
  change Not (Run _ (single _) writeBody)
  unfold writeBody
  openRule
  simp

theorem writeCons :
    Write (.fork (.fork y w) env) x v out <->
    (x = y /\ out = .fork (.fork y v) env) \/
    (Not (x = y) /\ exists tail, out = .fork (.fork y w) tail /\ Write env x v tail) := by
  change Run _ (single _) writeBody <-> _
  unfold writeBody Write
  openRule
  simp [different]
  grind

private theorem unfoldRows (env rows : Data) :
    Rows env rows <-> rows = .leaf \/
      exists d tail, rows = .fork d tail /\ Allowed env d /\ Rows env tail := by
  change Run _ (single _) rowsBody <-> _
  unfold rowsBody Allowed Evaluation.lookup taggedCode Rows
  openRule
  cases rows <;> simp [Read, and_assoc, or_and_right]
  simp only [<- and_assoc, exists_and_right]

theorem rows_iff (env rows : Data) :
    Rows env rows <->
    exists xs, rows = Evaluation.table xs /\ forall d, Membership.mem xs d -> Allowed env d := by
  constructor
  . induction rows with
    | leaf =>
      intro _
      exact .intro [] (.intro rfl (fun _ h => nomatch h))
    | fork d tail _ ih =>
      rw [unfoldRows]
      intro h
      rcases h with bad | step
      . cases bad
      let .intro x (.intro xs (.intro eq (.intro first rest))) := step
      cases eq
      let .intro ys (.intro same all) := ih rest
      refine .intro (d :: ys) (.intro (by rw [Evaluation.table, same]) ?_)
      intro a hit
      cases hit with
      | head => exact first
      | tail _ mem => exact all _ mem
  . intro h
    let .intro xs (.intro eq all) := h
    clear h
    subst rows
    induction xs with
    | nil => exact (unfoldRows ..).mpr (.inl rfl)
    | cons d xs ih =>
      exact (unfoldRows ..).mpr (.inr (.intro d (.intro _ (.intro rfl
        (.intro (all _ (.head _)) (ih (fun x mem => all x (.tail _ mem))))))))

end Gnosis.Libraries.Lexical
