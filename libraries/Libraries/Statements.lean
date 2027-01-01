import Libraries.Lexical

/-! Bounded statement evaluation by positive SL clauses. The expression,
lexical and operator families are linked in SL. SL checks local reads,
writes and all state joins, including the exact remaining calls. -/
namespace Gnosis.Libraries.Statements
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (event pack3 pack4)

abbrev slots : Slots := [U] :: [U] :: [U] :: [U] :: Lexical.slots
def runSlot : Slot slots [U] := .here
def evalSlot : Slot slots [U] := .there .here
def popSlot : Slot slots [U] := .there (.there .here)
def loopSlot : Slot slots [U] := .there (.there (.there .here))
def includeLexical : Labels Lexical.slots slots := fun i => .there (.there (.there (.there i)))

variable {G : Scope}

private def packet (n e env s v t : Expr G) : Expr G :=
  .fork n (.fork e (.fork env (pack3 s v t)))

private def evalBody : Body slots [U] :=
  ruleFor q with n e env s v t rows =>
    .both (.equal q (packet n e env s v t))
      (.both (.call (includeLexical Lexical.rowsSlot) (.fork env rows))
        (.call (includeLexical (Lexical.includeEval Evaluation.evalSlot))
          (.fork rows (.fork n (.fork e (pack3 s v t))))))

private def popBody : Body slots [U] :=
  .either (ruleFor q with x xs => .equal q (.fork (event 0 (.fork x xs)) (event 0 xs)))
    (.either (.equal Services.v0 (.fork (event 0 .leaf) (event 0 .leaf)))
      (ruleFor q with v => .equal q (.fork (event 1 v) (event 1 v))))

private def valAt (n e env s v t : Expr G) : Body slots G :=
  .call evalSlot (packet n e env s v t)
private def exec (n stmt env s r t : Expr G) : Body slots G :=
  .call runSlot (packet n stmt env s r t)
private def loopAt (n k c body after env s r t : Expr G) : Body slots G :=
  .call loopSlot (packet n (pack4 k c body after) env s r t)
private def pop (inner outer : Expr G) : Body slots G := .call popSlot (.fork inner outer)
private def push (x v env : Expr G) := Expr.fork (.fork x v) env
private def flag (b : Bool) : Expr G := event 1 (event (if b then 1 else 0) .leaf)

/- Statements consume one depth level. A continued result carries the
updated environment. A returned result bypasses pending continuations. -/
private def start (n stmt env s r t : Expr G) :=
  packet (.fork .leaf n) stmt env s r t

private def bindRule : Body slots [U] :=
  ruleFor q with n x e body env s r t v m inner =>
    .both (.equal q (start n (event 0 (pack3 x e body)) env s r t))
      (.both (valAt n e env s v m)
        (.both (exec n body (push x v env) m inner t) (pop inner r)))

private def localRule : Body slots [U] :=
  ruleFor q with n x ty e body env s r t payload m inner =>
    .both (.equal q (start n (event 1 (pack4 x ty e body)) env s r t))
      (.both (valAt n e env s (.fork ty payload) m)
        (.both (exec n body (push x (.fork ty payload) env) m inner t) (pop inner r)))

private def assignRule : Body slots [U] :=
  ruleFor q with n x e env s out t v =>
    .both (.equal q (start n (event 2 (.fork x e)) env s (event 0 out) t))
      (.both (valAt n e env s v t)
        (.call (includeLexical Lexical.writeSlot) (pack4 env x v out)))

private def effectRule : Body slots [U] :=
  ruleFor q with n e body env s r t v m =>
    .both (.equal q (start n (event 3 (.fork e body)) env s r t))
      (.both (valAt n e env s v m) (exec n body env m r t))

private def discardRule : Body slots [U] :=
  ruleFor q with n e env s t v =>
    .both (.equal q (start n (event 4 e) env s (event 0 env) t))
      (valAt n e env s v t)

private def returnRule : Body slots [U] :=
  ruleFor q with n ty e env s payload t =>
    .both (.equal q (start n (event 5 (.fork ty e)) env s (event 1 (.fork ty payload)) t))
      (valAt n e env s (.fork ty payload) t)

private def branchRule : Body slots [U] :=
  ruleFor q with n c yes no env s r t m =>
    .both (.equal q (start n (event 6 (pack3 c yes no)) env s r t))
      (.either (.both (valAt n c env s (flag true) m) (exec n yes env m r t))
        (.both (valAt n c env s (flag false) m) (exec n no env m r t)))

private def whileRule : Body slots [U] :=
  ruleFor q with n c body after env s r t =>
    .both (.equal q (start n (event 7 (pack3 c body after)) env s r t))
      (loopAt n n c body after env s r t)

private def seqRule : Body slots [U] :=
  ruleFor q with n a b env s r t x m =>
    .both (.equal q (start n (event 8 (.fork a b)) env s r t))
      (.either (.both (exec n a env s (event 0 x) m) (exec n b x m r t))
        (.both (.equal r (event 1 x)) (.both (.equal m t) (exec n a env s r m))))

/- The two operands run left to right in the caller. Only the formal
bindings enter the callee. Resume requires an actual return. -/
private def invokeRule : Body slots [U] :=
  ruleFor q with n l h a b x fn next env s r t v i w j z k inner =>
    .both (.equal q (start n
        (event 9 (.fork (.fork l h) (.fork (.fork a b) (pack3 x fn next)))) env s r t))
      (.both (valAt n a env s v i)
        (.both (valAt n b env i w j)
          (.both (exec n fn (push l v (push h w .leaf)) j (event 1 z) k)
            (.both (exec n next (push x z env) k inner t) (pop inner r)))))

/- A unary call evaluates the unit slot but exposes only the single
declared formal to the callee. There is no second lexical binding. -/
private def invokeOneRule : Body slots [U] :=
  ruleFor q with n l a b x fn next env s r t v i w j z k inner =>
    .both (.equal q (start n
        (event 10 (.fork l (.fork (.fork a b) (pack3 x fn next)))) env s r t))
      (.both (valAt n a env s v i)
        (.both (valAt n b env i w j)
          (.both (exec n fn (push l v .leaf) j (event 1 z) k)
            (.both (exec n next (push x z env) k inner t) (pop inner r)))))

private def runBody : Body slots [U] :=
  .either bindRule (.either localRule (.either assignRule (.either effectRule
    (.either discardRule (.either returnRule (.either branchRule (.either whileRule
      (.either seqRule (.either invokeRule invokeOneRule)))))))))

/- Iteration consumes its own counter. The guard, body and final
continuation retain the same depth at every visit. -/
private def loopBody : Body slots [U] :=
  ruleFor q with n k c body after env s r t m x i =>
    .both (.equal q (packet n (pack4 (.fork .leaf k) c body after) env s r t))
      (.either (.both (valAt n c env s (flag false) m) (exec n after env m r t))
        (.both (valAt n c env s (flag true) m)
          (.either (.both (exec n body env m (event 0 x) i)
              (loopAt n k c body after x i r t))
            (.both (.equal r (event 1 x)) (exec n body env m r t)))))

def theory : Program slots where
  body := fun i => match i with
    | .here => runBody
    | .there .here => evalBody
    | .there (.there .here) => popBody
    | .there (.there (.there .here)) => loopBody
    | .there (.there (.there (.there j))) => (Lexical.theory.body j).map includeLexical

def query (n : Nat) (a env s r t : Data) :=
  Data.fork (natCode n) (.fork a (.fork env (.fork s (.fork r t))))

def RunAt (n : Nat) (a env s r t : Data) :=
  Holds theory runSlot (query n a env s r t)
def Loop (n k : Nat) (c body after env s r t : Data) :=
  Holds theory loopSlot (query n (.fork (natCode k) (.fork c (.fork body after))) env s r t)
def Eval (n : Nat) (e env s v t : Data) :=
  Holds theory evalSlot (query n e env s v t)
def Pop (r z : Data) := Holds theory popSlot (.fork r z)

def cont := taggedCode 0
def ret := taggedCode 1
def boolean (b : Bool) := taggedCode 1 (taggedCode (if b then 1 else 0) .leaf)

private theorem imported (i : Slot Lexical.slots [U]) (d : Data) :
    Holds theory (includeLexical i) d <-> Holds Lexical.theory i d := by
  rw [<- adequate, <- adequate]
  apply transport (f := @includeLexical)
  intro K j
  cases j <;> repeat' first | rfl | (rename_i i; cases i)

variable {n k : Nat} {a b c env s r t x e ty : Data}

local macro "invertClause" : tactic => `(tactic|
  simp only [Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke,
    start, valAt, exec, pop, loopAt, packet, flag, push, pack4, pack3,
    event, Services.pair, Services.fork, Services.tagTerm, Services.quote,
    Expr.get, Expr.getLit, single, Api.bind, Services.v0, Data.fork.injEq, and_assoc, exists_and_left,
    imported, Lexical.imported, exists_eq_left, exists_eq_left', true_and,
    and_true, and_false, false_and, true_or, or_true, false_or, or_false])

theorem eval :
    Eval n e env s r t <->
      exists rows, Lexical.Rows env rows /\
        Holds Evaluation.theory Evaluation.evalSlot
          (.fork rows (.fork (natCode n) (.fork e (.fork s (.fork r t))))) := by
  change Run _ (single _) evalBody <-> _
  unfold evalBody query Lexical.Rows
  invertClause

theorem pop_iff (y z : Data) :
    Pop y z <->
    (exists head tail, y = cont (.fork head tail) /\ z = cont tail) \/
    (y = cont .leaf /\ z = cont .leaf) \/
    (exists v, y = ret v /\ z = ret v) := by
  change Run _ (single _) popBody <-> _
  unfold popBody cont ret taggedCode
  invertClause

set_option maxHeartbeats 2000000 in
private theorem unfoldRun :
    RunAt (n+1) a env s r t <->
    (exists x e body v m z, a = taggedCode 0 (.fork x (.fork e body)) /\
      Eval n e env s v m /\
      RunAt n body (.fork (.fork x v) env) m z t /\ Pop z r) \/
    (exists x ty e body d m z, a = taggedCode 1 (.fork x (.fork ty (.fork e body))) /\
      Eval n e env s (.fork ty d) m /\
      RunAt n body (.fork (.fork x (.fork ty d)) env) m z t /\ Pop z r) \/
    (exists x e out v, a = taggedCode 2 (.fork x e) /\ r = cont out /\
      Eval n e env s v t /\ Lexical.Write env x v out) \/
    (exists e body v m, a = taggedCode 3 (.fork e body) /\
      Eval n e env s v m /\ RunAt n body env m r t) \/
    (exists e v, a = taggedCode 4 e /\ r = cont env /\ Eval n e env s v t) \/
    (exists ty e d, a = taggedCode 5 (.fork ty e) /\ r = ret (.fork ty d) /\
      Eval n e env s (.fork ty d) t) \/
    (exists c yes no m, a = taggedCode 6 (.fork c (.fork yes no)) /\
      ((Eval n c env s (boolean true) m /\ RunAt n yes env m r t) \/
       (Eval n c env s (boolean false) m /\ RunAt n no env m r t))) \/
    (exists c body after, a = taggedCode 7 (.fork c (.fork body after)) /\
      Loop n n c body after env s r t) \/
    (exists l h x m, a = taggedCode 8 (.fork l h) /\
      ((RunAt n l env s (cont x) m /\ RunAt n h x m r t) \/
       (r = ret x /\ m = t /\ RunAt n l env s r m))) \/
    (exists l h a1 a2 y fn next v i w j z k inner,
      a = taggedCode 9 (.fork (.fork l h) (.fork (.fork a1 a2) (.fork y (.fork fn next)))) /\
      Eval n a1 env s v i /\ Eval n a2 env i w j /\
      RunAt n fn (.fork (.fork l v) (.fork (.fork h w) .leaf)) j (ret z) k /\
      RunAt n next (.fork (.fork y z) env) k inner t /\ Pop inner r) \/
    (exists l a1 a2 y fn next v i w j z k inner,
      a = taggedCode 10 (.fork l (.fork (.fork a1 a2) (.fork y (.fork fn next)))) /\
      Eval n a1 env s v i /\ Eval n a2 env i w j /\
      RunAt n fn (.fork (.fork l v) .leaf) j (ret z) k /\
      RunAt n next (.fork (.fork y z) env) k inner t /\ Pop inner r) := by
  change Run _ (single _) runBody <-> _
  unfold runBody bindRule localRule assignRule effectRule discardRule returnRule branchRule
    whileRule seqRule invokeRule invokeOneRule Eval RunAt Loop Pop query cont ret Lexical.Write boolean taggedCode
  rw [natCode]
  invertClause

set_option maxHeartbeats 1500000 in
theorem zero : Not (RunAt 0 a env s r t) := by
  change Not (Run _ (single _) runBody)
  unfold runBody bindRule localRule assignRule effectRule discardRule returnRule branchRule
    whileRule seqRule invokeRule invokeOneRule query
  rw [natCode]
  invertClause
  simp

theorem missing : Not (RunAt (n+1) .leaf env s r t) := by
  rw [unfoldRun]
  simp [taggedCode]

theorem bindAt {x e body : Data} :
    RunAt (n+1) (taggedCode 0 (.fork x (.fork e body))) env s r t <->
    exists v m z, Eval n e env s v m /\
      RunAt n body (.fork (.fork x v) env) m z t /\ Pop z r := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem localAt {x ty e body : Data} :
    RunAt (n+1) (taggedCode 1 (.fork x (.fork ty (.fork e body)))) env s r t <->
    exists d m z, Eval n e env s (.fork ty d) m /\
      RunAt n body (.fork (.fork x (.fork ty d)) env) m z t /\ Pop z r := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem assignAt {x e : Data} :
    RunAt (n+1) (taggedCode 2 (.fork x e)) env s r t <->
    exists out v, r = cont out /\
      Eval n e env s v t /\ Lexical.Write env x v out := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem effectAt {e body : Data} :
    RunAt (n+1) (taggedCode 3 (.fork e body)) env s r t <->
    exists v m, Eval n e env s v m /\ RunAt n body env m r t := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem discardAt {e : Data} :
    RunAt (n+1) (taggedCode 4 e) env s r t <->
    exists v, r = cont env /\ Eval n e env s v t := by
  rw [unfoldRun]
  simp [taggedCode, tagCode]

theorem returnAt {ty e : Data} :
    RunAt (n+1) (taggedCode 5 (.fork ty e)) env s r t <->
    exists d, r = ret (.fork ty d) /\
      Eval n e env s (.fork ty d) t := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem branchAt {c yes no : Data} :
    RunAt (n+1) (taggedCode 6 (.fork c (.fork yes no))) env s r t <->
    exists m, ((Eval n c env s (boolean true) m /\ RunAt n yes env m r t) \/
       (Eval n c env s (boolean false) m /\ RunAt n no env m r t)) := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem whileAt {c body after : Data} :
    RunAt (n+1) (taggedCode 7 (.fork c (.fork body after))) env s r t <->
    Loop n n c body after env s r t := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem seqAt {l h : Data} :
    RunAt (n+1) (taggedCode 8 (.fork l h)) env s r t <->
    exists x m, ((RunAt n l env s (cont x) m /\ RunAt n h x m r t) \/
       (r = ret x /\ m = t /\ RunAt n l env s r m)) := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem invokeAt {l h a1 a2 y fn next : Data} :
    RunAt (n+1)
      (taggedCode 9 (.fork (.fork l h) (.fork (.fork a1 a2) (.fork y (.fork fn next))))) env s r t <->
    exists v i w j z k inner, Eval n a1 env s v i /\ Eval n a2 env i w j /\
      RunAt n fn (.fork (.fork l v) (.fork (.fork h w) .leaf)) j (ret z) k /\
      RunAt n next (.fork (.fork y z) env) k inner t /\ Pop inner r := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem invokeOneAt {l a1 a2 y fn next : Data} :
    RunAt (n+1)
      (taggedCode 10 (.fork l (.fork (.fork a1 a2) (.fork y (.fork fn next))))) env s r t <->
    exists v i w j z k inner, Eval n a1 env s v i /\ Eval n a2 env i w j /\
      RunAt n fn (.fork (.fork l v) .leaf) j (ret z) k /\
      RunAt n next (.fork (.fork y z) env) k inner t /\ Pop inner r := by
  rw [unfoldRun]
  simp [taggedCode, tagCode, and_assoc]

theorem loopZero : Not (Loop n 0 c a b env s r t) := by
  change Not (Run _ (single _) loopBody)
  unfold loopBody query
  rw [natCode]
  invertClause
  simp

theorem loopStep :
    Loop n (k+1) c a b env s r t <->
    exists m,
      (Eval n c env s (boolean false) m /\ RunAt n b env m r t) \/
      (Eval n c env s (boolean true) m /\
        ((exists x i, RunAt n a env m (cont x) i /\ Loop n k c a b x i r t) \/
         (exists x, r = ret x /\ RunAt n a env m r t))) := by
  change Run _ (single _) loopBody <-> _
  unfold loopBody Eval RunAt Loop query boolean cont ret taggedCode
  rw [natCode]
  invertClause
  letI : Nonempty Data := .intro .leaf
  simp [exists_or, exists_and_left, exists_and_right]

end Gnosis.Libraries.Statements
