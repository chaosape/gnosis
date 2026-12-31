import Verifier.TransferEffects

/-! Recover a common linear frame for every transfer. A successful
input replaces the byte facts it wrote and the history fact. A short
write still needs permission for the entire range offered to the OS. -/
namespace Gnosis.Verifier.Stream.Statement.IO
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Gnosis.Language.Memory (block region frontier context)
open ProgramMachine.Linear (Context Replace Unique fact key)

def history (s : Device) := fact 5 (Channel.log s.history)
def resources (s : Device) := context s.heap ++ [history s]

theorem unique (s : Device) : Unique (resources s) := by
  rw [Unique, resources, List.map_append, List.nodup_append]
  refine .intro (Language.Memory.unique_context _) (.intro (by simp) ?_)
  intro k mem j hit eq
  subst j
  have val : k = 5 := List.mem_singleton.mp hit
  subst k
  exact Language.Memory.history_separate _ mem

/-- Resources touched at a single call. The argument to free is the
same identity as in its extent, including when accessed by an alias. -/
inductive Footprint (s : Device) : StreamCall -> Device -> Context -> Context -> Prop where
  | alloc {n i : Nat} {h : Heap} :
      Footprint s (Buffers.request (Int64.ofNat n) (Int64.ofNat i)) {s with heap := h}
        [frontier s.heap] (frontier h :: block i (some (List.replicate n none)))
  | release {i : Nat} {h : Heap} {old : Memory.Bytes} : lookup s.heap i = some old ->
      Footprint s (Buffers.release (Int64.ofNat i)) {s with heap := h} (block i (some old)) []
  | refused {n} : Footprint s (Buffers.request n (-1)) s [] []
  | receive {fd i n r h} {bs : List UInt8} {old : Memory.Bytes} : old.length = bs.length ->
      Footprint s (input fd i n r) {heap := h, history := .received fd i bs :: s.history}
        (region i 0 old ++ [history s])
        (region i 0 (initialized bs) ++
          [history {heap := h, history := .received fd i bs :: s.history}])
  | observe {i off b} :
      Footprint s (byte i off b) s
        (region i off (initialized [b]) ++ [history s])
        (region i off (initialized [b]) ++ [history s])
  | send {fd i off n r k} {bs : List UInt8} : bs.length = n -> Status k r ->
      Footprint s (output fd i off n r)
        {s with history := .accepted fd i (bs.take k) :: s.history}
        (region i off (initialized bs) ++ [history s])
        (region i off (initialized bs) ++
          [history {s with history := .accepted fd i (bs.take k) :: s.history}])

variable {s t : Device} {limit : Nat} {e : StreamCall}

theorem Step.replace (step : Step limit s e t) :
    exists u v, Footprint s e t u v /\ Replace u v (resources s) (resources t) := by
  cases step with
  | buffer life =>
    cases life with
    | alloc _ _ _ move =>
      let .intro u (.intro v (.intro shape action)) := move.2.2.2
      let .intro a b := shape
      subst u v
      exact .intro _ (.intro _ (.intro .alloc (action.right [history s])))
    | free _ move =>
      let .intro u (.intro v (.intro shape action)) := move.2.2.2
      let .intro old (.intro live (.intro a b)) := shape
      subst u v
      exact .intro _ (.intro _ (.intro (.release live) (action.right [history s])))
    | refused => exact .intro _ (.intro _ (.intro .refused (Replace.idle _)))
  | receive _ _ _ _ _ _ store =>
    let .intro old (.intro size change) := Language.Memory.write_context store .rfl .rfl
    exact .intro _ (.intro _ (.intro (.receive size) (change.combine (Replace.exactChange _ _))))
  | observe _ _ hit =>
    have own := Language.Memory.read_context hit.2.2 .rfl
    exact .intro _ (.intro _ (.intro .observe (own.combine (Replace.exactChange _ _))))
  | send _ _ _ _ _ status hit =>
    have own := Language.Memory.read_context hit.2.2 .rfl
    exact .intro _ (.intro _ (.intro (.send (read_safe hit.2.2).1 status)
      (own.combine (Replace.exactChange _ _))))

/-- Keep the frame identical at both ends. Clients must check that
their frame remains compatible, including at intermediate allocations. -/
theorem Step.frame (step : Step limit s e t) {g d extra : Context}
    (pre : (resources s ++ extra).Perm g) (post : (resources t ++ extra).Perm d) :
    exists u v, Footprint s e t u v /\ Replace u v g d := by
  let .intro u (.intro v (.intro shape act)) := step.replace
  exact .intro u (.intro v (.intro shape ((act.right extra).exchange pre post)))

def Owned (limit : Nat) (s : Device) (e : StreamCall) (t : Device) :=
  Step limit s e t /\ Unique (resources s) /\ Unique (resources t) /\
    forall g d, (resources s).Perm g -> (resources t).Perm d ->
      exists u v, Footprint s e t u v /\ Replace u v g d

theorem owned : Step limit s e t <-> Owned limit s e t := by
  constructor
  . intro hit
    refine .intro hit (.intro (unique s) (.intro (unique t) ?_))
    intro g d pre post
    exact hit.frame (extra := []) (by simpa using pre) (by simpa using post)
  . exact And.left

theorem exact (limit : Nat) (s t : Device)
    (ty : Ty) (a : Stmt) (env : EvalEnv) (cs : Calls) (z : EvalResult) (rest : Calls)
    (scope : Supported a) (prog : Program) :
    Runs limit s t ty a env cs z rest <->
    (exists n, forall m, n <= m ->
      Primitive.Success (evalStmt {} prog ty env m a) {remainingCalls := cs} z
        {remainingCalls := rest}) /\
    exists used, cs = used ++ rest /\ Api.Path (Owned limit) s used t := by
  have eq : Step limit = Owned limit :=
    funext fun _ => funext fun _ => funext fun _ => propext owned
  rw [Runs, (agreement limit).eventual _ _ _ _ _ _ _ _ scope prog, eq]

end Gnosis.Verifier.Stream.Statement.IO
