import Verifier.StatementEffects
import Language.MemoryAllocator
import Libraries.Memory.Buffer

/-! A buffer lifetime protocol for stream statements. Each successful
mutation uses the allocator footprint and replacement modulo exchange.
The device may refuse allocation at any capacity. -/
namespace Gnosis.Verifier.Stream.Statement.Buffers
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Gnosis.Libraries.Memory
open Gnosis.Language.Memory (Transition context transition_iff)
open ProgramMachine.Linear (Context)

def request (size result : Int64) : StreamCall := .mk .newBuffer [.i64 size] (.i64 result)
def release (id : Int64) : StreamCall := .mk .freeBuffer [.i64 id] .unit

inductive Access (limit : Nat) : Heap -> Context -> StreamCall -> Heap -> Context -> Prop where
  | alloc {h g t d n id} : n < 2^63 -> id < 2^63 -> 0 < n ->
      Transition limit h g (.malloc n) t d (.address {id}) ->
      Access limit h g (request (Int64.ofNat n) (Int64.ofNat id)) t d
  | free {h g t d id} : id < 2^63 ->
      Transition limit h g (.free {id}) t d .done ->
      Access limit h g (release (Int64.ofNat id)) t d
  | refused {h g d n} : (context h).Perm g -> (context h).Perm d ->
      Access limit h g (request n (-1)) h d

def Step (limit : Nat) (h : Heap) (e : StreamCall) (t : Heap) :=
  Access limit h (context h) e t (context t)

variable {limit n id : Nat} {h t : Heap} {e : StreamCall}

theorem replyType {op : StreamOp} {xs : List Value} {v : Value}
    (hit : Step limit h (.mk op xs v) t) : valueOfType op.signature.result v = true := by
  generalize eq : StreamCall.mk op xs v = call at hit
  cases hit <;> cases eq <;> rfl

theorem encoded {x : Nat} (lt : x < 2^63) :
    ApiCode.int64 (Int64.ofNat x) = .fork .leaf (natCode x) := by
  have ge : Not ((x : Int) < 0) := by omega
  simp [ApiCode.int64, Int64.toInt_ofNat_of_lt lt, ge]

private theorem allocCode (size : n < 2^63) (handle : id < 2^63) :
    Primitive.call e = Buffer.newCall (.fork .leaf (natCode n)) (.fork .leaf (natCode id)) <->
    e = request (Int64.ofNat n) (Int64.ofNat id) := by
  rw [<- encoded size, <- encoded handle]
  change Primitive.call e = Primitive.call (request (Int64.ofNat n) (Int64.ofNat id)) <-> _
  exact .intro Primitive.call_injective (congrArg _)

private theorem freeCode (handle : id < 2^63) :
    Primitive.call e = Buffer.freeCall (natCode id) <-> e = release (Int64.ofNat id) := by
  have eq : Primitive.call (release (Int64.ofNat id)) = Buffer.freeCall (natCode id) := by
    simp only [Primitive.call, Primitive.request, release, ApiCode.list, ProgramLogic.valueCode, encoded handle]
    rfl
  rw [<- eq]
  exact .intro Primitive.call_injective (congrArg _)

private theorem refusal (a : Int64) :
    Primitive.call e = Buffer.newCall (ApiCode.int64 a) (Scalar.signedCode (-1)) <->
      e = request a (-1) := by
  change Primitive.call e = Primitive.call (request a (-1)) <-> _
  exact .intro Primitive.call_injective (congrArg _)

theorem agreement (limit : Nat) :
    Agreement (Buffer.theory limit) Buffer.stepSlot Allocator.heap (Step limit) where
  injective := Allocator.heap_inj
  transition := by
    intro h e z
    rw [Effects.packet, Buffer.exact]
    have signed (P : Data -> Data -> Prop) := withInt64 P
    simp only [Operators.Has] at signed
    rw [signed]
    constructor
    . intro hit
      rcases hit with alloc | freed | fail
      . let .intro n (.intro size (.intro id (.intro handle success))) := alloc
        let .intro eq (.intro pos (.intro u (.intro val run))) := success
        rw [(allocCode size handle).mp eq]
        exact .intro u (.intro val (.alloc size handle pos ((transition_iff .rfl .rfl).mpr run)))
      . let .intro id (.intro handle (.intro eq (.intro u (.intro val run)))) := freed
        rw [(freeCode handle).mp eq]
        exact .intro u (.intro val (.free handle ((transition_iff .rfl .rfl).mpr run)))
      . let .intro a (.intro eq val) := fail
        rw [(refusal a).mp eq]
        exact .intro h (.intro val (.refused .rfl .rfl))
    . intro hit
      let .intro u (.intro eq act) := hit
      subst z
      cases act with
      | alloc size handle pos move =>
        exact .inl (.intro _ (.intro size (.intro _ (.intro handle (.intro
          ((allocCode size handle).mpr rfl) (.intro pos (.intro _ (.intro rfl
            ((transition_iff .rfl .rfl).mp move)))))))))
      | free handle move =>
        exact .inr (.inl (.intro _ (.intro handle (.intro ((freeCode handle).mpr rfl)
          (.intro _ (.intro rfl ((transition_iff .rfl .rfl).mp move)))))))
      | refused => exact .inr (.inr (.intro _ (.intro ((refusal _).mpr rfl) rfl)))

/-- Each individual step works with any order of the finite contexts.
The same choice of ordering can be used on both sides of every join. -/
def Owned (limit : Nat) (h : Heap) (e : StreamCall) (t : Heap) :=
  forall g d, (context h).Perm g -> (context t).Perm d -> Access limit h g e t d

theorem owned : Step limit h e t <-> Owned limit h e t := by
  constructor
  . intro step g d pre post
    cases step with
    | alloc size handle pos move =>
      exact .alloc size handle pos ((transition_iff pre post).mpr ((transition_iff .rfl .rfl).mp move))
    | free handle move =>
      exact .free handle ((transition_iff pre post).mpr ((transition_iff .rfl .rfl).mp move))
    | refused => exact .refused pre post
  . exact fun all => all _ _ .rfl .rfl

theorem changes {cs : Calls} (path : Api.Path (Step limit) h cs t) : Changes limit h t := by
  induction path with
  | nil => exact .done _
  | cons step _ ih =>
    refine .cons ?_ ih
    cases step with
    | alloc _ _ _ move | free _ move =>
      exact Allocator.changed ((transition_iff .rfl .rfl).mp move)
    | refused => exact .unchanged _

/-- A successful reply identifies the next unissued allocation.
The previous heap contains no bytes under that identity. -/
theorem fresh {n r : Int64} (hit : Step limit h (request n r) t) (ok : Not (r = -1)) :
    0 < n /\ n.toInt.toNat <= limit /\ r.toInt.toNat = (next h).id /\
    lookup h r.toInt.toNat = none := by
  generalize eq : request n r = e at hit
  cases hit with
  | free => cases eq
  | refused => cases eq; contradiction
  | alloc size handle pos move =>
    cases eq
    have run := (transition_iff .rfl .rfl).mp move
    rw [Allocator.perform, Option.map_eq_some_iff] at run
    let .intro (out, p) (.intro malloc same) := run
    cases same
    let .intro fits (.intro addr (.intro unused _)) := Language.Memory.malloc_context malloc
    simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero, Int64.toInt_ofNat_of_lt size,
      Int64.toInt_ofNat_of_lt handle, Int.toNat_natCast]
    exact .intro (by omega) (.intro fits (.intro (congrArg Address.id addr) unused))

private theorem frees {v : Int64} (hit : Step limit h (release v) t) :
    exists id, id < 2^63 /\ v = Int64.ofNat id /\ Memory.free h {id} = some t := by
  generalize eq : release v = e at hit
  cases hit with
  | alloc => cases eq
  | refused => cases eq
  | free handle move =>
    have run := (transition_iff .rfl .rfl).mp move
    simp only [Allocator.perform, Option.map_eq_some_iff, Prod.mk.injEq, and_true,
      exists_eq_right] at run
    cases eq
    exact .intro _ (.intro handle (.intro rfl run))

theorem noReuse {u w : Heap} {cs : Calls} {v : Int64}
    (first : Step limit h (release v) t) (later : Api.Path (Step limit) t cs u) :
    Not (Step limit u (release v) w) := by
  intro second
  let .intro x (.intro hx (.intro a freed)) := frees first
  let .intro y (.intro hy (.intro b again)) := frees second
  have same := congrArg Int64.toInt (a.symm.trans b)
  rw [Int64.toInt_ofNat_of_lt hx, Int64.toInt_ofNat_of_lt hy] at same
  have ids := Int.ofNat_inj.mp same
  subst y
  let .intro data live := (free_exact.mp again).2.1
  rw [stale_after freed (changes later)] at live
  cases live

def Runs (limit : Nat) (h t : Heap) :=
  WithEffects (Buffer.theory limit) Buffer.stepSlot (Allocator.heap h) (Allocator.heap t)

/-- This agreement covers the exact suffix, the result, and ownership
throughout every consumed buffer operation. No other service is enabled. -/
theorem exact (limit : Nat) (h t : Heap)
    (ty : Ty) (a : Stmt) (env : EvalEnv) (cs : Calls) (z : EvalResult) (rest : Calls)
    (scope : Supported a) (prog : Program) :
    Runs limit h t ty a env cs z rest <->
    (exists n, forall m, n <= m ->
      Primitive.Success (evalStmt {} prog ty env m a) {remainingCalls := cs} z
        {remainingCalls := rest}) /\
    exists used, cs = used ++ rest /\ Api.Path (Owned limit) h used t := by
  have eq : Step limit = Owned limit :=
    funext fun _ => funext fun _ => funext fun _ => propext owned
  rw [Runs, (agreement limit).eventual _ _ _ _ _ _ _ _ scope prog, eq]

private theorem splitPath (xs ys : Calls) (run : Api.Path (Step limit) h (xs ++ ys) t) :
    exists u, Api.Path (Step limit) h xs u /\ Api.Path (Step limit) u ys t := by
  induction xs generalizing h with
  | nil => exact .intro h (.intro (.nil _) run)
  | cons e xs ih =>
    cases run with
    | cons first tail =>
      let .intro u (.intro start stop) := ih tail
      exact .intro u (.intro (.cons first start) stop)

/-- A statement cannot consume two successful releases of one handle.
No restriction applies to calls after the consumed prefix. -/
theorem noDoubleFree {ty : Ty} {a : Stmt} {env : EvalEnv} {z : EvalResult}
    (v : Int64) (before between after rest : Calls) :
    Not (Runs limit h t ty a env
      ((before ++ release v :: (between ++ release v :: after)) ++ rest) z rest) := by
  intro run
  let .intro used (.intro eq path) := (((agreement limit).exact ..).mp run).2
  rw [<- List.append_cancel_right eq] at path
  let .intro _ (.intro _ tail) := splitPath before _ path
  cases tail with
  | cons first later =>
    let .intro _ (.intro steps last) := splitPath between _ later
    cases last with
    | cons second _ => exact noReuse first steps second

end Gnosis.Verifier.Stream.Statement.Buffers
