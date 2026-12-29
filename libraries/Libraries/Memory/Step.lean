import Libraries.Memory.Table

namespace Gnosis.Libraries.Memory

namespace Allocator

open Api Object
open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 pack3 pack4 triple vector)

def raw (limit : Nat) (h : Heap) (op : Request) (out : Data) :=
  Holds theory stepSlot (args (natCode limit) (heap h) (request op) out)

local macro "expand_step" : tactic =>
  `(tactic| (unfold raw; change Run theory (single _) stepBody <-> _; simp [
              stepBody, mallocBody, callocBody, freeBody, reallocBody, readBody, writeBody,
              request, address, Services.event, Services.tagTerm, Services.quote, taggedCode,
              tagCode, pairResult, sizeArgs, editArgs,
              hide, Run.test, Run.choice, Run.pair, Run.invoke, Run.existsValue,
              Expr.getLit, Expr.get, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, succ, single, Api.bind,
              pack3, pack4, Services.pair, Services.fork, Services.triple, args, and_assoc]))

variable (limit : Nat) (h : Heap) (p : Address) (n : Nat) (out : Data)

private theorem malloc_rule :
    raw limit h (.malloc n) out <->
      exists t id xs, out = .fork t (.fork .leaf (.fork id .leaf)) /\
        Holds theory sizeSlot (sizeArgs (natCode limit) .leaf (natCode n) .leaf xs) /\
        Holds theory issueSlot (args (heap h) xs id t) := by
  expand_step

private theorem calloc_rule (c w : Nat) :
    raw limit h (.calloc c w) out <->
      exists t id n xs, out = .fork t (.fork .leaf (.fork id .leaf)) /\
        Holds theory timesSlot (triple (natCode c) (natCode w) n) /\
        Holds theory sizeSlot (sizeArgs (natCode limit) .leaf n (.fork .leaf .leaf) xs) /\
        Holds theory issueSlot (args (heap h) xs id t) := by
  expand_step

private theorem zero_iff (i : Nat) : natCode i = .leaf <-> i = 0 := by
  cases i <;> simp [natCode]

private theorem free_rule :
    raw limit h (.free p) out <->
      p.offset = 0 /\ exists t old, out = .fork t .leaf /\
        Holds theory editSlot (editArgs (heap h) (natCode p.id) old .leaf t) := by
  rw [<- zero_iff]
  expand_step

private theorem realloc_rule :
    raw limit h (.realloc p n) out <->
      p.offset = 0 /\ exists t id old gone xs, out = .fork t (.fork .leaf (.fork id .leaf)) /\
        Holds theory editSlot (editArgs (heap h) (natCode p.id) old .leaf gone) /\
        Holds theory sizeSlot (sizeArgs (natCode limit) old (natCode n) .leaf xs) /\
        Holds theory issueSlot (args gone xs id t) := by
  rw [<- zero_iff]
  expand_step

private theorem read_rule :
    raw limit h (.read p n) out <->
      exists bs old gone, out = .fork (heap h) (.fork (.fork .leaf .leaf) bs) /\
        Holds theory editSlot (editArgs (heap h) (natCode p.id) old .leaf gone) /\
        Holds theory fetchSlot (args old (natCode p.offset) (natCode n) bs) := by
  expand_step

private theorem write_rule (bs : List UInt8) :
    raw limit h (.write p bs) out <->
      exists t old xs, out = .fork t .leaf /\
        Holds theory editSlot (editArgs (heap h) (natCode p.id) old (.fork .leaf xs) t) /\
        Holds theory overwrite (args old (natCode p.offset) (encode (initialized bs)) xs) := by
  expand_step

private def Returns (op : Request) :=
  exists t r, perform limit h op = some (t,r) /\ out = answer t r

private theorem map_result {X : Type} (z : Option X) (f : X -> Prod Heap Reply) :
    (exists t r, z.map f = some (t,r) /\ out = answer t r) <->
      exists x, z = some x /\ out = answer (f x).1 (f x).2 := by
  cases z with
  | none => simp
  | some a => cases e : f a; simp [e, and_assoc]

private theorem fresh_size (k : Nat) (a : Option UInt8) (xs : Data) :
    Holds theory sizeSlot (sizeArgs (natCode limit) .leaf (natCode k) (byteCode a) xs) <->
      k <= limit /\ xs = encode (List.replicate k a) := by
  simpa [encode, vector] using size_exact limit [] k a xs

private theorem create (k : Nat) (a : Option UInt8) :
    (exists t id xs, out = .fork t (.fork .leaf (.fork id .leaf)) /\
      Holds theory sizeSlot (sizeArgs (natCode limit) .leaf (natCode k) (byteCode a) xs) /\
      Holds theory issueSlot (args (heap h) xs id t)) <->
    k <= limit /\ out = answer (issue h (List.replicate k a)).1 (.address (next h)) := by
  constructor
  . intro ok
    let .intro t (.intro id (.intro xs (.intro eq (.intro size alloc)))) := ok
    let .intro fits data := (fresh_size limit k a xs).mp size
    subst xs
    let .intro i res := (issue_exact ..).mp alloc
    subst id t
    exact .intro fits eq
  . intro ok
    exact .intro _ (.intro _ (.intro _ (.intro ok.2 (.intro
      ((fresh_size limit k a _).mpr (.intro ok.1 rfl))
      ((issue_exact ..).mpr (.intro rfl rfl))))))

private theorem malloc_exact :
    raw limit h (.malloc n) out <-> Returns limit h out (.malloc n) := by
  rw [malloc_rule, Returns, perform, map_result]
  apply (create limit h out n none).trans
  by_cases fits : n <= limit <;> simp [malloc, fits, allocated, issue]

private theorem zero_exact (c w : Nat) :
    raw limit h (.calloc c w) out <-> Returns limit h out (.calloc c w) := by
  rw [calloc_rule, Returns, perform, map_result]
  simp only [times_exact]
  have result :
      (exists x, calloc limit h c w = some x /\
        out = answer (allocated x).1 (allocated x).2) <->
      c * w <= limit /\ out = answer (issue h (List.replicate (c*w) (some 0))).1
        (.address (next h)) := by
    by_cases fits : c*w <= limit <;> simp [calloc, fits, allocated, issue]
  rw [result, <- create limit h out (c*w) (some 0)]
  constructor
  . intro ok
    let .intro t (.intro id (.intro _ (.intro xs (.intro eq (.intro rfl rest))))) := ok
    exact .intro t (.intro id (.intro xs (.intro eq rest)))
  . intro ok
    let .intro t (.intro id (.intro xs (.intro eq rest))) := ok
    exact .intro t (.intro id (.intro _ (.intro xs (.intro eq (.intro rfl rest)))))

private theorem remove_exact :
    raw limit h (.free p) out <-> Returns limit h out (.free p) := by
  rw [free_rule, Returns, perform, map_result]
  constructor
  . intro ok
    let .intro zero (.intro t (.intro old (.intro eq gone))) := ok
    let .intro xs (.intro live (.intro _ res)) := (edit_exact h p.id old none t).mp gone
    subst t
    exact .intro _ (.intro (free_exact.mpr (.intro zero (.intro (.intro xs live) rfl))) eq)
  . intro ok
    let .intro t (.intro done eq) := ok
    let .intro zero (.intro (.intro xs live) res) := free_exact.mp done
    subst t
    exact .intro zero (.intro _ (.intro _ (.intro eq
      ((edit_exact h p.id _ none _).mpr (.intro xs (.intro live (.intro rfl rfl)))))))

private theorem resize_exact :
    raw limit h (.realloc p n) out <-> Returns limit h out (.realloc p n) := by
  rw [realloc_rule, Returns, perform, map_result]
  constructor
  . intro ok
    let .intro zero (.intro t (.intro id (.intro old (.intro gone (.intro xs
      (.intro eq (.intro edit (.intro size alloc)))))))) := ok
    let .intro src (.intro live (.intro before after)) := (edit_exact h p.id old none gone).mp edit
    subst old gone
    let .intro fits data := (size_exact limit src n none xs).mp size
    subst xs
    let .intro ptr res := (issue_exact ..).mp alloc
    subst id t
    have release : free h p = some (h.set (p.id - 1) none) := free_exact.mpr
      (.intro zero (.intro (.intro src live) rfl))
    refine .intro (issue _ (resized src n)) (.intro ?_ eq)
    exact realloc_exact.mpr (.intro fits
      (.intro src (.intro _ (.intro live (.intro release rfl)))))
  . intro ok
    let .intro (t, q) (.intro success eq) := ok
    let .intro fits (.intro src (.intro gone (.intro live (.intro release res)))) :=
      realloc_exact.mp success
    let .intro zero (.intro _ retired) := free_exact.mp release
    subst gone
    rw [res] at eq
    exact .intro zero (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
      (.intro eq (.intro ((edit_exact h p.id _ none _).mpr
        (.intro src (.intro live (.intro rfl rfl)))) (.intro
        ((size_exact limit src n none _).mpr (.intro fits rfl))
        ((issue_exact _ (resized src n) _ _).mpr (.intro rfl rfl))))))))))

private theorem load_exact :
    raw limit h (.read p n) out <-> Returns limit h out (.read p n) := by
  rw [read_rule, Returns, perform, map_result]
  constructor
  . intro ok
    let .intro bs (.intro old (.intro gone (.intro eq (.intro edit fetch)))) := ok
    let .intro src (.intro live (.intro data _)) := (edit_exact h p.id old none gone).mp edit
    subst old
    let .intro vs (.intro success same) := (fetch_exact ..).mp fetch
    subst bs
    exact .intro vs (.intro (by simp [Memory.read, live, success]) eq)
  . intro ok
    let .intro vs (.intro load eq) := ok
    let .intro src (.intro live fetch) := Option.bind_eq_some_iff.mp load
    refine .intro (payload vs) (.intro (encode src)
      (.intro (heap (h.set (p.id - 1) none)) (.intro eq (.intro ?_ ((fetch_exact ..).mpr (.intro vs (.intro fetch rfl)))))))
    exact (edit_exact h p.id _ none _).mpr (.intro src (.intro live (.intro rfl rfl)))

private theorem store_exact (bs : List UInt8) :
    raw limit h (.write p bs) out <-> Returns limit h out (.write p bs) := by
  rw [write_rule, Returns, perform, map_result]
  constructor
  . intro ok
    let .intro t (.intro old (.intro xs (.intro eq (.intro edit patch)))) := ok
    let .intro src (.intro live data) := edit_live h p.id old _ t edit
    subst old
    rw [overwrite_iff, patch_exact] at patch
    let .intro bound bytes := patch
    subst xs
    let dst := splice src p.offset (initialized bs)
    let .intro _ (.intro _ (.intro _ result)) :=
      (edit_exact h p.id _ (some dst) t).mp edit
    subst t
    refine .intro _ (.intro (write_exact.mpr (.intro src (.intro dst
      (.intro live (.intro ?_ rfl))))) eq)
    exact (patch_iff ..).mpr (.intro (by simpa [initialized] using bound) rfl)
  . intro ok
    let .intro t (.intro success eq) := ok
    let .intro src (.intro dst (.intro live (.intro patch result))) := write_exact.mp success
    subst t
    refine .intro _ (.intro (encode src) (.intro (encode dst) (.intro eq (.intro ?_ ?_))))
    . exact (edit_exact h p.id _ (some dst) _).mpr (.intro src (.intro live (.intro rfl rfl)))
    . rw [overwrite_iff, <- adequate]
      exact patch

/-- Recover *both* outputs, even when an SL trace hides the entire
successor table. No well-formedness premise on the output code. -/
theorem step_exact (op : Request) :
    raw limit h op out <->
      exists t r, perform limit h op = some (t,r) /\ out = answer t r := by
  cases op with
  | malloc k => exact malloc_exact ..
  | calloc c w => exact zero_exact ..
  | free a => exact remove_exact ..
  | realloc a k => exact resize_exact ..
  | read a k => exact load_exact ..
  | write a bs => exact store_exact ..

def StepQuery (op : Request) (t : Heap) (r : Reply) :=
  Api.Provable theory stepSlot (args (natCode limit) (heap h) (request op) (answer t r))

theorem step_iff (op : Request) (t : Heap) (r : Reply) :
    StepQuery limit h op t r <-> perform limit h op = some (t,r) := by
  rw [StepQuery, adequate]
  apply (step_exact limit h _ op).trans
  constructor
  . intro ok
    let .intro u (.intro s (.intro run eq)) := ok
    let .intro e f := answer_inj eq
    subst u s
    exact run
  . intro ok
    exact .intro t (.intro r (.intro ok rfl))

theorem rejected (op : Request) :
    perform limit h op = none <-> forall result, Not (raw limit h op result) := by
  simp only [step_exact]
  cases perform limit h op with
  | none => simp
  | some z =>
    cases z with
    | mk u r =>
      constructor
      . intro no; cases no
      . intro no
        exact False.elim (no (answer u r) (.intro u (.intro r (.intro rfl rfl))))

end Allocator

end Gnosis.Libraries.Memory
