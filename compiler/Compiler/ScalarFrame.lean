import Compiler.ScalarAgreement
import Compiler.ScalarOrder
import Compiler.Render

/-! Live named cells in a single private frame. Cell names refer to
abstract storage, with no claim about the physical layout of allocas. -/
namespace Gnosis.Compiler.Machine.Scalar
open Gnosis.Language

def Fits : Ty -> Word -> Prop
  | .bool, .bit _ | .i32, .w32 _ | .u32, .w32 _ | .i64, .w64 _ | .ptr, .ptr _ => True
  | _, _ => False

structure Ready (slots : List Local) (m : Store) (mem : Memory) : Prop where
  separate : distinct slots = true
  agrees : Frame slots m mem
  init : forall i c, slots[i]? = some c -> Exists fun w => m i = some w /\ Fits c.ty w

def put (mem : Memory) (cell : Local) (w : Word) : Memory :=
  fun p => if p = cell.pointer then some w else mem p

variable {slots : List Local} {m : Store} {mem : Memory} {c : Local} {w : Word} {i : Nat}

theorem apart (h : distinct slots = true) {j : Nat} {d : Local}
    (hi : slots[i]? = some c) (hj : slots[j]? = some d) (ne : Not (i = j)) :
    Not (c.pointer = d.pointer) := by
  simp only [distinct, decide_eq_true_eq, List.nodup_iff_pairwise_ne,
    List.pairwise_iff_getElem] at h
  have loc : forall (j : Nat) d, slots[j]? = some d ->
      (slots.map Local.pointer)[j]? = some d.pointer := by
    intro j d hj
    simp [List.getElem?_map, hj]
  cases List.getElem?_eq_some_iff.mp (loc _ _ hi) with | intro a ea =>
  cases List.getElem?_eq_some_iff.mp (loc _ _ hj) with | intro b eb =>
  rw [<- ea, <- eb]
  by_cases lt : i < j
  . exact h i j a b lt
  . exact Ne.symm (h j i b a (by omega))

theorem Ready.load (h : Ready slots m mem) (hit : slots[i]? = some c) :
    Exists fun v => mem c.pointer = some v /\ Fits c.ty v := by
  rw [h.agrees _ _ hit]
  exact h.init _ _ hit

theorem Ready.assign (h : Ready slots m mem) (hit : slots[i]? = some c) (fit : Fits c.ty w) :
    Ready slots (store m i w) (put mem c w) := by
  refine .mk h.separate ?_ ?_
  . intro j d hd
    by_cases eq : j = i
    . subst j
      rw [hd] at hit
      cases hit
      simp [store, put]
    . simp [store, put, eq, apart h.separate hd hit eq, h.agrees j d hd]
  . intro j d hd
    by_cases eq : j = i
    . subst j
      rw [hd] at hit
      cases hit
      exact .intro w (.intro (by simp [store]) fit)
    . simp only [store, ite_eq_right eq]
      exact h.init _ _ hd

theorem Ready.extend (h : Ready slots m mem) (sep : distinct (slots ++ [c]) = true)
    (fit : Fits c.ty w) :
    Ready (slots ++ [c]) (store m slots.length w) (put mem c w) := by
  have last : (slots ++ [c])[slots.length]? = some c := List.getElem?_concat_length
  refine .mk sep ?_ ?_
  . intro j d hj
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    simp at lt
    by_cases eq : j = slots.length
    . subst j
      rw [last] at hj
      cases hj
      simp [put, store]
    . have diff := apart sep hj last eq
      rw [List.getElem?_append_left (by omega)] at hj
      simp [put, store, eq, diff, h.agrees _ _ hj]
  . intro j d hj
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    simp at lt
    by_cases eq : j = slots.length
    . subst j
      rw [last] at hj
      cases hj
      exact .intro w (.intro (by simp [store]) fit)
    . rw [List.getElem?_append_left (by omega)] at hj
      simp only [store, ite_eq_right eq]
      exact h.init _ _ hj

/-- Drop a whole suffix without rolling back writes to surviving cells. -/
theorem Ready.leave {tail : List Local} (h : Ready (slots ++ tail) m mem) :
    Ready slots m mem := by
  have head : forall (j : Nat) d, slots[j]? = some d -> (slots ++ tail)[j]? = some d := by
    intro j d hj
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).choose, hj]
  refine .mk ?_ (fun j d hj => h.agrees j d (head j d hj)) (fun j d hj => h.init j d (head j d hj))
  have sep := h.separate
  simp only [distinct, decide_eq_true_eq, List.map_append, List.nodup_append] at *
  exact sep.1

def Inputs : List Local -> List Word -> Prop
  | [], [] => True
  | x :: xs, v :: vs => Fits x.ty v /\ Inputs xs vs
  | _, _ => False

def install (base : Memory) : List Local -> List Word -> Memory
  | x :: xs, v :: vs => put (install base xs vs) x v
  | _, _ => base

/-- The argument at position zero occupies the highest parameter slot. -/
theorem enter (base : Memory) (params : List Local) (args : List Word)
    (sep : distinct params.reverse = true) (typed : Inputs params args) :
    Ready params.reverse (frame args) (install base params args) := by
  induction params generalizing args with
  | nil =>
    cases args with
    | cons => cases typed
    | nil => exact .mk sep (by simp [Frame]) (by simp)
  | cons x xs ih =>
    cases args with
    | nil => cases typed
    | cons v vs =>
      have size : xs.length = vs.length := by
        suffices forall (ys : List Local) (ws : List Word), Inputs ys ws -> ys.length = ws.length from
          this xs vs typed.2
        intro ys
        induction ys with
        | nil => intro ws h; cases ws <;> simp [Inputs] at *
        | cons y ys hyp =>
          intro ws ok
          cases ws with
          | nil => cases ok
          | cons w ws => simp [hyp _ ok.2]
      rw [List.reverse_cons] at sep |-
      have tail := ih vs (by
        simp only [distinct, decide_eq_true_eq, List.map_append, List.nodup_append] at sep |-
        exact sep.1) typed.2
      simpa only [frame, install, List.length_reverse, size] using tail.extend sep typed.1

/-- Connect the actual successful renderer, including its emitted lines,
to the typed expression simulation and an initialized named frame. -/
theorem rendered {e : Term} {s t : GenState} {v : Operand} (ready : Ready slots m mem)
    (ok : (renderTerm slots e).run s = .ok (v, t)) :
    Exists fun out : Output =>
      compile slots s.nextTemp e = some out /\
      (exists ds, Ordered slots s.nextTemp [] out.code out.next ds /\ Known ds out.result) /\
      v = .mk out.result.ty out.result.text /\
      t = { s with
        nextTemp := out.next
        bodyRev := (out.code.map Line.text).reverse ++ s.bodyRev } /\
      forall (b : Bank) (k : Word -> Trace Word),
        run mem out.code b (fun bank => Trace.read (out.result.read bank) >>= k) =
          (eval m e >>= k) := by
  unfold StateT.run renderTerm at ok
  cases h : compile slots s.nextTemp e with
  | none => rw [h] at ok; cases ok
  | some out =>
    rw [h] at ok
    simp only [Output.emit, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [<- ok.1, <- ok.2]
    exact .intro out (.intro rfl (.intro (ordered h)
      (.intro rfl (.intro rfl (expression ready.agrees h)))))

end Gnosis.Compiler.Machine.Scalar
