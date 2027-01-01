import Compiler.Scalar

/-! Simulation for the same typed instructions consumed by Render.lean.
Logical slots are related to concrete frame names by a separate premise. -/
namespace Gnosis.Compiler.Machine.Scalar
open Gnosis.Language

def Frame (slots : List Local) (m : Store) (mem : Memory) : Prop :=
  forall i cell, slots[i]? = some cell -> mem cell.pointer = m i

variable {slots : List Local} {m : Store} {mem : Memory} {l : Layout} {i : Nat}

private theorem arguments (l : Layout) (b : Bank) (is : List Nat) (xs : List Ref)
    (h : refs l is = some xs) : readArgs b xs = Blocks.fetch (l.resolve b) is := by
  induction is generalizing xs with
  | nil => simp [refs] at h; subst xs; rfl
  | cons j js ih =>
    cases hj : l.loc j <;> cases ht : refs l js <;>
      simp [refs, hj, ht, bind, Option.bind, pure] at h
    subst xs
    simp only [readArgs, Blocks.fetch, Layout.resolve, hj, Option.bind_some, ih _ ht]

def Action.eval (mem : Memory) (b : Bank) : Action -> Trace Word
  | .constant _ w => .done w
  | .instruction c => c.eval mem b

theorem selected (frame : Frame slots m mem) (b : Bank) {op : Blocks.Op} {a : Action}
    (h : select slots l op = some a) :
    a.eval mem b = op.step m (l.resolve b) := by
  cases op with
  | trap => cases h
  | lit t w =>
    simp only [select] at h
    split at h <;> cases h
    rfl
  | load j =>
    cases hj : slots[j]? <;> simp [select, hj, bind, Option.bind] at h
    rw [<- h.2]
    simp [Action.eval, RHS.eval, Blocks.Op.step, frame _ _ hj]
  | un op j =>
    cases hj : l.loc j <;> simp [select, hj, bind, Option.bind] at h
    rw [<- h.2]
    simp [Action.eval, RHS.eval, Blocks.Op.step, Layout.resolve, hj]
  | bin op j k =>
    cases hj : l.loc j <;> cases hk : l.loc k <;>
      simp [select, hj, hk, bind, Option.bind] at h
    rw [<- h.2]
    simp [Action.eval, RHS.eval, Blocks.Op.step, Layout.resolve, hj, hk]
  | call op is =>
    cases hx : refs l is <;> simp [select, hx, bind, Option.bind] at h
    rw [<- h.2]
    simp [Action.eval, RHS.eval, Blocks.Op.step, arguments l b _ _ hx]
    cases Blocks.fetch (l.resolve b) is <;> rfl

/-- The next printed name and the next service position are free. -/
def Live (l : Layout) (i : Nat) : Prop :=
  forall j t k, l.loc j = some (.reg t k) ->
    match k with
    | .temp n => n < l.next
    | .effect n => n < i

theorem Live.add (h : Live l i) (a : Action) : Live (l.add i a) (i+1) := by
  intro j t k hj
  by_cases eq : j = i
  . cases a with
    | constant => simp [Layout.add, eq] at hj
    | instruction c =>
      simp [Layout.add, eq] at hj
      rw [<- hj.2]
      by_cases u : c.ty = .unit <;> simp [Layout.add, dest, u]
  . cases a <;> simp [Layout.add, eq] at hj <;>
      have hk := h _ _ _ hj <;> cases k <;> simp [Layout.add] at hk |- <;> first | omega | split <;> omega

private theorem constant (l : Layout) (i : Nat) (t : Ty) (w : Word) (b : Bank) :
    (l.add i (.constant t w)).resolve b = store (l.resolve b) i w := by
  funext j
  by_cases eq : j = i <;> simp [Layout.add, Layout.resolve, Ref.read, store, eq]

private theorem push (h : Live l i) (c : RHS) (w : Word) (b : Bank) :
    (l.add i (.instruction c)).resolve (write b (dest l i c) w) =
      store (l.resolve b) i w := by
  funext j
  by_cases eq : j = i
  . simp [Layout.add, Layout.resolve, Ref.read, store, eq, write]
  simp only [Layout.add, Layout.resolve, store, ite_eq_right eq]
  cases hj : l.loc j with
  | none => rfl
  | some x =>
    cases x with
    | lit => rfl
    | reg t id =>
      have lt := h _ _ _ hj
      have ne : Not (id = dest l i c) := by
        cases id <;> by_cases u : c.ty = .unit <;> simp [dest, u] at lt |- <;> omega
      simp [Ref.read, write, ne]

variable {A : Type}

/-- Each block temporary resolves to the same word after selection,
including the response to each void operation in the abstract trace. -/
theorem correspondence (frame : Frame slots m mem) (ops : List Blocks.Op) (live : Live l i)
    {p : Plan} (h : lower slots ops i l = some p) (b : Bank) (k : Store -> Trace A) :
    run mem p.code b (fun s => k (p.out.resolve s)) = Blocks.steps m ops i (l.resolve b) k := by
  induction ops generalizing l i p b with
  | nil => simp [lower] at h; subst p; rfl
  | cons op ops ih =>
    cases hs : select slots l op with
    | none => simp [lower, hs] at h
    | some a =>
      cases ht : lower slots ops (i+1) (l.add i a) with
      | none => simp [lower, hs, ht] at h
      | some tail =>
        rw [Blocks.steps, <- selected frame b hs]
        have next := ih (live.add a) ht
        cases a with
        | constant t w =>
          simp [lower, hs, ht] at h
          subst p
          rw [next, constant]
          rfl
        | instruction c =>
          simp [lower, hs, ht] at h
          subst p
          simp only [run, Action.eval]
          congr 1
          funext w
          rw [next, push live]


/-- A successful compilation preserves the interaction tree and passes
the resulting word to any continuation. The initial SSA bank is arbitrary. -/
theorem expression (frame : Frame slots m mem) {start : Nat} {e : Term} {out : Output}
    (h : compile slots start e = some out) (b : Bank) (k : Word -> Trace A) :
    run mem out.code b (fun s => Trace.read (out.result.read s) >>= k) =
      (eval m e >>= k) := by
  cases hp : lower slots (Blocks.emit 0 e).ops 0 (initial start) with
  | none => simp [compile, hp] at h
  | some p =>
    cases hr : p.out.loc ((Blocks.emit 0 e).dst 0) with
    | none => simp [compile, hp, hr] at h
    | some r =>
      simp [compile, hp, hr] at h
      subst out
      let q := fun (s : Store) => Trace.read (s ((Blocks.emit 0 e).dst 0)) >>= k
      have live : Live (initial start) 0 := by intro _ _ _ h; cases h
      have sim := correspondence frame _ live hp b q
      rw [Blocks.expression _ _ _ _ q k (by
        intro s v _ hv
        unfold q
        rw [hv]
        rfl)] at sim
      simpa only [q, Layout.resolve, hr, Option.bind_some] using sim

end Gnosis.Compiler.Machine.Scalar
