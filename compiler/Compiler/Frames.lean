import Compiler.Blocks

/-! A finite storage implementation of the block machine. Scalar cells
contain little-endian bytes. Pointer identities stay opaque. This is a
model of non-addressable local slots, not an LLVM allocation model. -/
namespace Gnosis.Compiler.Machine.Blocks.Frames

def bytes : Nat -> Nat -> List UInt8
  | 0, _ => []
  | n+1, x => UInt8.ofNat x :: bytes n (x / 256)

def unpack : List UInt8 -> Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * unpack bs

theorem bytes_length (n x : Nat) : (bytes n x).length = n := by
  induction n generalizing x <;> simp [bytes, *]

theorem unpack_bytes (n x : Nat) (fits : x < 256^n) : unpack (bytes n x) = x := by
  induction n generalizing x with
  | zero => simp at fits; simp [bytes, unpack, fits]
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    rw [bytes, unpack, ih _ (by omega), UInt8.toNat_ofNat']
    exact Nat.mod_add_div x 256

inductive Cell where
  | scalar (data : List UInt8)
  | ptr (id : Nat)
  | void
  | unsupported

def pack : Word -> Cell
  | .w64 x => .scalar (bytes 8 x.toNat)
  | .w32 x => .scalar (bytes 4 x.toNat)
  | .bit x => .scalar (bytes 1 x.toNat)
  | .ptr i => .ptr i
  | .void => .void
  | .unsupported => .unsupported

def decode : Cell -> Option Word
  | .scalar data => match data.length with
    | 1 => if unpack data < 2 then some (.bit (BitVec.ofNat 1 (unpack data))) else none
    | 4 => some (.w32 (BitVec.ofNat 32 (unpack data)))
    | 8 => some (.w64 (BitVec.ofNat 64 (unpack data)))
    | _ => none
  | .ptr i => some (.ptr i)
  | .void => some .void
  | .unsupported => some .unsupported

theorem decode_pack (w : Word) : decode (pack w) = some w := by
  cases w with
  | w64 x => simp [decode, pack, bytes_length, unpack_bytes 8 _ x.isLt]
  | w32 x => simp [decode, pack, bytes_length, unpack_bytes 4 _ x.isLt]
  | bit x =>
    have h : x.toNat < 2 := x.isLt
    simp [decode, pack, bytes_length, unpack_bytes 1 x.toNat (by omega), h]
  | _ => rfl

abbrev Bank := Array (Option Cell)

def view (mem : Bank) : Store :=
  fun i => mem[i]?.join.bind decode

def set (mem : Bank) (i : Nat) (w : Word) :=
  mem.setIfInBounds i (some (pack w))

theorem view_set {mem : Bank} {i : Nat} (w : Word) (inside : i < mem.size) :
    view (set mem i w) = store (view mem) i w := by
  funext j
  by_cases eq : j = i
  . subst j
    simp [view, set, inside, store, decode_pack]
  . simp [view, set, eq, Ne.symm eq, store]

def locals : Table -> Nat
  | [] => 0
  | b :: bs =>
    match b.last with
    | .write i _ _ | .invoke _ _ _ i _ => max (i + 1) (locals bs)
    | _ => locals bs

def Enough (bs : Table) (mem : Bank) := locals bs <= mem.size

def initBank (n : Nat) : List Word -> Bank
  | [] => Array.replicate n none
  | x :: xs => set (initBank n xs) xs.length x

def fresh (bs : Table) (args : List Word) :=
  initBank (max args.length (locals bs)) args

theorem size_init (n : Nat) (args : List Word) : (initBank n args).size = n := by
  induction args <;> simp [initBank, set, *]

theorem fresh_enough (bs : Table) (args : List Word) : Enough bs (fresh bs args) := by
  simp [Enough, fresh, size_init]
  exact Nat.le_max_right ..

theorem view_init (n : Nat) (args : List Word) (fits : args.length <= n) :
    view (initBank n args) = frame args := by
  induction args with
  | nil =>
    funext i
    simp only [view, initBank, Array.getElem?_replicate, frame]
    split <;> rfl
  | cons x xs ih =>
    rw [List.length_cons] at fits
    rw [initBank, view_set _ (by rw [size_init]; omega), ih (by omega), frame]

theorem view_fresh (bs : Table) (args : List Word) :
    view (fresh bs args) = frame args :=
  view_init _ _ (Nat.le_max_left ..)

def Room (n : Nat) : Tail -> Prop
  | .write i _ _ | .invoke _ _ _ i _ => i < n
  | _ => True

theorem room {bs : Table} {b : Block} {mem : Bank} (ok : Enough bs mem) (hit : List.Mem b bs) :
    Room mem.size b.last := by
  unfold Enough at ok
  induction hit with
  | head =>
    rw [locals] at ok
    split at ok <;> simp_all [Room] <;> omega
  | tail _ _ ih =>
    apply ih
    rw [locals] at ok
    split at ok <;> omega

abbrev Engine := Table -> Nat -> Bank -> Trace Exit

def go (next : Engine) (bs : Table) (mem : Bank) : Edge -> Trace Exit
  | some pc => next bs pc mem
  | none => .done (.next (view mem))

def write (next : Engine) (bs : Table) (mem : Bank) (i : Nat) (w : Word) (to : Edge) :=
  if i < mem.size then go next bs (set mem i w) to else .fault

def finish (p : Program) (next : Engine) (bs : Table) (mem : Bank) (r : Store) :
    Tail -> Trace Exit
  | .jump to => go next bs mem to
  | .write dst src to => match r src with
    | none => .fault
    | some w => write next bs mem dst w to
  | .ret src => match r src with
    | none => .fault
    | some v => .done (.ret v)
  | .cond src yes no => match r src with
    | some (.bit b) => next bs (if b == 1 then yes else no) mem
    | _ => .fault
  | .invoke sym a b dst to =>
    match r a, r b, lookup p sym.name with
    | some x, some y, some callee => do
      let out <- next callee 0 (fresh callee (sym.args x y))
      match out with
      | .next _ => .fault
      | .ret v => write next bs mem dst v (some to)
    | _, _, _ => .fault
  | .trap => .fault

def run (p : Program) : Nat -> Engine
  | 0 => fun _ _ _ => .timeout
  | f+1 => fun bs pc mem => match bs[pc]? with
    | none => .fault
    | some b => steps (view mem) b.defs 0 (fun _ => none)
      (fun r => finish p (run p f) bs mem r b.last)

def execute (p : Program) (args : List Word) (fuel : Nat) : Trace Word :=
  match lookup p p.entry with
  | none => .fault
  | some bs => do
    let out <- run p fuel bs 0 (fresh bs args)
    match out with
    | .next _ => .fault
    | .ret v => .done v

def Agrees (next : Engine) (abstractRun : Runner) :=
  forall bs pc mem, Enough bs mem -> next bs pc mem = abstractRun bs pc (view mem)

variable {next : Engine} {step : Runner} {bs : Table} {mem : Bank}

theorem go_eq (ih : Agrees next step) (ok : Enough bs mem) (to : Edge) :
    go next bs mem to = jump step bs to (view mem) := by
  cases to
  . rfl
  . exact ih _ _ _ ok

theorem write_eq (ih : Agrees next step) (ok : Enough bs mem) {i : Nat} (inside : i < mem.size)
    (v : Word) (to : Edge) :
    write next bs mem i v to = jump step bs to (store (view mem) i v) := by
  have still : Enough bs (set mem i v) := by simpa [Enough, set] using ok
  rw [write, ite_eq_left inside, go_eq ih still, view_set v inside]

theorem finish_eq (ih : Agrees next step) (ok : Enough bs mem) (p : Program)
    (r : Store) (t : Tail) (fits : Room mem.size t) :
    finish p next bs mem r t = (t.eval (view mem) r >>= transfer p step bs (view mem)) := by
  cases t with
  | trap => rfl
  | jump to => exact go_eq ih ok to
  | ret i => rw [finish, Tail.eval]; cases r i <;> rfl
  | write i j to =>
    rw [finish, Tail.eval]
    cases r j with
    | none => rfl
    | some w => exact write_eq ih ok fits w to
  | cond i a b =>
    rw [finish, Tail.eval]
    cases r i with
    | none => rfl
    | some v => cases v <;> first | rfl | exact ih _ _ _ ok
  | invoke sym a b dst to =>
    rw [finish, Tail.eval]
    cases r a with
    | none => rfl
    | some x =>
      cases r b with
      | none => rfl
      | some y =>
        change _ = transfer p step bs (view mem) (.invoke sym x y dst to)
        rw [transfer]
        cases lookup p sym.name with
        | none => rfl
        | some callee =>
          simp only [ih _ _ _ (fresh_enough _ _), view_fresh]
          congr 1
          funext out
          cases out with
          | next => rfl
          | ret w => exact write_eq ih ok fits w (some to)

private theorem steps_bind (m : Store) (ops : List Op) (i : Nat) (r : Store)
    (k : Store -> Trace Transfer) (q : Transfer -> Trace Exit) :
    (steps m ops i r k >>= q) = steps m ops i r (fun s => k s >>= q) := by
  induction ops generalizing i r with
  | nil => rfl
  | cons op ops ih =>
    rw [steps, assoc, steps]
    congr 1
    funext w
    exact ih _ _

theorem run_eq (p : Program) (f : Nat) : Agrees (run p f) (Blocks.run p f) := by
  induction f with
  | zero => intro _ _ _ _; rfl
  | succ f ih =>
    intro bs pc mem ok
    rw [run, Blocks.run]
    dsimp only
    cases hit : bs[pc]? with
    | none => rfl
    | some b =>
      simp only [Block.eval, steps_bind]
      congr 1
      funext r
      exact finish_eq ih ok p r _ (room ok (List.mem_of_getElem? hit))

theorem execution (p : Program) (args : List Word) (f : Nat) :
    execute p args f = Blocks.execute p args f := by
  unfold execute Blocks.execute
  cases lookup p p.entry
  . rfl
  . simp only [run_eq p f _ _ _ (fresh_enough _ _), view_fresh]
    rfl

end Gnosis.Compiler.Machine.Blocks.Frames
