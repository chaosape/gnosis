import Verifier.OptionClassification

/-! A finite table of mutable local slots. The proof tracks the last
index stored for each long name. Slot order mirrors lexical binding. -/
namespace Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (OptionDecl)

abbrev Values := String -> Int32
def blank : Values := fun _ => 0
def record (vs : Values) (key : String) (index : Int32) : Values :=
  fun name => if name = key then index else vs name

structure Cursor where
  index : Int32
  left : Int32
  pos : Int64 := 1
  active : Bool := true

def initialized (base : EvalEnv) (c : Cursor) (bad : Bool) (key : Int64) (attached : Bool) : EvalEnv :=
  (((((((base.bind "cli_index" (.i32 c.index)).bind "cli_left" (.i32 c.left)).bind
    "cli_active" (.bool c.active)).bind "cli_invalid" (.bool bad)).bind
    "cli_rejected" (.i64 key)).bind "cli_attached" (.bool attached)).bind "cli_pos" (.i64 c.pos))

def initial (base : EvalEnv) (c : Cursor) := initialized base c false 0 false

def slots (opts : Options) (env : EvalEnv) (vs : Values) :=
  opts.foldl (fun g d => g.bind d.slot (.i32 (vs d.long))) env

def state (opts : Options) (base : EvalEnv) (c : Cursor) (vs : Values) :=
  slots opts (initial base c) vs

def reserved := ["cli_index","cli_left","cli_pos","cli_active","cli_invalid",
  "cli_rejected","cli_attached","cli_key","cli_action","cli_event","cli_ahead"]

def distinct (d e : OptionDecl) :=
  d.long != e.long && d.slot != e.slot && d.number != e.number

structure Layout (opts : Options) : Prop where
  table : Lookup.Ready opts
  separate : opts.Pairwise (fun d e => distinct d e = true)
  fresh : forall d, List.Mem d opts -> Not (List.Mem d.slot reserved)

def layout (opts : Options) :=
  Gnosis.Language.Cli.tableReady opts &&
    decide (opts.Pairwise (fun d e => distinct d e = true)) &&
    opts.all (fun d => !(reserved.contains d.slot))

theorem layout_iff (opts : Options) : layout opts = true <-> Layout opts := by
  simp only [layout, Bool.and_eq_true, decide_eq_true_eq, Lookup.ready_iff, List.all_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  exact .intro (fun h => .mk h.1.1 h.1.2 h.2) (fun h => .intro (.intro h.table h.separate) h.fresh)

variable {opts : Options} {env g : EvalEnv} {c : Cursor} {vs : Values}
  {d e : OptionDecl} {name : String} {v : Value}

theorem Layout.tail (l : Layout (d :: opts)) : Layout opts :=
  .mk (.intro (List.pairwise_cons.mp l.table.1).2 (fun a h => l.table.2 a (.tail _ h)))
    (List.pairwise_cons.mp l.separate).2 (fun a h => l.fresh a (.tail _ h))

theorem Layout.diff (l : Layout opts) (a : List.Mem d opts) (b : List.Mem e opts)
    (ne : Not (d = e)) : Not (d.long = e.long) /\ Not (d.slot = e.slot) /\ Not (d.number = e.number) := by
  induction opts with
  | nil => cases a
  | cons x xs ih =>
    have ok := (List.pairwise_cons.mp l.separate).1
    cases a <;> cases b
    . contradiction
    . rename_i h
      simpa [distinct, and_assoc] using ok _ h
    . rename_i h
      simpa [distinct, and_assoc, ne_comm] using ok _ h
    . exact ih l.tail (by assumption) (by assumption)

theorem slotsGet (l : Layout opts) (k : Membership.mem reserved name) :
    (slots opts env vs).lookup? name = env.lookup? name := by
  induction opts generalizing env with
  | nil => rfl
  | cons x xs ih =>
    rw [slots, List.foldl_cons, <- slots, ih l.tail]
    exact underneath (fun h => l.fresh x (.head _) (by rw [h]; exact k))

theorem slotsPut (l : Layout opts) (k : Membership.mem reserved name) (put : env.assign name v = some g) :
    (slots opts env vs).assign name v = some (slots opts g vs) := by
  induction opts generalizing env g with
  | nil => exact put
  | cons x xs ih =>
    exact ih l.tail (behind (fun h => l.fresh x (.head _) (by rw [h]; exact k)) put)

private theorem slotsOther (absent : forall a, List.Mem a opts -> Not (a.slot = name)) :
    (slots opts env vs).lookup? name = env.lookup? name := by
  induction opts generalizing env with
  | nil => rfl
  | cons x xs ih =>
    rw [slots, List.foldl_cons, <- slots, ih (fun a h => absent a (.tail _ h))]
    exact underneath (absent x (.head _))

theorem slotGet (l : Layout opts) (mem : List.Mem d opts) :
    (slots opts env vs).lookup? d.slot = some (.i32 (vs d.long)) := by
  induction opts generalizing env with
  | nil => cases mem
  | cons x xs ih =>
    rw [slots, List.foldl_cons, <- slots]
    cases mem with
    | head =>
      rw [slotsOther]
      . simp [EvalEnv.lookup?, EvalEnv.bind]
      . intro a h
        have ok := (List.pairwise_cons.mp l.separate).1 a h
        simp [distinct] at ok
        exact Ne.symm ok.1.2
    | tail _ h => exact ih l.tail h

private theorem slotsPass {n : Int32}
    (sep : forall a, List.Mem a opts -> distinct d a = true)
    (put : env.assign d.slot (.i32 n) = some g) :
    (slots opts env vs).assign d.slot (.i32 n) = some (slots opts g (record vs d.long n)) := by
  induction opts generalizing env g with
  | nil => exact put
  | cons x xs ih =>
    have ok := sep x (.head _)
    simp [distinct] at ok
    simp only [slots, List.foldl_cons]
    rw [show record vs d.long n x.long = vs x.long from ite_eq_right (Ne.symm ok.1.1)]
    exact ih (fun a h => sep a (.tail _ h)) (behind (Ne.symm ok.1.2) put)

theorem slotPut (l : Layout opts) (mem : List.Mem d opts) (n : Int32) :
    (slots opts env vs).assign d.slot (.i32 n) = some (slots opts env (record vs d.long n)) := by
  induction opts generalizing env with
  | nil => cases mem
  | cons x xs ih =>
    simp only [slots, List.foldl_cons]
    cases mem with
    | head =>
      apply slotsPass (List.pairwise_cons.mp l.separate).1
      simp [EvalEnv.assign, EvalEnv.assign.go, EvalEnv.bind, record]
    | tail _ h =>
      have ok := (List.pairwise_cons.mp l.separate).1 d h
      simp [distinct] at ok
      rw [show record vs d.long n x.long = vs x.long from ite_eq_right ok.1.1]
      exact ih l.tail h

end Gnosis.Verifier.Cli.OptionCode
