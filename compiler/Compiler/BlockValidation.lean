import Compiler.Blocks

/-! Local well-formedness independently of execution. Include dead blocks
and untaken edges. Procedure calls use a separate symbol namespace. -/
namespace Gnosis.Compiler.Machine.Blocks

def Available (n : Nat) (args : List Nat) := forall i, List.Mem i args -> i < n

def Op.ready (n : Nat) : Op -> Prop
  | .un _ x => x < n
  | .bin _ x y => x < n /\ y < n
  | .call _ args => Available n args
  | _ => True

def Ordered (n : Nat) : List Op -> Prop
  | [] => True
  | op :: ops => op.ready n /\ Ordered (n+1) ops

theorem Ordered.append {n xs ys} (a : Ordered n xs) (b : Ordered (n+xs.length) ys) :
    Ordered n (xs ++ ys) := by
  induction xs generalizing n with
  | nil => exact b
  | cons op xs ih =>
    rw [Ordered] at a
    simp only [List.length_cons] at b
    rw [List.cons_append, Ordered]
    exact .intro a.1 (ih a.2 (by rw [show n+1+xs.length = n+(xs.length+1) by omega]; exact b))

mutual
theorem emit_ordered (i : Nat) (e : Term) : Ordered i (emit i e).ops := by
  cases e with
  | lit | load | trap => exact .intro trivial trivial
  | un op x =>
    rw [emit, Chunk.ops]
    exact (emit_ordered i x).append (.intro ((emit i x).before i) trivial)
  | bin op x y =>
    rw [emit, Chunk.ops]
    let a := emit i x
    let j := i + a.ops.length
    let b := emit j y
    apply ((emit_ordered i x).append (emit_ordered j y)).append
    have first := a.before i
    have second := b.before j
    change Ordered (i+(a.ops ++ b.ops).length) [.bin op (a.dst i) (b.dst j)]
    rw [List.length_append, <- Nat.add_assoc]
    exact .intro (.intro (Nat.lt_of_lt_of_le first (Nat.le_add_right ..)) second) trivial
  | call op args =>
    rw [emit, Chunk.ops]
    let .intro code regs := arguments_ordered i args
    exact code.append (.intro regs trivial)

theorem arguments_ordered (i : Nat) (es : List Term) :
    Ordered i (emitArgs i es).1 /\
      Available (i + (emitArgs i es).1.length) (emitArgs i es).2 := by
  cases es with
  | nil => exact .intro trivial (fun _ h => nomatch h)
  | cons e es =>
    let j := i + (emit i e).ops.length
    let .intro code regs := arguments_ordered j es
    simp only [emitArgs, List.length_append, <- Nat.add_assoc]
    refine .intro ((emit_ordered i e).append code) ?_
    intro k h
    cases h with
    | head => exact Nat.lt_of_lt_of_le ((emit i e).before i) (Nat.le_add_right ..)
    | tail _ h => exact regs _ h
end

def Inside (n : Nat) : Edge -> Prop
  | none => True
  | some pc => pc < n

def Tail.ready (regs limit : Nat) : Tail -> Prop
  | .jump to => Inside limit to
  | .write _ src to => src < regs /\ Inside limit to
  | .ret src => src < regs
  | .cond src yes no => src < regs /\ yes < limit /\ no < limit
  | .invoke _ x y _ to => x < regs /\ y < regs /\ to < limit
  | .trap => True

def Valid (limit : Nat) (b : Block) :=
  Ordered 0 b.defs /\ b.last.ready b.defs.length limit

theorem width_pos (c : Cmd) : 0 < width c := by
  induction c <;> simp only [width] <;> omega

private theorem single_valid {e : Term} {limit : Nat} {tail : Nat -> Tail}
    (last : forall i n, i < n -> (tail i).ready n limit) : Valid limit (single e tail) :=
  .intro (emit_ordered 0 e) (last _ _ (by simpa only [single, Nat.zero_add] using (emit 0 e).before 0))

private theorem call_valid {a b : Term} {sym : Callee} {dst to limit : Nat}
    (h : to < limit) : Valid limit (call sym a b dst to) := by
  let x := emit 0 a
  let j := 0 + x.ops.length
  let y := emit j b
  refine .intro ((emit_ordered 0 a).append (emit_ordered j b)) ?_
  change x.dst 0 < (x.ops ++ y.ops).length /\ y.dst j < (x.ops ++ y.ops).length /\ to < limit
  have hx := x.before 0
  have hy := y.before j
  rw [List.length_append]
  simp only [j, Nat.zero_add] at hy hx
  simp only [j, Nat.zero_add]
  exact .intro (by omega) (.intro (by omega) h)

theorem layout_valid (c : Cmd) {pc limit : Nat} {to : Edge} (fits : pc + width c <= limit)
    (exitOk : Inside limit to) :
    forall b, List.Mem b (layout pc to c) -> Valid limit b := by
  induction c generalizing pc to with
  | set i e k ih | effect e k ih | invoke _ e _ i k ih =>
    have pos := width_pos k
    rw [width] at fits
    intro b mem
    rw [layout] at mem
    cases mem with
    | tail _ h => exact ih (by omega) exitOk b h
    | head =>
      first
      | apply call_valid; omega
      | apply single_valid; intro _ _ lt; simp only [Tail.ready, Inside]; omega
  | cond e a b ia ib | loop e a b ia ib =>
    have ha := width_pos a
    have hb := width_pos b
    rw [width] at fits
    intro block mem
    simp only [layout] at mem
    cases mem with
    | head => apply single_valid; intro _ _ lt; simp only [Tail.ready]; omega
    | tail _ h =>
      cases List.mem_append.mp h with
      | inl first => exact ia (by omega) (by first | exact exitOk | exact show pc < limit by omega) _ first
      | inr second => exact ib (by omega) exitOk _ second
  | seq a b ia ib =>
    have hb := width_pos b
    rw [width] at fits
    intro block mem
    rw [layout] at mem
    cases List.mem_append.mp mem with
    | inl first => exact ia (to := some (pc + width a)) (by omega) (show pc + width a < limit by omega) _ first
    | inr second => exact ib (by omega) exitOk _ second
  | put | discard | ret | trap =>
    intro b mem
    rw [layout] at mem
    cases mem with
    | tail _ no => cases no
    | head =>
      first
      | exact .intro trivial trivial
      | apply single_valid; intro _ _ lt; first | exact .intro lt exitOk | exact lt | exact exitOk

/-- For every procedure, entry label zero exists. Every generated
temporary use refers backwards and every local transfer is in bounds. -/
def WellFormed (p : Program) :=
  forall fn, List.Mem fn p.functions -> 0 < fn.2.length /\
    forall b, List.Mem b fn.2 -> Valid fn.2.length b

theorem wellFormed (p : Code) : WellFormed (lower p) := by
  intro fn mem
  let .intro f (.intro _ eq) := List.mem_map.mp mem
  subst fn
  simp only [layout_length]
  exact .intro (width_pos f.body) (layout_valid f.body (by omega) trivial)

end Gnosis.Compiler.Machine.Blocks
