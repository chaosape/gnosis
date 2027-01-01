import Compiler.Scalar

/-! Structural well-formedness of printed scalar sequences, including
instructions whose results might never be used. No evaluator is involved. -/
namespace Gnosis.Compiler.Machine.Scalar
open Gnosis.Language

abbrev Definitions := List (Prod Key Ty)

def Known (ds : Definitions) : Ref -> Prop
  | .lit t w => (literal t w).isSome = true
  | .reg t k => List.Mem (k,t) ds

def Legal (slots : List Local) (ds : Definitions) : RHS -> Prop
  | .load c => List.Mem c slots /\ Not (c.ty = .unit)
  | .un op x => Known ds x /\ x.ty = op.argType
  | .bin op x y => Known ds x /\ Known ds y /\ x.ty = op.argType /\ y.ty = op.secondType
  | .call op xs => (forall x, List.Mem x xs -> Known ds x) /\ xs.map Ref.ty = op.signature.args

/-- Record each definition after checking its operands. Non-void
results have contiguous names. Effects do not advance the name supply. -/
inductive Ordered (slots : List Local) :
    Nat -> Definitions -> List Line -> Nat -> Definitions -> Prop where
  | done {n ds} : Ordered slots n ds [] n ds
  | more {n ds k c lines endName final} :
      Legal slots ds c ->
      (forall t, Not (List.Mem (k,t) ds)) ->
      (if c.ty = .unit then (exists i, k = .effect i) else k = .temp n) ->
      Ordered slots (if c.ty = .unit then n else n+1) ((k,c.ty) :: ds) lines endName final ->
      Ordered slots n ds (.mk k c :: lines) endName final

private structure Context (l : Layout) (i : Nat) (ds : Definitions) : Prop where
  known : forall j x, l.loc j = some x -> Known ds x
  bound : forall k t, List.Mem (k,t) ds ->
    match k with
    | .temp n => n < l.next
    | .effect n => n < i

variable {l : Layout} {i : Nat} {ds : Definitions} {slots : List Local}
  {op : Blocks.Op} {a : Action}

private theorem arguments (ctx : Context l i ds) {xs : List Ref} {js : List Nat}
    (h : refs l js = some xs) : forall x, List.Mem x xs -> Known ds x := by
  induction js generalizing xs with
  | nil => simp [refs] at h; subst xs; intro _ hit; cases hit
  | cons j js ih =>
    cases hj : l.loc j <;> cases ht : refs l js <;>
      simp [refs,hj,ht,bind,Option.bind,pure] at h
    subst xs
    intro x hit
    cases hit with
    | head => exact ctx.known _ _ hj
    | tail _ h => exact ih ht _ h

private def Valid (slots : List Local) (ds : Definitions) : Action -> Prop
  | .constant t w => Known ds (.lit t w)
  | .instruction c => Legal slots ds c

private theorem legal (ctx : Context l i ds) (h : select slots l op = some a) : Valid slots ds a := by
  cases op with
  | trap => cases h
  | lit t w =>
    simp [select] at h
    rw [<- h.2]
    exact h.1
  | load j =>
    cases hj : slots[j]? <;> simp [select, hj, bind, Option.bind] at h
    rw [<- h.2]
    exact .intro (List.mem_of_getElem? hj) h.1
  | un op j =>
    cases hj : l.loc j <;> simp [select, hj, bind, Option.bind] at h
    rw [<- h.2]
    exact .intro (ctx.known _ _ hj) h.1
  | bin op j k =>
    cases hj : l.loc j <;> cases hk : l.loc k <;>
      simp [select, hj, hk, bind, Option.bind] at h
    rw [<- h.2]
    exact .intro (ctx.known _ _ hj) (.intro (ctx.known _ _ hk) h.1)
  | call op js =>
    cases hx : refs l js <;> simp [select, hx, bind, Option.bind] at h
    rw [<- h.2]
    exact .intro (arguments ctx hx) h.1

private theorem Context.literal (ctx : Context l i ds) {t : Ty} {w : Word}
    (h : Known ds (.lit t w)) : Context (l.add i (.constant t w)) (i+1) ds := by
  constructor
  . intro j x hx
    by_cases eq : j = i <;> simp [Layout.add,eq] at hx
    . rw [<- hx]; exact h
    exact ctx.known _ _ hx
  . intro k u hit
    have b := ctx.bound _ _ hit
    cases k <;> simp [Layout.add] at b |- <;> omega

private theorem Context.step (ctx : Context l i ds) (c : RHS) :
    Context (l.add i (.instruction c)) (i+1) ((dest l i c,c.ty) :: ds) := by
  constructor
  . intro j x hx
    by_cases eq : j = i <;> simp [Layout.add,eq] at hx
    . rw [<- hx]; exact .head _
    have old := ctx.known _ _ hx
    cases x with
    | lit => exact old
    | reg => exact .tail _ old
  . intro k u hit
    cases hit with
    | head => by_cases v : c.ty = .unit <;> simp [Layout.add,dest,v]
    | tail _ old =>
      have b := ctx.bound _ _ old
      cases k <;> simp [Layout.add] at b |- <;> first | omega | split <;> omega

private theorem lower_ordered (ops : List Blocks.Op) (ctx : Context l i ds) {p : Plan}
    (h : lower slots ops i l = some p) :
    exists final, Ordered slots l.next ds p.code p.out.next final /\
      Context p.out (i + ops.length) final := by
  induction ops generalizing i l ds p with
  | nil =>
    simp [lower] at h
    subst p
    exact .intro ds (.intro .done ctx)
  | cons op ops ih =>
    cases hs : select slots l op with
    | none => simp [lower, hs] at h
    | some a =>
      cases ht : lower slots ops (i+1) (l.add i a) with
      | none => simp [lower, hs, ht] at h
      | some tail =>
        have good := legal ctx hs
        rw [List.length_cons, show i + (ops.length+1) = i+1+ops.length by omega]
        cases a with
        | constant t w =>
          simp [lower, hs, ht] at h
          subst p
          exact ih (ctx.literal good) ht
        | instruction c =>
          simp [lower, hs, ht] at h
          subst p
          let .intro final (.intro ordered last) := ih (ctx.step c) ht
          refine .intro final (.intro (.more good ?_ ?_ ordered) last)
          . intro t hit
            have lt := ctx.bound _ _ hit
            by_cases eq : c.ty = .unit <;> simp [dest,eq] at lt
          . by_cases eq : c.ty = .unit <;> simp [dest,eq]

theorem ordered {start : Nat} {e : Term} {out : Output}
    (h : compile slots start e = some out) :
    exists final, Ordered slots start [] out.code out.next final /\ Known final out.result := by
  cases hp : lower slots (Blocks.emit 0 e).ops 0 (initial start) with
  | none => simp [compile, hp] at h
  | some p =>
    cases hr : p.out.loc ((Blocks.emit 0 e).dst 0) with
    | none => simp [compile, hp, hr] at h
    | some r =>
      simp [compile, hp, hr] at h
      subst out
      have ctx : Context (initial start) 0 [] :=
        .mk (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      let .intro final (.intro ok ready) := lower_ordered _ ctx hp
      exact .intro final (.intro ok (ready.known _ _ hr))

end Gnosis.Compiler.Machine.Scalar
