import Logic.Reasoning.Soundness

/-! A reusable fragment of R for propositions over byte sequences.
Variables are parameters of the signature. Interpretations vary over
all choices of bytes and truth values. The only extra R premises are
explicit instances of three list identities, validated below. -/

namespace Gnosis.Verifier.Reason
open Logic.Reasoning

abbrev Bytes := List UInt8

inductive Word where
  | var (index : Nat)
  | nil
  | append (left right : Word)
  deriving DecidableEq, Repr

inductive Formula where
  | atom (index : Nat)
  | eq (left right : Word)
  | bot
  | conj (left right : Formula)
  | disj (left right : Formula)
  | imp (left right : Formula)
  deriving DecidableEq, Repr

def truth : Formula := .imp .bot .bot

structure Assignment where
  bytes : Nat -> Bytes
  flag : Nat -> Prop

def Word.eval (v : Assignment) : Word -> Bytes
  | .var i => v.bytes i
  | .nil => []
  | .append a b => a.eval v ++ b.eval v

def Formula.holds (v : Assignment) : Formula -> Prop
  | .atom i => v.flag i
  | .eq x y => x.eval v = y.eval v
  | .bot => False
  | .conj a b => a.holds v /\ b.holds v
  | .disj a b => a.holds v \/ b.holds v
  | .imp a b => a.holds v -> b.holds v

structure Substitution where
  bytes : Nat -> Word
  flag : Nat -> Formula

def Word.subst (s : Substitution) : Word -> Word
  | .var i => s.bytes i
  | .nil => .nil
  | .append a b => .append (a.subst s) (b.subst s)

def Formula.subst (s : Substitution) : Formula -> Formula
  | .atom i => s.flag i
  | .eq x y => .eq (x.subst s) (y.subst s)
  | .bot => .bot
  | .conj a b => .conj (a.subst s) (b.subst s)
  | .disj a b => .disj (a.subst s) (b.subst s)
  | .imp a b => .imp (a.subst s) (b.subst s)

def Substitution.eval (s : Substitution) (v : Assignment) : Assignment :=
  .mk (fun i => (s.bytes i).eval v) (fun i => (s.flag i).holds v)

theorem Word.subst_eval (x : Word) (s : Substitution) (v : Assignment) :
    (x.subst s).eval v = x.eval (s.eval v) := by
  induction x <;> simp_all [eval, subst, Substitution.eval]

theorem Formula.subst_holds (a : Formula) (s : Substitution) (v : Assignment) :
    (a.subst s).holds v <-> a.holds (s.eval v) := by
  induction a <;> simp_all [holds, subst, Word.subst_eval, Substitution.eval]

abbrev signature : Signature Unit where
  Function := Nat
  Relation := Nat
  functionId := id
  relationId := id
  functionArguments := fun i => if i = 1 then [(),()] else []
  functionResult := fun _ => ()
  relationArguments := fun _ => []
  functionId_injective := fun h => h
  relationId_injective := fun h => h

abbrev RForm := Form signature []
abbrev RTerm (v : List Unit) := Term signature v ()

def concat {v : List Unit} (a b : RTerm v) : RTerm v :=
  .apply (1 : Nat) (fun i => if i.val = 0 then a else b)

def Word.term : Word -> RTerm []
  | .var i => .apply (i+2) (fun j => by
      have h : j.val < 0 := by simpa [signature] using j.isLt
      omega)
  | .nil => .apply (0 : Nat) (fun j => nomatch j)
  | .append a b => concat a.term b.term

def Formula.quote : Formula -> RForm
  | .atom i => .atom i (fun j => nomatch j)
  | .eq x y => .eq x.term y.term
  | .bot => .false
  | .conj a b => .conj a.quote b.quote
  | .disj a b => .disj a.quote b.quote
  | .imp a b => .imp a.quote b.quote

abbrev model (v : Assignment) : KripkeModel Unit signature where
  frame := {World := Unit, le := fun _ _ => True, refl := fun _ => trivial,
            trans := fun _ _ => trivial}
  Carrier := fun _ => Bytes
  functionInterpretation := fun
    | 0, _ => []
    | 1, args => args (.mk 0 (by decide)) ++ args (.mk 1 (by decide))
    | n+2, _ => v.bytes n
  relationInterpretation := fun i _ _ => v.flag i
  relation_monotone := fun _ {_ _} _ _ h => h

def empty (v : Assignment) : Env (model v) [] := fun _ x => nomatch x

theorem Word.meaning (v : Assignment) (x : Word) :
    Term.eval (empty v) x.term = x.eval v := by
  induction x with
  | nil | var => rfl
  | append a b ha hb =>
    change Term.eval (empty v) a.term ++ Term.eval (empty v) b.term = _
    rw [ha, hb]; rfl

theorem Formula.meaning (v : Assignment) (f : Formula) :
    Form.Forces (model v) () (empty v) f.quote <-> f.holds v := by
  induction f with
  | bot | atom => rfl
  | eq x y =>
    change Term.eval (empty v) x.term = Term.eval (empty v) y.term <-> _
    rw [Word.meaning, Word.meaning]; rfl
  | conj _ _ ha hb => exact and_congr ha hb
  | disj _ _ ha hb => exact or_congr ha hb
  | imp a b ha hb =>
    constructor
    . exact fun h p => hb.mp (h () trivial (ha.mpr p))
    . intro h w _ p
      cases w
      exact hb.mpr (h (ha.mp p))

inductive Law where
  | nilAppend (a : Word)
  | appendNil (a : Word)
  | assoc (a b c : Word)

def Law.formula : Law -> Formula
  | .nilAppend a => .eq (.append .nil a) a
  | .appendNil a => .eq (.append a .nil) a
  | .assoc a b c => .eq (.append (.append a b) c) (.append a (.append b c))

theorem Law.valid (v : Assignment) (law : Law) : law.formula.holds v := by
  cases law <;> simp [formula, Formula.holds, Word.eval, List.append_assoc]

abbrev Context := List (Prod String Formula)
def assumptions (h : Context) := h.map (fun e => e.2.quote)
def premises (laws : List Law) := laws.map (fun l => l.formula.quote)

/-- This is an ordinary cut-free R derivation. Record exactly the finite
list-law instances used, so none can become an arbitrary hypothesis. -/
def Proves (h : Context) (f : Formula) : Prop :=
  exists laws : List Law, Derives signature .free (assumptions h ++ premises laws) f.quote

def Valid (v : Assignment) (h : Context) : Prop :=
  forall entry, List.Mem entry h -> entry.2.holds v

variable {h : Context} {f g t : Formula} {x y z : Word}

theorem Proves.sound (p : Proves h f) (v : Assignment) (ok : Valid v h) :
    f.holds v := by
  let .intro laws d := p
  apply (Formula.meaning v f).mp
  apply d.soundness (model v) () (empty v)
  intro a hit
  cases List.mem_append.mp hit with
  | inl mem =>
    let .intro e (.intro present eq) := List.mem_map.mp mem
    subst a
    exact (Formula.meaning v _).mpr (ok e present)
  | inr mem =>
    let .intro l (.intro _ eq) := List.mem_map.mp mem
    subst a
    exact (Formula.meaning v _).mpr (l.valid v)

theorem Proves.hyp {name : String} (mem : List.Mem (name,f) h) : Proves h f := by
  refine .intro [] (.hyp (List.mem_append_left _ ?_))
  exact List.mem_map_of_mem (f := fun e : Prod String Formula => e.2.quote) mem

theorem Proves.law (l : Law) : Proves h l.formula :=
  .intro [l] (.hyp (List.mem_append_right _ (.head _)))

theorem Proves.map (p : Proves h f)
    (rule : forall k, Derives signature .free k f.quote ->
      Derives signature .free k g.quote) : Proves h g := by
  let .intro ls d := p
  exact .intro ls (rule _ d)

theorem Proves.combine (p : Proves h f) (q : Proves h g)
    (rule : forall k, Derives signature .free k f.quote ->
      Derives signature .free k g.quote -> Derives signature .free k t.quote) :
    Proves h t := by
  let .intro a d := p
  let .intro b e := q
  refine .intro (a ++ b) (rule _ (d.transport ?_) (e.transport ?_))
  all_goals
    intro x hit
    simp only [premises, List.map_append]
    apply List.mem_append.mpr
    exact (List.mem_append.mp hit).imp_right (by
      intro m
      first | exact List.mem_append_left _ m | exact List.mem_append_right _ m)

theorem Proves.introImp {name : String} (p : Proves ((name,f) :: h) g) :
    Proves h (.imp f g) := by
  let .intro ls d := p
  exact .intro ls (.impIntro d)

theorem Proves.refl : Proves h (.eq x x) := .intro [] (.eqRefl x.term)

theorem Proves.symm (p : Proves h (.eq x y)) : Proves h (.eq y x) :=
  p.map (fun _ d => d.equality_symm)

theorem Proves.trans (p : Proves h (.eq x y)) (q : Proves h (.eq y z)) :
    Proves h (.eq x z) := p.combine q (fun _ d e => d.equality_trans e)

private theorem openConcat (a b : RTerm [()]) (w : RTerm []) :
    Term.openBinder w (concat a b) = concat (Term.openBinder w a) (Term.openBinder w b) := by
  unfold concat Term.openBinder
  rw [Term.subst]
  congr 1
  funext i
  change Term.openBinder w (if i.val = 0 then a else b) =
    if i.val = 0 then _ else _
  split <;> rfl

theorem Proves.left (p : Proves h (.eq x y)) (z : Word) :
    Proves h (.eq (.append x z) (.append y z)) := by
  apply p.map
  intro k d
  have eq := Derives.congruence
    (concat (.var (.head ())) (Term.rename (Ren.weaken ()) z.term)) d
  rw [openConcat, openConcat, Term.open_weaken, Term.open_weaken] at eq
  exact eq

theorem Proves.right (p : Proves h (.eq x y)) (z : Word) :
    Proves h (.eq (.append z x) (.append z y)) := by
  apply p.map
  intro k d
  have eq := Derives.congruence
    (concat (Term.rename (Ren.weaken ()) z.term) (.var (.head ()))) d
  rw [openConcat, openConcat, Term.open_weaken, Term.open_weaken] at eq
  exact eq

end Gnosis.Verifier.Reason
