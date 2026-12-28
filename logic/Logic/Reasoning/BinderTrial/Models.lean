import Logic.Reasoning.BinderTrial.Generic
import Logic.Reasoning.Soundness

/-! R18. Compare two ordinary R models of the same probe signature.
Both use cofinite agreement on atom arguments. They differ on the
domain of the quantified functions. Neither changes a rule of R. -/

namespace Logic.Reasoning.BinderTrial

variable {V W : List Ty} {a b : Ty}

/-- A separating interpretation of raw terms. This full function
interpretation is only used to show conversion distinguishes atoms. -/
def Ty.value : Ty -> Type
  | .name => Nat
  | .obj => Unit
  | .code => Bits
  | .arr s t => s.value -> t.value

abbrev Values (V : List Ty) := (s : Ty) -> Var V s -> s.value

def Values.push (e : Values V) (x : a.value) : Values (a :: V) :=
  fun s i => match i with
    | .head _ => x
    | .tail _ j => e s j

def Tm.eval {V : List Ty} (e : Values V) : {a : Ty} -> Tm V a -> a.value
  | _, .var i => e _ i
  | _, .atom n => n
  | _, .app f x => (eval e f) (eval e x)
  | .arr s _, .lam t => fun x => eval (Values.push (a := s) e x) t

theorem Tm.eval_rename (r : Ren V W) (e : Values W) (t : Tm V a) :
    (t.rename r).eval e = t.eval (fun s i => e s (r s i)) := by
  induction t generalizing W with
  | var | atom => rfl
  | app _ _ ih jh => simp only [rename, eval, ih, jh]
  | lam _ ih =>
      simp only [rename, eval]
      funext x
      rw [ih]
      congr 1
      funext s i
      cases i <;> rfl

theorem Tm.eval_act (f : Action V W) (e : Values W)
    (atoms : forall n, f.names n = .atom n) (t : Tm V a) :
    (f.act t).eval e = t.eval (fun s i => (f.vars s i).eval e) := by
  induction t generalizing W with
  | var => rfl
  | atom n => rw [Action.act, atoms]; rfl
  | app _ _ ih jh => simp only [Action.act, eval, ih _ _ atoms, jh _ _ atoms]
  | @lam _ s _ t ih =>
      simp only [Action.act, eval]
      funext x
      have fix : forall n, (Action.lift s f).names n = .atom n := by
        intro n
        simp only [Action.lift, atoms, rename]
      rw [ih _ _ fix]
      congr 1
      funext _ i
      cases i with
      | head => rfl
      | tail => simp only [Action.lift, eval_rename]; rfl

theorem Conv.eval {t u : Tm V a} (h : Conv t u) (e : Values V) : t.eval e = u.eval e := by
  induction h with
  | refl => rfl
  | symm _ ih => exact (ih e).symm
  | trans _ _ ih jh => exact (ih e).trans (jh e)
  | app _ _ ih jh => simp only [Tm.eval, ih, jh]
  | lam _ ih => funext x; exact ih _
  | beta t x =>
      rw [Tm.eval_act _ _ (fun _ => rfl)]
      simp only [Tm.eval]
      congr 1
      funext s i
      cases i <;> rfl
  | eta t =>
      simp only [Tm.eval, Tm.eval_rename]
      rfl

def conversion (V : List Ty) (a : Ty) : Setoid (Tm V a) where
  r := Conv
  iseqv := .mk Conv.refl Conv.symm Conv.trans

abbrev SyntaxValue (V : List Ty) (a : Ty) := Quotient (conversion V a)

def sample (n : Nat) (f : SyntaxValue V (.arr .name a)) : SyntaxValue V a :=
  Quotient.lift (fun t => Quotient.mk (conversion V a) (.app t (.atom n)))
    (fun _ _ eq => Quotient.sound (Conv.app eq (.refl _))) f

theorem sample_ext (f g : SyntaxValue V (.arr .name a)) :
    Generic (fun n => sample n f = sample n g) <-> f = g := by
  induction f using Quotient.inductionOn with
  | _ t =>
    induction g using Quotient.inductionOn with
    | _ u =>
      constructor
      next =>
        intro h
        apply Quotient.sound
        apply Conv.genericExt.mp
        cases h
        rename_i xs all
        exact Exists.intro xs (fun n hn => Quotient.exact (all n hn))
      next =>
        intro eq
        exact Exists.intro [] (fun n _ => congrArg (sample n) eq)

theorem separate (m n : Nat) (ne : Not (m = n)) :
    Not (Quotient.mk (conversion [] .name) (.atom m) =
      Quotient.mk (conversion [] .name) (.atom n)) := by
  intro h
  have related : Conv (Tm.atom (V := []) m) (.atom n) := Quotient.exact h
  exact ne (related.eval (fun _ i => nomatch i))

namespace Probe

/-- One sort of unary operations and one binary relation for generic
agreement. There is no quantifier over reasoning propositions. -/
def signature : Signature Unit where
  Function := Empty
  Relation := Unit
  functionId := Empty.elim
  relationId := fun _ => 0
  functionArguments := Empty.elim
  functionResult := Empty.elim
  relationArguments := fun _ => [(), ()]
  functionId_injective := by intro f; cases f
  relationId_injective := by intro f g _; cases f; cases g; rfl

def law : Form signature [] :=
  let f : Term signature [(), ()] () := .var (.tail () (.head ()))
  let g : Term signature [(), ()] () := .var (.head ())
  .all () (.all () (.imp
    (.atom () (fun i => if i.val = 0 then f else g)) (.eq f g)))

def model {D X : Type} (observe : Nat -> D -> X) : KripkeModel Unit signature where
  frame :=
    { World := Unit
      le := fun _ _ => True
      refl := fun _ => True.intro
      trans := fun _ h => h }
  Carrier := fun _ => D
  functionInterpretation := fun f => nomatch f
  relationInterpretation := fun _ _ args =>
    Generic (fun n => observe n (args (Fin.mk 0 (by change 0 < 2; decide))) =
      observe n (args (Fin.mk 1 (by change 1 < 2; decide))))
  relation_monotone := by intro p w v args le h; exact h

def holds (M : KripkeModel Unit signature) (w : M.frame.World) :=
  Form.Forces M w (fun s i => False.elim (Var.empty s i)) law

theorem characterise {D X : Type} (observe : Nat -> D -> X) :
    holds (model observe) () <->
      forall f g, Generic (fun n => observe n f = observe n g) -> f = g := by
  constructor
  next => exact fun h f g => h () True.intro f () True.intro g () True.intro
  next => exact fun h _ _ f _ _ g _ _ => h f g

theorem syntaxModel (V : List Ty) (a : Ty) :
    holds (model (sample (V := V) (a := a))) () :=
  (characterise _).mpr (fun f g => (sample_ext f g).mp)

abbrev Functions := { f : Nat -> Nat // exists xs, Supported xs f }

def observe (n : Nat) (f : Functions) := f.val n

theorem supportedModel : Not (holds (model observe) ()) := by
  intro h
  cases supportedCounterexample
  rename_i f h1
  cases h1
  rename_i g pair
  let left : Functions := Subtype.mk f (Exists.intro [0,1] pair.1)
  let right : Functions := Subtype.mk g (Exists.intro [0,1] pair.2.1)
  have eq := (characterise observe).mp h left right pair.2.2.1
  exact pair.2.2.2 (congrArg Subtype.val eq)

theorem underivable (m : RMode) : Not (Derives signature m [] law) := by
  intro proof
  exact supportedModel (proof.soundness (model observe) () (fun _ i => nomatch i)
    (by intro _ h; cases h))

end Probe
end Logic.Reasoning.BinderTrial
