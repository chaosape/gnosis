import Logic.HigherOrder.BetaEtaCheck
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Context

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate

/-- A position witness in data, rather than a propositional membership proof. -/
inductive Member {X : Type} (a : X) : List X -> Type where
  | head {xs} : Member a (a :: xs)
  | tail {b xs} : Member a xs -> Member a (b :: xs)

theorem Member.sound {X : Type} {a : X} {xs} (p : Member a xs) : List.Mem a xs := by
  induction p with
  | head => exact .head _
  | tail _ ih => exact .tail _ ih

theorem Member.complete {X : Type} {a : X} {xs} (p : List.Mem a xs) : Nonempty (Member a xs) := by
  induction p with
  | head => exact .intro .head
  | tail _ _ ih => exact ih.elim (fun q => .intro (.tail q))

/-- Exchange certificates preserve occurrences, including repeated formulas. -/
inductive Permutation {X : Type} : List X -> List X -> Type where
  | nil : Permutation [] []
  | cons (a : X) {xs ys} : Permutation xs ys -> Permutation (a :: xs) (a :: ys)
  | swap (a b : X) (xs : List X) : Permutation (b :: a :: xs) (a :: b :: xs)
  | trans {xs ys zs} : Permutation xs ys -> Permutation ys zs -> Permutation xs zs

theorem Permutation.sound {X : Type} {xs ys : List X} (p : Permutation xs ys) : xs.Perm ys := by
  induction p with
  | nil => exact .nil
  | cons a _ ih => exact .cons a ih
  | swap a b xs => exact .swap a b xs
  | trans _ _ ih jh => exact ih.trans jh

theorem Permutation.complete {X : Type} {xs ys : List X} (p : xs.Perm ys) :
    Nonempty (Permutation xs ys) := by
  induction p with
  | nil => exact .intro .nil
  | cons a _ ih => exact ih.elim (fun q => .intro (.cons a q))
  | swap a b xs => exact .intro (.swap a b xs)
  | trans _ _ ih jh => exact ih.elim (fun q => jh.elim (fun r => .intro (.trans q r)))

/-- Enumerate every typed variable position, not arbitrary function equality. -/
def allVars {a} : (G : List (Ty a)) -> ({s : Ty a} -> Var G s -> Bool) -> Bool
  | [], _ => true
  | _ :: G, test => test .here && allVars G (fun v => test (.there v))

theorem allVars_iff {a} (G : List (Ty a)) (test : {s : Ty a} -> Var G s -> Bool) :
    allVars G test = true <-> forall {s} (v : Var G s), test v = true := by
  induction G with
  | nil => exact .intro (fun _ _ v => nomatch v) (fun _ => rfl)
  | cons s G ih =>
    simp only [allVars, Bool.and_eq_true, ih]
    constructor
    . intro h t v
      cases v with
      | here => exact h.1
      | there v => exact h.2 v
    . intro h
      exact .intro (h .here) (fun v => h (.there v))

/-- Finite choice over typed positions is constructive. It is used only to
    prove certificate existence, never to run the checker. -/
theorem chooseVars {a} (G : List (Ty a)) (F : {s : Ty a} -> Var G s -> Type)
    (ok : {s : Ty a} -> (v : Var G s) -> F v -> Prop)
    (h : forall {s} (v : Var G s), Exists fun x : F v => ok v x) :
    Exists fun values : ({s : Ty a} -> (v : Var G s) -> F v) =>
      forall {s} (v : Var G s), ok v (values v) := by
  induction G with
  | nil => exact .intro (fun v => nomatch v) (fun v => nomatch v)
  | cons s G ih =>
    let .intro first hf := h .here
    let .intro rest hr := ih (fun v => F (.there v)) (fun v x => ok (.there v) x)
      (fun v => h (.there v))
    refine .intro (fun v => match v with | .here => first | .there v => rest v) ?_
    intro t v
    cases v with
    | here => exact hf
    | there v => exact hr v

def reusableFormula {S N P G} : Formula S N P G -> Bool
  | .bang _ => true
  | .fixed (.equal _ _) | .fixed (.fresh _ _ _ _) => true
  | .fixed (.atom _ _) | .fixed (.tensor _ _) | .fixed (.lolli _ _)
  | .fixed (.conj _ _) | .fixed (.plus _ _) | .fixed .one | .fixed .top
  | .fixed .zero | .fixed (.bang _) | .fixed (.all _ _) | .fixed (.ex _ _)
  | .fixed (.nabla _ _ _) | .fixed (.mu _ _ _) => false
  | .pred _ _ | .tensor _ _ | .lolli _ _ | .conj _ _ | .plus _ _
  | .all _ _ | .ex _ _ | .nabla _ _ _ | .allPred _ _ | .exPred _ _ => false

theorem reusableFormula_iff {S N P G} (a : Formula S N P G) :
    reusableFormula a = true <->
      (exists b, a = Formula.bang b) \/ (exists f, a = Formula.fact f) := by
  constructor
  . intro h
    cases a with
    | bang b => exact .inl (.intro b rfl)
    | fixed a =>
      cases a <;> try cases h
      . exact .inr (.intro (.equal _ _) rfl)
      . exact .inr (.intro (.fresh _ _ _) rfl)
    | pred | tensor | lolli | conj | plus | all | ex | nabla | allPred | exPred => cases h
  . intro h
    rcases h with boxed | pure
    . let .intro b hb := boxed
      cases hb
      rfl
    . let .intro f hf := pure
      cases hf
      cases f <;> rfl

def reusable {S N P G} (g : Context S N P G) : Bool := g.all reusableFormula

theorem reusable_iff {S N P G} (g : Context S N P G) : reusable g = true <-> Reusable g := by
  simp only [reusable, List.all_eq_true, reusableFormula_iff, Reusable]
  rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
