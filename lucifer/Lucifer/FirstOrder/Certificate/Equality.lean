import Lucifer.FirstOrder.Term

namespace Lucifer.FirstOrder

/-- Finite argument tuples are compared extensionally by enumeration. -/
instance finiteFunctionDecidableEq {n : Nat} {B : Fin n -> Type}
    [each : (i : Fin n) -> DecidableEq (B i)] : DecidableEq ((i : Fin n) -> B i) :=
  fun f g => decidable_of_iff (forall i, f i = g i) (.intro funext congrFun)

deriving instance DecidableEq for FunctionSymbol
deriving instance DecidableEq for PredicateSymbol

namespace Certificate

inductive TermCode where
  | var (index : Nat)
  | app (f : FunctionSymbol) (args : TermCode)
  | nil
  | cons (head tail : TermCode)
  deriving DecidableEq

def encodeArgs : List TermCode -> TermCode
  | [] => .nil
  | c :: cs => .cons c (encodeArgs cs)

theorem encodeArgsInjective {xs ys} (h : encodeArgs xs = encodeArgs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases h; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      have pair := TermCode.cons.inj h
      rw [pair.1, ih pair.2]

def encodeTerm {G s} : Term G s -> TermCode
  | .var i _ => .var i.val
  | .apply f args => .app f (encodeArgs (List.ofFn (fun i => encodeTerm (args i))))

theorem encodeTermInjective {G s} (t : Term G s) :
    forall {uSort} (u : Term G uSort), encodeTerm t = encodeTerm u -> HEq t u := by
  induction t with
  | var i h =>
    intro uSort u eq
    cases u with
    | var j hj =>
      have same : i = j := Fin.ext (TermCode.var.inj eq)
      subst j
      cases h
      cases hj
      rfl
    | apply f args => cases eq
  | apply f args ih =>
    intro uSort u eq
    cases u with
    | var j hj => cases eq
    | apply g bs =>
      have pairs := TermCode.app.inj eq
      cases pairs.1
      have same : args = bs := by
        funext i
        apply eq_of_heq (ih i (bs i) ?_)
        have lists := congrArg (fun xs => xs[i.val]?) (encodeArgsInjective pairs.2)
        simpa using lists
      cases same
      rfl

end Certificate

instance {G s} : DecidableEq (Term G s) :=
  fun t u => decidable_of_iff (Certificate.encodeTerm t = Certificate.encodeTerm u)
    (.intro (fun h => eq_of_heq (Certificate.encodeTermInjective t u h)) (congrArg _))

deriving instance DecidableEq for Formula

end Lucifer.FirstOrder
