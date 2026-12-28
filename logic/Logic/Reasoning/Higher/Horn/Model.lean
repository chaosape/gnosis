import Logic.Reasoning.Higher.Horn.Rules
import Logic.Reasoning.Higher.Soundness

/-! Leastness of the generated definition. Read EVERY closed lambda
term of the Church type by evaluating it in a separating carrier.
No normal form or surjectivity hypothesis on syntax is needed. -/

namespace Logic.Reasoning.Higher.Horn

open BinderTrial Subst
variable {V W : List Ty} {n : Nat}

open FixedPoints

def read (x : Code []) : Bits :=
  x.eval (fun s i => False.elim (Var.empty s i)) Bits.pair Bits.tip

def observe (x : SyntaxValue [] dataTy) :=
  Quotient.lift read (fun _ _ h =>
    congrFun (congrFun (Conv.eval h (fun s i => False.elim (Var.empty s i))) Bits.pair) Bits.tip) x

theorem read_encode (x : Bits) : read (encode x) = x := by
  induction x with
  | tip => rfl
  | pair l r ih jh =>
    change Bits.pair (read (encode l)) (read (encode r)) = _
    rw [ih, jh]

theorem encode_injective : Function.Injective (encode (V := [])) :=
  fun _ _ e => by simpa only [read_encode] using congrArg read e

private def test (P : Bits -> Prop) : Input [] [dataTy] -> Prop
  | .atSlot (.head _) x => P (observe x)
  | .atSlot (.tail _ i) _ => nomatch i

private def invariantFor (P : Bits -> Prop) : Relation trivialModel.frame (Input [] [dataTy]) :=
  { holds := fun _ x => test P x
    future := fun _ h => h }

private theorem read_eval (e : Fin n -> Code V) (f : Subst V []) (t : Pattern n) :
    read (image f (t.eval e)) = t.eval (fun i => read (image f (e i))) := by
  rw [map_pattern]
  exact t.map _ read rfl (fun _ _ => rfl)

private theorem preserved (c : Clause n) (e : Fin n -> Code V) (x : Code V)
    (P : Bits -> Prop) (f : Subst V [])
    (law : c.closed P (fun i => read (image f (e i))))
    (holds : Body.holds trivialModel (invariantFor P) () f (c.compile e x)) :
    P (read (image f x)) := by
  induction c generalizing V with
  | head t =>
    have eq : read (image f x) = read (image f (t.eval e)) :=
      congrArg observe (show value f x = value f (t.eval e) from holds)
    rw [eq, read_eval]
    exact law
  | need t c ih =>
    have q : P (read (image f (t.eval e))) := holds.1
    rw [read_eval] at q
    exact ih e x f (law q) holds.2
  | alt l r ih jh =>
    exact holds.elim (ih e x f law.1) (jh e x f law.2)
  | bind c ih =>
    change exists a : Code [], Body.holds trivialModel (invariantFor P) () (push a f)
      (c.compile (raiseArgs e) (image (wk dataTy) x)) at holds
    cases holds; rename_i a ha
    have eq : (fun i => read (image (push a f) (raiseArgs e i))) =
        extend (read a) (fun i => read (image f (e i))) := by
      funext i
      rw [congrFun (map_raise e f a) i]
      refine Fin.cases rfl (fun _ => rfl) i
    have result := ih (raiseArgs e) (image (wk dataTy) x) (push a f)
      (by rw [eq]; exact law (read a)) ha
    rw [image_comp, push_wk] at result
    exact result

theorem invariantClosed {d : Program} {P : Bits -> Prop} (law : Closed d P) :
    Below ((Body.operator trivialModel (block d)).step (invariantFor P))
      (invariantFor P) := by
  intro w i
  cases i with
  | atSlot j x =>
    cases j with
    | tail _ v => cases v
    | head =>
      induction x using Quotient.inductionOn with
      | _ t =>
        intro h
        apply preserved d (V := [dataTy]) Fin.elim0 (.var (.head dataTy)) P (push t empty) _ h
        have nil : (fun i : Fin 0 => read (image (push t empty) (Fin.elim0 i))) = Fin.elim0 :=
          funext (fun i => nomatch i)
        rw [nil]
        exact law

theorem reflect {d : Program} {P : Bits -> Prop} (law : Closed d P) {t : Code []}
    (h : Forces trivialModel () empty (query d t)) : P (read t) := by
  have a : P (read (image empty t)) :=
    (Body.operator trivialModel (block d)).inductionRule (invariantFor P)
      (invariantClosed law) () (.atSlot selfSlot (value empty t)) h
  have e : (empty : Subst [] []) = Assignment.identity [] := by funext _ i; cases i
  rw [e, image_id] at a
  exact a

theorem sound {d : Program} {P : Bits -> Prop} {m : RMode}
    (law : Closed d P) {x : Bits} (h : Derives m [] (ask d x)) : P x := by
  have a := reflect law (t := encode x)
    (h.soundness trivialModel () empty (by intro _ i; cases i))
  rw [read_encode] at a
  exact a

/-- Exact ground correspondence to the least relation closed under the
given clauses. The reverse direction constructs an actual free R proof. -/
theorem exact_iff (d : Program) (m : RMode) (x : Bits) :
    Derives m [] (ask d x) <-> forall P : Bits -> Prop, Closed d P -> P x :=
  Iff.intro (fun h _ law => sound law h)
    (fun h => h _ (groundRules d m (V := []) []))

/-- R equality of closed tree codes reflects literal tree equality. -/
theorem code_eq_iff {mode : RMode} (x y : Bits) :
    Higher.Derives mode (V := []) [] (.eq (encode x) (encode y)) <-> x = y := by
  constructor
  next =>
    intro p
    have eq : Higher.value Higher.Subst.empty (encode (V := []) x) =
        Higher.value Higher.Subst.empty (encode (V := []) y) :=
      p.soundness Higher.trivialModel () Higher.Subst.empty (by intro _ h; cases h)
    have k := congrArg observe eq
    change read (Higher.Subst.image Higher.Subst.empty (encode (V := []) x)) =
      read (Higher.Subst.image Higher.Subst.empty (encode (V := []) y)) at k
    rwa [image_encode, image_encode, read_encode, read_encode] at k
  next => intro h; subst y; exact .same _ _
end Logic.Reasoning.Higher.Horn
