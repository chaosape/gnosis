import Prover.Ground

/-! Extract a required atom from the conclusions of an established
R theory. An atom inside just one alternative, or an undischarged
implication, cannot be used as an unconditional guarantee. -/
namespace Gnosis.Prover.Reasoning.Ground

def demands (i : Nat) : Form -> Bool
  | .atom n => n == i
  | .both a b => demands i a || demands i b
  | .either a b => demands i a && demands i b
  | .bottom | .arrow .. => false

theorem demanded {facts : Nat -> Prop} {i : Nat} {g : Form}
    (h : demands i g) (proof : g.holds facts) : facts i := by
  induction g with
  | atom n =>
    have eq : n = i := eq_of_beq h
    subst n
    exact proof
  | bottom | arrow => contradiction
  | both a b l r =>
    rcases Bool.or_eq_true_iff.mp h with x | y
    . exact l x proof.1
    . exact r y proof.2
  | either a b l r =>
    have both := Bool.and_eq_true_iff.mp h
    rcases proof with x | y
    . exact l both.1 x
    . exact r both.2 y

variable {A : Type}

structure Required (t : Theory A) where
  index : Nat
  name : String
  item : A
  found : t.atoms[index]? = some (name,item)
  used : t.claims.any (fun e => demands index e.2)

theorem Required.holds {t : Theory A} {pred : A -> Prop}
    (x : Required t) (h : Supported (t.meaning pred) t.claims) : pred x.item := by
  let .intro e (.intro mem yes) := List.any_eq_true.mp x.used
  have w := demanded yes (h e mem)
  unfold Theory.meaning at w
  rw [x.found] at w
  exact w

def requireFact (t : Theory A) (test : A -> Bool) :
    Except String {x : Required t // test x.item} := do
  for i in List.range t.atoms.length do
    if used : t.claims.any (fun e => demands i e.2) then
      match found : t.atoms[i]? with
      | none => pure ()
      | some (name,a) =>
        if ok : test a then
          return .mk (.mk i name a found used) ok
  throw "no matching atom required by the R conclusions"

end Gnosis.Prover.Reasoning.Ground
