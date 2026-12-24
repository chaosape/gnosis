import Lucifer.FirstOrder.Derivation
import Lucifer.FirstOrder.Certificate.Equality

namespace Lucifer.FirstOrder.Certificate
open FirstOrder.Formula
local infixr:70 " ** " => FirstOrder.Formula.tensor
local infixr:66 " & " => FirstOrder.Formula.conj
local infixr:60 " -o " => FirstOrder.Formula.lolli
local prefix:max "!" => FirstOrder.Formula.bang
local instance {H} : Add (FirstOrder.Formula H) := .mk FirstOrder.Formula.plus

structure Sequent where
  variables : List Ty
  assumptions : Context variables
  conclusion : Formula variables
  deriving DecidableEq

abbrev Sequent.Provable (s : Sequent) := FirstOrder.Provable s.assumptions s.conclusion

def isBang {H} : Formula H -> Bool
  | .bang _ => true
  | _ => false

theorem reusableCheck {H} (G : Context H) : G.all isBang = true <-> Reusable G := by
  rw [List.all_eq_true]
  constructor
  . intro h A ha
    have yes := h A ha
    cases A <;> simp only [isBang, Bool.false_eq_true] at yes
    exact .intro _ rfl
  . intro h A ha
    let .intro B eq := h A ha
    rw [eq]
    rfl

/-- Local rule data, independent of whether any premise has a proof. -/
inductive Rule (H : List Ty) where
  | identity (A : Formula H)
  | exchange (G D : Context H) (C : Formula H)
  | oneR
  | oneL (G : Context H) (C : Formula H)
  | tensorR (G D : Context H) (A B : Formula H)
  | tensorL (G : Context H) (A B C : Formula H)
  | lolliR (G : Context H) (A B : Formula H)
  | lolliL (G D : Context H) (A B C : Formula H)
  | withR (G : Context H) (A B : Formula H)
  | withL1 (G : Context H) (A B C : Formula H)
  | withL2 (G : Context H) (A B C : Formula H)
  | plusR1 (G : Context H) (A B : Formula H)
  | plusR2 (G : Context H) (A B : Formula H)
  | plusL (G : Context H) (A B C : Formula H)
  | topR (G : Context H)
  | zeroL (G : Context H) (C : Formula H)
  | promote (G : Context H) (A : Formula H)
  | derelict (G : Context H) (A C : Formula H)
  | weaken (G : Context H) (A C : Formula H)
  | contract (G : Context H) (A C : Formula H)
  | allR (G : Context H) (s : Ty) (A : Formula (s :: H))
  | allL (G : Context H) (s : Ty) (A : Formula (s :: H)) (t : Term H s) (C : Formula H)
  | exR (G : Context H) (s : Ty) (A : Formula (s :: H)) (t : Term H s)
  | exL (G : Context H) (s : Ty) (A : Formula (s :: H)) (C : Formula H)
  | cut (G D : Context H) (A C : Formula H)

def Rule.premises {H} : Rule H -> List Sequent
  | .identity _ => []
  | .exchange G _ C => [.mk H G C]
  | .oneR => []
  | .oneL G C => [.mk H G C]
  | .tensorR G D A B => [.mk H G A, .mk H D B]
  | .tensorL G A B C => [.mk H (A :: B :: G) C]
  | .lolliR G A B => [.mk H (A :: G) B]
  | .lolliL G D A B C => [.mk H G A, .mk H (B :: D) C]
  | .withR G A B => [.mk H G A, .mk H G B]
  | .withL1 G A _ C => [.mk H (A :: G) C]
  | .withL2 G _ B C => [.mk H (B :: G) C]
  | .plusR1 G A _ => [.mk H G A]
  | .plusR2 G _ B => [.mk H G B]
  | .plusL G A B C => [.mk H (A :: G) C, .mk H (B :: G) C]
  | .topR _ => []
  | .zeroL _ _ => []
  | .promote G A => [.mk H G A]
  | .derelict G A C => [.mk H (A :: G) C]
  | .weaken G _ C => [.mk H G C]
  | .contract G A C => [.mk H ((!A) :: (!A) :: G) C]
  | .allR G s A => [.mk (s :: H) (weakenContext s G) A]
  | .allL G s A t C => [.mk H (instantiate s t A :: G) C]
  | .exR G s A t => [.mk H G (instantiate s t A)]
  | .exL G s A C => [.mk (s :: H) (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s G) (weakenFormula s C)]
  | .cut G D A C => [.mk H G A, .mk H (A :: D) C]

def Rule.conclusion {H} : Rule H -> Sequent
  | .identity A => .mk H [A] A
  | .exchange _ D C => .mk H D C
  | .oneR => .mk H [] one
  | .oneL G C => .mk H (one :: G) C
  | .tensorR G D A B => .mk H (G ++ D) (A ** B)
  | .tensorL G A B C => .mk H ((A ** B) :: G) C
  | .lolliR G A B => .mk H G (A -o B)
  | .lolliL G D A B C => .mk H ((A -o B) :: (G ++ D)) C
  | .withR G A B => .mk H G (A & B)
  | .withL1 G A B C => .mk H ((A & B) :: G) C
  | .withL2 G A B C => .mk H ((A & B) :: G) C
  | .plusR1 G A B => .mk H G (A + B)
  | .plusR2 G A B => .mk H G (A + B)
  | .plusL G A B C => .mk H ((A + B) :: G) C
  | .topR G => .mk H G top
  | .zeroL G C => .mk H (zero :: G) C
  | .promote G A => .mk H G (!A)
  | .derelict G A C => .mk H ((!A) :: G) C
  | .weaken G A C => .mk H ((!A) :: G) C
  | .contract G A C => .mk H ((!A) :: G) C
  | .allR G s A => .mk H G (.all s A)
  | .allL G s A _ C => .mk H (.all s A :: G) C
  | .exR G s A _ => .mk H G (.ex s A)
  | .exL G s A C => .mk H (.ex s A :: G) C
  | .cut G D _ C => .mk H (G ++ D) C


def Rule.allowed {H} : Rule H -> Bool
  | .exchange G D _ => decide (G.Perm D)
  | .promote G _ => G.all isBang
  | _ => true

theorem Rule.sound {H} (r : Rule H) (h : r.allowed = true)
    (premises : forall s, List.Mem s r.premises -> s.Provable) :
    r.conclusion.Provable := by
  cases r with
  | identity A =>
    exact .id
  | exchange G D C =>
    have h : G.Perm D := of_decide_eq_true h
    exact .exchange h (premises _ (.head _))
  | oneR =>
    exact .oneR
  | oneL G C =>
    exact .oneL (premises _ (.head _))
  | tensorR G D A B =>
    exact .tensorR (premises _ (.head _)) (premises _ (.tail _ (.head _)))
  | tensorL G A B C =>
    exact .tensorL (premises _ (.head _))
  | lolliR G A B =>
    exact .lolliR (premises _ (.head _))
  | lolliL G D A B C =>
    exact .lolliL (premises _ (.head _)) (premises _ (.tail _ (.head _)))
  | withR G A B =>
    exact .withR (premises _ (.head _)) (premises _ (.tail _ (.head _)))
  | withL1 G A B C =>
    exact .withL1 (premises _ (.head _))
  | withL2 G A B C =>
    exact .withL2 (premises _ (.head _))
  | plusR1 G A B =>
    exact .plusR1 (premises _ (.head _))
  | plusR2 G A B =>
    exact .plusR2 (premises _ (.head _))
  | plusL G A B C =>
    exact .plusL (premises _ (.head _)) (premises _ (.tail _ (.head _)))
  | topR G =>
    exact .topR
  | zeroL G C =>
    exact .zeroL
  | promote G A =>
    exact .promote ((reusableCheck G).mp h) (premises _ (.head _))
  | derelict G A C =>
    exact .derelict (premises _ (.head _))
  | weaken G A C =>
    exact .weaken (premises _ (.head _))
  | contract G A C =>
    exact .contract (premises _ (.head _))
  | allR G s A => exact .allR (premises _ (.head _))
  | allL G s A t C => exact .allL (premises _ (.head _))
  | exR G s A t => exact .exR (premises _ (.head _))
  | exL G s A C => exact .exL (premises _ (.head _))
  | cut G D A C =>
    exact .cut rfl (premises _ (.head _)) (premises _ (.tail _ (.head _)))

end Lucifer.FirstOrder.Certificate
