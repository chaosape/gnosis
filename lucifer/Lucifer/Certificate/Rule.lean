import Lucifer.Derivation

namespace Lucifer.Certificate
open Formula

abbrev Sequent := Prod Context Formula

def isBang : Formula -> Bool
  | .bang _ => true
  | _ => false

theorem reusableCheck (G : Context) : G.all isBang = true <-> Reusable G := by
  rw [List.all_eq_true]
  constructor
  . intro h A ha
    have yes := h A ha
    cases A <;> simp only [isBang, Bool.false_eq_true] at yes
    exact .intro _ rfl
  . intro h A ha
    let .intro B eq := h ha
    rw [eq]
    rfl

/-- Local rule data, independent of whether any premise has a proof. -/
inductive Rule where
  | identity (A : Formula)
  | exchange (G D : Context) (C : Formula)
  | oneR
  | oneL (G : Context) (C : Formula)
  | tensorR (G D : Context) (A B : Formula)
  | tensorL (G : Context) (A B C : Formula)
  | lolliR (G : Context) (A B : Formula)
  | lolliL (G D : Context) (A B C : Formula)
  | withR (G : Context) (A B : Formula)
  | withL1 (G : Context) (A B C : Formula)
  | withL2 (G : Context) (A B C : Formula)
  | plusR1 (G : Context) (A B : Formula)
  | plusR2 (G : Context) (A B : Formula)
  | plusL (G : Context) (A B C : Formula)
  | topR (G : Context)
  | zeroL (G : Context) (C : Formula)
  | promote (G : Context) (A : Formula)
  | derelict (G : Context) (A C : Formula)
  | weaken (G : Context) (A C : Formula)
  | contract (G : Context) (A C : Formula)
  | cut (G D : Context) (A C : Formula)
  deriving Repr

def Rule.premises : Rule -> List Sequent
  | .identity _ => []
  | .exchange G _ C => [(G,C)]
  | .oneR => []
  | .oneL G C => [(G,C)]
  | .tensorR G D A B => [(G,A),(D,B)]
  | .tensorL G A B C => [(A :: B :: G,C)]
  | .lolliR G A B => [(A :: G,B)]
  | .lolliL G D A B C => [(G,A),(B :: D,C)]
  | .withR G A B => [(G,A),(G,B)]
  | .withL1 G A _ C => [(A :: G,C)]
  | .withL2 G _ B C => [(B :: G,C)]
  | .plusR1 G A _ => [(G,A)]
  | .plusR2 G _ B => [(G,B)]
  | .plusL G A B C => [(A :: G,C),(B :: G,C)]
  | .topR _ => []
  | .zeroL _ _ => []
  | .promote G A => [(G,A)]
  | .derelict G A C => [(A :: G,C)]
  | .weaken G _ C => [(G,C)]
  | .contract G A C => [((!A) :: (!A) :: G,C)]
  | .cut G D A C => [(G,A),(A :: D,C)]

def Rule.conclusion : Rule -> Sequent
  | .identity A => ([A], A)
  | .exchange _ D C => (D,C)
  | .oneR => ([],one)
  | .oneL G C => (one :: G,C)
  | .tensorR G D A B => (G ++ D,A ** B)
  | .tensorL G A B C => ((A ** B) :: G,C)
  | .lolliR G A B => (G,A -o B)
  | .lolliL G D A B C => ((A -o B) :: (G ++ D),C)
  | .withR G A B => (G,A & B)
  | .withL1 G A B C => ((A & B) :: G,C)
  | .withL2 G A B C => ((A & B) :: G,C)
  | .plusR1 G A B => (G,A + B)
  | .plusR2 G A B => (G,A + B)
  | .plusL G A B C => ((A + B) :: G,C)
  | .topR G => (G,top)
  | .zeroL G C => (zero :: G,C)
  | .promote G A => (G,!A)
  | .derelict G A C => ((!A) :: G,C)
  | .weaken G A C => ((!A) :: G,C)
  | .contract G A C => ((!A) :: G,C)
  | .cut G D _ C => (G ++ D,C)


def Rule.allowed : Rule -> Bool
  | .exchange G D _ => decide (G.Perm D)
  | .promote G _ => G.all isBang
  | _ => true

theorem Rule.sound (r : Rule) (h : r.allowed = true)
    (premises : forall s, List.Mem s r.premises -> Provable s.1 s.2) :
    Provable r.conclusion.1 r.conclusion.2 := by
  cases r with
  | identity A =>
    exact .id
  | exchange G D C =>
    have h : G.Perm D := of_decide_eq_true h
    exact .exchange h (premises _ (.head _))
  | oneR  =>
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
  | cut G D A C =>
    exact .cut rfl (premises _ (.head _)) (premises _ (.tail _ (.head _)))

end Lucifer.Certificate
