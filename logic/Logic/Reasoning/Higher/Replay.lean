import Logic.Reasoning.Higher.Claim

/-! Decoder and replay for all 24 rule tags. The expected claim is
supplied separately. Free mode, context and conclusion are checked on
the decoded evidence. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

namespace Wire
open Raw

def tree {V : List Ty} : Tree V -> Raw
  | .hyp A =>
      pair (num 0) (formula A)
  | .absurd C d0 =>
      pair (num 1) (pair (formula C) (tree d0))
  | .pair A B d0 d1 =>
      pair (num 2) (pair (formula A) (pair (formula B) (pair (tree d0) (tree d1))))
  | .first A B d0 =>
      pair (num 3) (pair (formula A) (pair (formula B) (tree d0)))
  | .second A B d0 =>
      pair (num 4) (pair (formula A) (pair (formula B) (tree d0)))
  | .inl A B d0 =>
      pair (num 5) (pair (formula A) (pair (formula B) (tree d0)))
  | .inr A B d0 =>
      pair (num 6) (pair (formula A) (pair (formula B) (tree d0)))
  | .casesOnSum A B C d0 d1 d2 =>
      pair (num 7) (pair (formula A) (pair (formula B) (pair (formula C) (pair (tree d0) (pair (tree d1) (tree d2))))))
  | .introImp A B d0 =>
      pair (num 8) (pair (formula A) (pair (formula B) (tree d0)))
  | .applyImp A B d0 d1 =>
      pair (num 9) (pair (formula A) (pair (formula B) (pair (tree d0) (tree d1))))
  | .allI s D d0 =>
      pair (num 10) (pair (ty s) (pair (formula D) (tree d0)))
  | .allE s D x d0 =>
      pair (num 11) (pair (ty s) (pair (formula D) (pair (term x) (tree d0))))
  | .exI s D x d0 =>
      pair (num 12) (pair (ty s) (pair (formula D) (pair (term x) (tree d0))))
  | .exE s D C d0 d1 =>
      pair (num 13) (pair (ty s) (pair (formula D) (pair (formula C) (pair (tree d0) (tree d1)))))
  | .genericI L N d0 =>
      pair (num 14) (pair (seq watch L) (pair (formula N) (tree d0)))
  | .genericE L N C d0 d1 =>
      pair (num 15) (pair (seq watch L) (pair (formula N) (pair (formula C) (pair (tree d0) (tree d1)))))
  | .same s x =>
      pair (num 16) (pair (ty s) (term x))
  | .replace s x y D d0 d1 =>
      pair (num 17) (pair (ty s) (pair (term x) (pair (term y) (pair (formula D) (pair (tree d0) (tree d1))))))
  | .beta s a t x =>
      pair (num 18) (pair (ty s) (pair (ty a) (pair (term t) (term x))))
  | .eta s a f =>
      pair (num 19) (pair (ty s) (pair (ty a) (term f)))
  | .distinct n m =>
      pair (num 20) (pair (num n) (num m))
  | .clash u v d0 d1 =>
      pair (num 21) (pair (term u) (pair (term v) (pair (tree d0) (tree d1))))
  | .principle r =>
      pair (num 22) (principle r)
  | .cut A C d0 d1 =>
      pair (num 23) (pair (formula A) (pair (formula C) (pair (tree d0) (tree d1))))

def getTree (V : List Ty) : Raw -> Option (Tree V)
  | pair (num 0) rA => do
    return .hyp (<- getFormula V rA)
  | pair (num 1) (pair rC rd0) => do
    return .absurd (<- getFormula V rC) (<- getTree V rd0)
  | pair (num 2) (pair rA (pair rB (pair rd0 rd1))) => do
    return .pair (<- getFormula V rA) (<- getFormula V rB) (<- getTree V rd0) (<- getTree V rd1)
  | pair (num 3) (pair rA (pair rB rd0)) => do
    return .first (<- getFormula V rA) (<- getFormula V rB) (<- getTree V rd0)
  | pair (num 4) (pair rA (pair rB rd0)) => do
    return .second (<- getFormula V rA) (<- getFormula V rB) (<- getTree V rd0)
  | pair (num 5) (pair rA (pair rB rd0)) => do
    return .inl (<- getFormula V rA) (<- getFormula V rB) (<- getTree V rd0)
  | pair (num 6) (pair rA (pair rB rd0)) => do
    return .inr (<- getFormula V rA) (<- getFormula V rB) (<- getTree V rd0)
  | pair (num 7) (pair rA (pair rB (pair rC (pair rd0 (pair rd1 rd2))))) => do
    return .casesOnSum (<- getFormula V rA) (<- getFormula V rB) (<- getFormula V rC) (<- getTree V rd0) (<- getTree V rd1) (<- getTree V rd2)
  | pair (num 8) (pair rA (pair rB rd0)) => do
    return .introImp (<- getFormula V rA) (<- getFormula V rB) (<- getTree V rd0)
  | pair (num 9) (pair rA (pair rB (pair rd0 rd1))) => do
    return .applyImp (<- getFormula V rA) (<- getFormula V rB) (<- getTree V rd0) (<- getTree V rd1)
  | pair (num 10) (pair rs (pair rD rd0)) => do
    let s <- getTy rs
    return .allI s (<- getFormula (s :: V) rD) (<- getTree (s :: V) rd0)
  | pair (num 11) (pair rs (pair rD (pair rx rd0))) => do
    let s <- getTy rs
    return .allE s (<- getFormula (s :: V) rD) (<- getTerm V s rx) (<- getTree V rd0)
  | pair (num 12) (pair rs (pair rD (pair rx rd0))) => do
    let s <- getTy rs
    return .exI s (<- getFormula (s :: V) rD) (<- getTerm V s rx) (<- getTree V rd0)
  | pair (num 13) (pair rs (pair rD (pair rC (pair rd0 rd1)))) => do
    let s <- getTy rs
    return .exE s (<- getFormula (s :: V) rD) (<- getFormula V rC) (<- getTree V rd0) (<- getTree (s :: V) rd1)
  | pair (num 14) (pair rL (pair rN rd0)) => do
    return .genericI (<- getSeq (getWatch V) rL) (<- getFormula (.name :: V) rN) (<- getTree (.name :: V) rd0)
  | pair (num 15) (pair rL (pair rN (pair rC (pair rd0 rd1)))) => do
    return .genericE (<- getSeq (getWatch V) rL) (<- getFormula (.name :: V) rN) (<- getFormula V rC) (<- getTree V rd0) (<- getTree (.name :: V) rd1)
  | pair (num 16) (pair rs rx) => do
    let s <- getTy rs
    return .same s (<- getTerm V s rx)
  | pair (num 17) (pair rs (pair rx (pair ry (pair rD (pair rd0 rd1))))) => do
    let s <- getTy rs
    return .replace s (<- getTerm V s rx) (<- getTerm V s ry) (<- getFormula (s :: V) rD) (<- getTree V rd0) (<- getTree V rd1)
  | pair (num 18) (pair rs (pair ra (pair rt rx))) => do
    let s <- getTy rs
    let a <- getTy ra
    return .beta s a (<- getTerm (s :: V) a rt) (<- getTerm V s rx)
  | pair (num 19) (pair rs (pair ra rf)) => do
    let s <- getTy rs
    let a <- getTy ra
    return .eta s a (<- getTerm V (.arr s a) rf)
  | pair (num 20) (pair (num n) (num m)) => do
    return .distinct n m
  | pair (num 21) (pair ru (pair rv (pair rd0 rd1))) => do
    return .clash (<- getTerm V .name ru) (<- getTerm V .name rv) (<- getTree V rd0) (<- getTree V rd1)
  | pair (num 22) rr => do
    return .principle (<- getPrinciple rr)
  | pair (num 23) (pair rA (pair rC (pair rd0 rd1))) => do
    return .cut (<- getFormula V rA) (<- getFormula V rC) (<- getTree V rd0) (<- getTree V rd1)
  | _ => none

theorem get_tree (t : Tree V) : getTree V (tree t) = some t := by
  induction t <;> simp_all [tree, getTree, get_principle, get_formula, get_term,
    get_ty, get_seq get_watch]

def Claim.provable (c : Claim) := Derives c.mode c.assumptions c.goal

def replay (expected : Claim) (raw : Raw) : Bool :=
  match getTree expected.scope raw with
  | none => false
  | some t => Tree.check expected.mode expected.assumptions expected.goal t

theorem replay_sound {c : Claim} {raw : Raw} (h : replay c raw = true) : c.provable := by
  unfold replay at h
  split at h
  next => contradiction
  next t _ => exact t.sound h

theorem replay_iff (c : Claim) : (exists raw, replay c raw = true) <-> c.provable := by
  constructor
  next => intro h; cases h; exact replay_sound (by assumption)
  next =>
    intro h
    cases Tree.complete h; rename_i t ok
    exact Exists.intro (tree t) (by rw [replay, get_tree]; exact ok)

end Wire
end Logic.Reasoning.Higher
