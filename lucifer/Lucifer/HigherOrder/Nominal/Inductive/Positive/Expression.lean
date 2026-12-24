import Lucifer.HigherOrder.Nominal.Inductive.Positive.Body

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Source expressions have unrestricted recursive occurrences. Elaboration
    checks their polarity before constructing an object recursive family. -/
inductive Expression (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) : List (Ty S.arity) -> Type where
  | recur {K G} (i : Slot P K) (args : Substitution S K G) : Expression S N P G
  | fixed {G} (a : Formula S N G) : Expression S N P G
  | tensor {G} (a b : Expression S N P G) : Expression S N P G
  | lolli {G} (a b : Expression S N P G) : Expression S N P G
  | conj {G} (a b : Expression S N P G) : Expression S N P G
  | plus {G} (a b : Expression S N P G) : Expression S N P G
  | bang {G} (a : Expression S N P G) : Expression S N P G
  | all {G} (s : Ty S.arity) (a : Expression S N P (s :: G)) : Expression S N P G
  | ex {G} (s : Ty S.arity) (a : Expression S N P (s :: G)) : Expression S N P G
  | nabla {G} (s : Ty S.arity) (allowed : List.Mem s N) (a : Expression S N P (s :: G)) : Expression S N P G

namespace Expression

def check {G} (a : Expression S N P G) (polarity : Bool) : Bool :=
  match a with
  | .recur _ _ => polarity
  | .fixed _ => true
  | .tensor a b | .conj a b | .plus a b => check a polarity && check b polarity
  | .lolli a b => check a (!polarity) && check b polarity
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => check a polarity

def fill (rho : Assignment S N P) {G} (a : Expression S N P G) : Formula S N G :=
  match a with
  | .recur i args => substituteFormula args (rho i)
  | .fixed a => a
  | .tensor a b => .tensor (fill rho a) (fill rho b)
  | .lolli a b => .lolli (fill rho a) (fill rho b)
  | .conj a b => .conj (fill rho a) (fill rho b)
  | .plus a b => .plus (fill rho a) (fill rho b)
  | .bang a => .bang (fill rho a)
  | .all s a => .all s (fill rho a)
  | .ex s a => .ex s (fill rho a)
  | .nabla s allowed a => .nabla s allowed (fill rho a)

def prepare {G} (a : Expression S N P G) (polarity : Bool) (h : check a polarity = true) : Pattern S N P polarity G :=
  match a with
  | .recur i args => by cases polarity with
    | false => cases h
    | true => exact .recur i args
  | .fixed a => .fixed a
  | .tensor a b => .tensor (prepare a polarity (Bool.and_eq_true_iff.mp h).1) (prepare b polarity (Bool.and_eq_true_iff.mp h).2)
  | .lolli a b => .lolli (prepare a (!polarity) (Bool.and_eq_true_iff.mp h).1) (prepare b polarity (Bool.and_eq_true_iff.mp h).2)
  | .conj a b => .conj (prepare a polarity (Bool.and_eq_true_iff.mp h).1) (prepare b polarity (Bool.and_eq_true_iff.mp h).2)
  | .plus a b => .plus (prepare a polarity (Bool.and_eq_true_iff.mp h).1) (prepare b polarity (Bool.and_eq_true_iff.mp h).2)
  | .bang a => .bang (prepare a polarity h)
  | .all s a => .all s (prepare a polarity h)
  | .ex s a => .ex s (prepare a polarity h)
  | .nabla s allowed a => .nabla s allowed (prepare a polarity h)

def erase {G polarity} (a : Pattern S N P polarity G) : Expression S N P G :=
  match a with
  | .recur i args => .recur i args
  | .fixed a => .fixed a
  | .tensor a b => .tensor (erase a) (erase b)
  | .lolli a b => .lolli (erase a) (erase b)
  | .conj a b => .conj (erase a) (erase b)
  | .plus a b => .plus (erase a) (erase b)
  | .bang a => .bang (erase a)
  | .all s a => .all s (erase a)
  | .ex s a => .ex s (erase a)
  | .nabla s allowed a => .nabla s allowed (erase a)

theorem checkErase {G polarity} (a : Pattern S N P polarity G) : check (erase a) polarity = true := by
  match a with
  | .recur _ _ | .fixed _ => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (checkErase a) (checkErase b))
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact checkErase a
termination_by structural a

theorem erasePrepare {G} (a : Expression S N P G) (polarity : Bool) (h : check a polarity = true) :
    erase (prepare a polarity h) = a := by
  match a with
  | .recur _ _ =>
    cases polarity with
    | false => cases h
    | true => rfl
  | .fixed _ => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [prepare, erase, erasePrepare a, erasePrepare b]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [prepare, erase, erasePrepare a polarity h]
termination_by structural a

theorem fillErase {G polarity} (a : Pattern S N P polarity G) (rho : Assignment S N P) :
    fill rho (erase a) = a.fill rho := by
  match a with
  | .recur _ _ | .fixed _ => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b => simp only [erase, fill, Pattern.fill, fillErase a rho, fillErase b rho]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [erase, fill, Pattern.fill, fillErase a rho]
termination_by structural a

theorem prepareFill {G} (a : Expression S N P G) (polarity : Bool) (h : check a polarity = true) (rho : Assignment S N P) :
    (prepare a polarity h).fill rho = fill rho a := by
  rw [<- fillErase, erasePrepare]

/-- Exact recognition of the signed grammar, not a test for semantic
    monotonicity of every expression. -/
theorem checkIffRepresentable {G} (a : Expression S N P G) (polarity : Bool) :
    check a polarity = true <-> exists b : Pattern S N P polarity G, erase b = a := by
  constructor
  . intro h; exact .intro (prepare a polarity h) (erasePrepare a polarity h)
  . intro h; let .intro b eq := h; rw [<- eq]; exact checkErase b

def compile {G} (a : Expression S N P G) (polarity : Bool) : Option (Pattern S N P polarity G) :=
  if h : check a polarity = true then some (prepare a polarity h) else none

theorem compileSuccess {G} (a : Expression S N P G) (polarity : Bool) : (compile a polarity).isSome = check a polarity := by
  unfold compile
  split <;> simp_all

theorem compileNone {G} (a : Expression S N P G) (polarity : Bool) : compile a polarity = none <-> check a polarity = false := by
  unfold compile
  split <;> simp_all

theorem compileReconstruct {G} (a : Expression S N P G) (polarity : Bool) (b : Pattern S N P polarity G)
    (h : compile a polarity = some b) : erase b = a := by
  unfold compile at h
  split at h
  . cases Option.some.inj h
    exact erasePrepare _ _ _
  . cases h

end Expression
end Lucifer.HigherOrder.Nominal.Inductive.Positive
