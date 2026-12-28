import Logic.Reasoning.Adequacy.Quantified.Representation

/-! Compile the residual obligations of an intrinsically typed certificate.
The typed decoder has already checked all rule indices. R checks the
remaining equations, structural permissions and conjunctions. Conversion
compares the literal codes of the reference beta/eta normal forms. -/

namespace Logic.Reasoning.Adequacy.Quantified

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness

open Specification.Indexed

variable {S : Logic.HigherOrder.Signature} {N : List (Ty S.arity)}

def Holds (A : Higher.Formula []) := Higher.Derives .free [] A

theorem both {A B : Higher.Formula []} :
    Holds (.conj A B) <-> Holds A /\ Holds B :=
  Iff.intro (fun p => And.intro (Higher.Derives.first _ _ p) (Higher.Derives.second _ _ p))
    (fun h => Higher.Derives.pair _ _ h.1 h.2)

def done : Higher.Formula [] := .imp .bot .bot

theorem done_iff : Holds done <-> true = true :=
  Iff.intro (fun _ => rfl) (fun _ => Higher.Derives.introImp _ _ (.hyp _ (.head _)))

def sameData {X : Type} [Codec X] (x y : X) : Higher.Formula [] := .eq (quoteR x) (quoteR y)

theorem same_iff {X : Type} [Codec X] (x y : X) : Holds (sameData x y) <-> x = y :=
  literal_iff x y

def fact {G hist fs f} : FactTree (S := S) (N := N) (G := G) hist fs f -> Higher.Formula []
  | .hyp _ | .history _ => done
  | .convert t u => sameData (BetaEta.normalize t) (BetaEta.normalize u)
  | .symm p | .congr _ p => fact p
  | .trans p q => .conj (fact p) (fact q)
  | .freshCongr p q r => .conj (.conj (fact p) (fact q)) (fact r)

theorem fact_iff {G hist fs f} (p : FactTree (S := S) (N := N) (G := G) hist fs f) :
    Holds (fact p) <-> p.check = true := by
  induction p <;> simp only [fact, FactTree.check, both, done_iff, same_iff, checkBetaEta,
    decide_eq_true_eq, Bool.and_eq_true, *]

def every {a} : (G : List (Ty a)) ->
    ({s : Ty a} -> Logic.HigherOrder.Var G s -> Higher.Formula []) -> Higher.Formula []
  | [], _ => done
  | _ :: g, f => .conj (f .here) (every g (fun v => f (.there v)))

theorem every_iff {a} (G : List (Ty a))
    (f : {s : Ty a} -> Logic.HigherOrder.Var G s -> Higher.Formula [])
    (test : {s : Ty a} -> Logic.HigherOrder.Var G s -> Bool)
    (eq : forall {s} (v : Logic.HigherOrder.Var G s), Holds (f v) <-> test v = true) :
    Holds (every G f) <-> allVars G test = true := by
  induction G with
  | nil => exact done_iff
  | cons s g ih =>
    rw [every, allVars, both, Bool.and_eq_true, eq]
    exact and_congr_right (fun _ => ih _ _ (fun v => eq (.there v)))

def instances {P G h fs a b} :
    InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b -> Higher.Formula []
  | .substitute (H := H) _ _ _ _ eq => every H (fun v => fact (eq v))

theorem instances_iff {P G h fs a b}
    (t : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b) :
    Holds (instances t) <-> t.check = true := by
  cases t with
  | substitute body sigma tau labels eq =>
    rw [instances, InstanceTree.check]
    exact every_iff _ _ _ (fun v => fact_iff (eq v))

def full (m : Logic.Mode) : Higher.Formula [] :=
  .eq (Higher.Horn.encode (tree (putMode m))) (Higher.Horn.encode (tree (putMode .full)))

theorem full_iff (m : Logic.Mode) : Holds (full m) <-> fullMode m = true := by
  unfold Holds full
  rw [Higher.Horn.code_eq_iff]
  cases m <;> decide

def reusableGoal {P G} (g : Binding.Quantified.Context S N P G) :=
  Higher.Horn.ask reuseProgram (data g)

theorem reusableGoal_iff {P G} (g : Binding.Quantified.Context S N P G) :
    Holds (reusableGoal g) <-> reusable g = true :=
  (reusableInR g).trans (reusable_iff g).symm

def obligations {m P G h g c} :
    Tree (S := S) (N := N) m (P := P) (G := G) h g c -> Higher.Formula []
  | .id | .oneR | .topR | .zeroL => done
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .derelict p | .weaken p | .contract p
  | .allR p | .allL _ p | .exR _ p | .exL p | .allPredR p | .allPredL _ p
  | .exPredR _ p | .exPredL p | .blockR p | .blockL p
  | .factL _ p | .contractFact _ p => obligations p
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => .conj (obligations p) (obligations q)
  | .promote (Gamma := g) p => .conj (reusableGoal g) (obligations p)
  | .cut p q => .conj (.conj (full m) (obligations p)) (obligations q)
  | .factR f p => .conj (fact f) (obligations p)
  | .facts f => fact f
  | .absurdFacts f => fact f.evidence
  | .rewrite eq p => .conj (instances eq) (obligations p)

theorem obligations_iff {m P G h g c}
    (p : Tree (S := S) (N := N) m (P := P) (G := G) h g c) :
    Holds (obligations p) <-> p.check = true := by
  induction p <;> simp only [obligations, Tree.check, both, done_iff, reusableGoal_iff,
    full_iff, fact_iff, ConflictTree.check, instances_iff, Bool.and_eq_true, *]

theorem typed_iff (c : Claim S) :
    (exists t : Evidence c, Holds (obligations t)) <-> Provable c := by
  exact (exists_congr (fun t => obligations_iff t)).trans (accepted_iff _ _ _)

/-- The verifier chooses the R claim after decoding the typed proof.
A prover cannot substitute a different residual goal. -/
def goalFor (S : Logic.HigherOrder.Signature) (expected evidence : List Nat) :
    Option (Higher.Formula []) := do
  let c <- unpack (Claim S) expected
  let t <- unpack (Evidence c) evidence
  return obligations t

theorem goalFor_iff (S : Logic.HigherOrder.Signature) (expected evidence : List Nat) :
    (exists A, goalFor S expected evidence = some A /\ Holds A) <->
      checkTokens S expected evidence = true := by
  unfold goalFor checkTokens
  cases h : unpack (Claim S) expected with
  | none => simp
  | some c =>
    cases k : unpack (Evidence c) evidence with
    | none => simp [verify, k]
    | some t => simp [verify, k, obligations_iff]

def replay (S : Logic.HigherOrder.Signature) (expected evidence proof : List Nat) : Bool :=
  match goalFor S expected evidence with
  | none => false
  | some A =>
    let c := Higher.Wire.Claim.mk .free [] [] A
    Higher.Wire.checkTokens (Higher.Wire.emit c.encode []) proof

theorem replay_iff (S : Logic.HigherOrder.Signature) (expected evidence : List Nat) :
    (exists proof, replay S expected evidence proof = true) <->
      checkTokens S expected evidence = true := by
  rw [<- goalFor_iff]
  unfold replay
  cases goalFor S expected evidence with
  | none => simp
  | some A =>
    simp only [Option.some.injEq, exists_eq_left']
    exact Higher.Wire.checkTokens_iff (.mk .free [] [] A)

theorem twoCheckers (c : Claim S) :
    (exists evidence proof, replay S (tokens c) evidence proof = true) <-> Provable c :=
  (exists_congr (fun evidence => replay_iff S (tokens c) evidence)).trans (coverage c)

end Logic.Reasoning.Adequacy.Quantified
