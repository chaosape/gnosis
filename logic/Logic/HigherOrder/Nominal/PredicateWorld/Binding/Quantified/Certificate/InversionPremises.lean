import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessRun
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Scope
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IdentityExpansion
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Check

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
open Logic.HigherOrder.Quantified (weakeningSubstitution liftSubstitution)
open Witness (Ready)
variable {S : Signature} {N : List (Ty S.arity)} {P G}
  {h : History S N P G} {g : Context S N P G} {a b c : Formula S N P G}

abbrev Free {P G} (h : History S N P G) (g : Context S N P G) (c : Formula S N P G) :=
  { p : Tree .free h g c // p.check = true }

def castGoal {d} (eg : g = d) (ec : a = b) (p : Free h g a) : Free h d b := by
  cases eg
  cases ec
  exact p

def move {d} (perm : Permutation g d) (p : Free h g a) : Free h d a :=
  .mk (.exchange perm p.val) p.property

/-- Inversion is derived from executable single-cut admissibility. Each
    small adapter below consumes or provides exactly the principal formula.
    Instantiating ready is confined to the public interface. -/
def compose (ready : Ready S N) {d} (p : Free h g a) (q : Free h (a :: d) c) :
    Free h (g ++ d) c :=
  let out := Witness.join ready (.mk p.val (.intro p.property (p.val.freeHasNoCut p.property)))
    (.mk q.val (.intro q.property (q.val.freeHasNoCut q.property)))
  .mk out.val out.property.1

def project (ready : Ready S N) (p : Free h g a) (q : Free h [a] c) : Free h g c :=
  castGoal (List.append_nil _) rfl (compose ready p q)

def invertLolli (ready : Ready S N) (p : Free h g (.lolli a b)) : Free h (a :: g) b :=
  move (.pullFront a g []) (compose ready p (.mk (.lolliL .id .id) rfl)) |>
    castGoal (by rw [List.append_nil]) rfl

variable {s : Ty S.arity} {K : List (Ty S.arity)}

private def enterTerm (p : Free h g c) (s : Ty S.arity) :
    Free (.ordinary s h) (weakenTerm s g) (c.substitute (weakeningSubstitution s)) :=
  let q := p.val.enterOrdinary s
  .mk q.tree (q.acceptance p.property)

private def enterPred (p : Free h g c) (K : List (Ty S.arity)) :
    Free (.predicate K h) (weakenPredicate K g) (c.rename (fun i => .there i)) :=
  let q := p.val.enterPredicate K
  .mk q.tree (q.acceptance p.property)

def invertAll (ready : Ready S N) {body : Formula S N P (s :: G)}
    (p : Free h g (.all s body)) :
    Free (.ordinary s h) (weakenTerm s g) body := by
  let b := body.substitute (liftSubstitution s (weakeningSubstitution s))
  have id : Free (.ordinary s h) [b.instantiateTerm (.var .here)] body :=
    castGoal rfl (instantiateLiftVariable body) (.mk .id rfl)
  exact project ready (enterTerm p s) (.mk (.allL (a := b) (.var .here) id.val) id.property)

def invertEx (ready : Ready S N) {body : Formula S N P (s :: G)}
    (p : Free h (.ex s body :: g) c) :
    Free (.ordinary s h) (body :: weakenTerm s g) (c.substitute (weakeningSubstitution s)) := by
  let b := body.substitute (liftSubstitution s (weakeningSubstitution s))
  have id : Free (.ordinary s h) [body] (b.instantiateTerm (.var .here)) :=
    castGoal rfl (instantiateLiftVariable body).symm (.mk .id rfl)
  exact compose ready (.mk (.exR (a := b) (.var .here) id.val) id.property) (enterTerm p s)

def invertAllPred (ready : Ready S N) {body : Formula S N (K :: P) G}
    (p : Free h g (.allPred K body)) :
    Free (.predicate K h) (weakenPredicate K g) body := by
  let b : Formula S N (K :: K :: P) G := body.rename (liftRenaming K (fun i => .there i))
  let v : Formula S N (K :: P) (K ++ G) := .pred .here (formalArguments K G)
  have id : Free (.predicate K h) [b.instantiatePredicate v] body :=
    castGoal rfl (instantiateLiftPredicate body) (.mk .id rfl)
  exact project ready (enterPred p K) (.mk (.allPredL (a := b) v id.val) id.property)

def invertExPred (ready : Ready S N) {body : Formula S N (K :: P) G}
    (p : Free h (.exPred K body :: g) c) :
    Free (.predicate K h) (body :: weakenPredicate K g) (c.rename (fun i => .there i)) := by
  let b : Formula S N (K :: K :: P) G := body.rename (liftRenaming K (fun i => .there i))
  let v : Formula S N (K :: P) (K ++ G) := .pred .here (formalArguments K G)
  have id : Free (.predicate K h) [body] (b.instantiatePredicate v) :=
    castGoal rfl (instantiateLiftPredicate body).symm (.mk .id rfl)
  exact compose ready (.mk (.exPredR (a := b) v id.val) id.property) (enterPred p K)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
