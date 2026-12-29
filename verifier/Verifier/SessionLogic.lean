import Logic.Reasoning.Higher.Horn
import Logic.Reasoning.Higher.Mutual
import Logic.Reasoning.Higher.Cut

/-! Five mutually recursive R predicates for a finite stream session.
An index records the whole local judgment. Atomic premises describe
a single constructor instance. They never assert a recursive call.
The application supplies evidence for every atomic premise. -/
namespace Gnosis.Verifier.Stream.Copy.Protocol

open Logic.Reasoning Logic.Reasoning.BinderTrial
open Logic.Reasoning.Higher
open Higher.Horn (dataTy Code)
open Higher.Horn.Algebra (pair)

inductive Layer where
  | drain | reads | input | inputs | session
  deriving DecidableEq

abbrev slots := [dataTy, dataTy, dataTy, dataTy, dataTy]

def slot : Layer -> Var slots dataTy
  | .drain => .head _
  | .reads => .tail _ (.head _)
  | .input => .tail _ (.tail _ (.head _))
  | .inputs => .tail _ (.tail _ (.tail _ (.head _)))
  | .session => .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

-- The five relation symbols are empty, blocked, emit, fault and join.
-- Symbol 5 is available for the observation invariant. Higher numbers
-- distinguish the judgment kinds, including at rule leaves.
def baseId (blocked : Bool) : Nat := if blocked then 1 else 0
def nextId (fault : Bool) : Nat := if fault then 3 else 2
def kindId (l : Layer) : Nat := l.ctorIdx + 6

abbrev x : Code [dataTy] := .var (.head _)
abbrev x1 : Code [dataTy,dataTy] := .var (.tail _ (.head _))
abbrev y1 : Code [dataTy,dataTy] := .var (.head _)
abbrev x2 : Code [dataTy,dataTy,dataTy] := .var (.tail _ (.tail _ (.head _)))
abbrev y2 : Code [dataTy,dataTy,dataTy] := .var (.tail _ (.head _))
abbrev z2 : Code [dataTy,dataTy,dataTy] := .var (.head _)

inductive Rule where
  | base (blocked : Bool)
  | next (fault : Bool) (child : Layer)
  | join (first second : Layer)
  | either (left right : Rule)

def Rule.body : Rule -> Higher.Body slots [dataTy]
  | .base b => .test (baseId b) x
  | .next f j => .ex dataTy (.both (.test (nextId f) (pair x1 y1)) (.call (slot j) y1))
  | .join j k => .ex dataTy (.ex dataTy (.both (.test 4 (pair x2 (pair y2 z2)))
      (.both (.call (slot j) y2) (.call (slot k) z2))))
  | .either a b => .either a.body b.body

/-- Emitting an empty prefix passes a result through unchanged.
A fault with no prior input uses the empty drain as its premise. -/
def rules : Layer -> Rule
  | .drain => .either (.base false) (.either (.base true) (.next false .drain))
  | .reads => .either (.base false) (.either (.next true .drain)
      (.either (.next false .drain) (.join .drain .reads)))
  | .input => .either (.next false .reads) (.either (.next true .drain) (.next true .reads))
  | .inputs => .either (.base false) (.either (.next false .input) (.join .input .inputs))
  | .session => .either (.next true .drain) (.next false .inputs)

def equation (l : Layer) : Higher.Body slots [dataTy] :=
  .both (.test (kindId l) x) (rules l).body

def block : Block slots :=
  .cons (equation .drain) (.cons (equation .reads) (.cons (equation .input)
    (.cons (equation .inputs) (.cons (equation .session) .nil))))

theorem get (l : Layer) : block.get (slot l) = equation l := by cases l <;> rfl

def query {V : List Ty} (l : Layer) (t : Code V) : Higher.Formula V :=
  .fix .least block (slot l) t

abbrev Predicate := Higher.Formula [dataTy]

/-- The closure premises refer only to one step and the supplied
invariant. There is no reference to the recursive block here. -/
def conditions (I : Predicate) : Predicate :=
  .conj (.imp (.rel 0 x) I)
  (.conj (.imp (.rel 1 x) I)
  (.conj (.imp (.ex dataTy (.conj (.rel 2 (pair x1 y1)) (instanceAt I y1))) I)
  (.conj (.imp (.ex dataTy (.conj (.rel 3 (pair x1 y1)) (instanceAt I y1))) I)
         (.imp (.ex dataTy (.ex dataTy (.conj (.rel 4 (pair x2 (pair y2 z2)))
            (.conj (instanceAt I y2) (instanceAt I z2))))) I))))

def laws (I : Predicate) : Higher.Formula [] := .all dataTy (conditions I)

def invariants (I : Predicate) : Invariants slots :=
  .cons I (.cons I (.cons I (.cons I (.cons I .nil))))

theorem invariantAt (I : Predicate) (l : Layer) :
    family (invariants I) dataTy (slot l) = I := by cases l <;> rfl

private theorem consequence (I : Predicate) (r : Rule) {H : Higher.Context [dataTy]}
    (cases : Higher.Derives .free H (conditions I))
    (h : Higher.Derives .free H (r.body.fill (family (invariants I)))) :
    Higher.Derives .free H I := by
  induction r generalizing H with
  | base b =>
    cases b
    . exact .applyImp _ _ (.first _ _ cases) h
    . exact .applyImp _ _ (.first _ _ (.second _ _ cases)) h
  | next b l =>
    simp only [Rule.body, Higher.Body.fill, invariantAt] at h
    have rest := Higher.Derives.second _ _ (.second _ _ cases)
    cases b
    . exact .applyImp _ _ (.first _ _ rest) h
    . exact .applyImp _ _ (.first _ _ (.second _ _ rest)) h
  | join j k =>
    simp only [Rule.body, Higher.Body.fill, invariantAt] at h
    exact .applyImp _ _ (.second _ _ (.second _ _ (.second _ _ (.second _ _ cases)))) h
  | either a b l r =>
    refine .casesOnSum _ _ _ h (l ?_ (.hyp _ (.head _))) (r ?_ (.hyp _ (.head _)))
    all_goals exact Inclusion.transport cases (fun m => .tail _ m)

private theorem component (I : Predicate) (l : Layer) :
    Higher.Derives .free [laws I] (.all dataTy
      (.imp ((equation l).fill (family (invariants I))) I)) := by
  refine .allI _ _ (.introImp _ _ ?_)
  refine consequence I (rules l) ?_ (.second _ _ (.hyp _ (.head _)))
  have h : Higher.Derives .free (raise dataTy [laws I]) (Higher.Formula.up dataTy (laws I)) :=
    .hyp _ (.head _)
  have closed : Higher.Formula.up dataTy (laws I) = Higher.Formula.closed (laws I) := by
    unfold Higher.Formula.up Higher.Formula.closed
    congr 1
    funext _ i; cases i
  rw [closed] at h
  have app := Higher.Derives.allE dataTy ((conditions I).sub (Higher.Subst.lift dataTy
    Higher.Subst.empty)) x h
  rw [open_closed] at app
  have id : instanceAt (conditions I) x = conditions I := by
    unfold instanceAt
    have same : Higher.Subst.push x Higher.Subst.empty = Assignment.identity [dataTy] := by
      funext _ i
      cases i with
      | head => rfl
      | tail _ j => cases j
    rw [same, Higher.Formula.sub_id]
  rw [id] at app
  exact Inclusion.transport app (fun m => .tail _ m)

def conclusion (I : Predicate) (l : Layer) : Higher.Formula [] :=
  .all dataTy (.imp (query l x) I)

/-- A closed proof in higher-order R for every unary formula I.
The induction premises cover all five slots, even for one conclusion. -/
theorem inductionProof (I : Predicate) (l : Layer) :
    Higher.Derives .free [] (.imp (laws I) (conclusion I l)) := by
  apply Higher.Derives.introImp
  have steps : Higher.Derives .free [laws I]
      (entails (equations block (family (invariants I))) (family (invariants I))) :=
    .pair _ _ (component I .drain) (.pair _ _ (component I .reads)
      (.pair _ _ (component I .input) (.pair _ _ (component I .inputs)
        (.pair _ _ (component I .session) (.introImp _ _ (.hyp _ (.head _)))))))
  have principle : Higher.Derives .free [laws I] (Principle.induction block (invariants I)).law :=
    Inclusion.transport (Higher.Derives.law _) (fun m => nomatch m)
  have total : Higher.Derives .free [laws I]
      (Higher.Formula.closed (entails (point .least block) (family (invariants I)))) := by
    rw [closed_id]; exact .applyImp _ _ principle steps
  have part := total.component (A := point .least block) (B := family (invariants I)) (slot l)
  rw [closed_id, invariantAt] at part
  exact part

end Gnosis.Verifier.Stream.Copy.Protocol
