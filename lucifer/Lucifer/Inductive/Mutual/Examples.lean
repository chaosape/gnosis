import Lucifer.Inductive.Mutual.Semantics
import Lucifer.Semantics.Budget

namespace Lucifer.Mutual
open Positive (Declaration)
open FirstOrder (Ty FOModel)
open Formula

private def three {T : Type} (first second third : T) : Fin 3 -> T :=
  Fin.cases first (Fin.cases second (Fin.cases third Fin.elim0))

/-- Forest.nil, Tree.node(label, forest), Forest.cons(tree, forest).
    Predicates 0 and 1 recognize tree and forest by following typed children.
    Predicate 2 owns one label resource per tree node. -/
abbrev treeClauses {G s} (P : FirstOrder.Formula (s :: G)) : Declaration G where
  constructors := [.mk [] 0 0, .mk [s] 1 1, .mk [] 2 0]
  baseConstructor := .intro (0 : Fin 3) rfl
  predicates := 3
  observe := Fin.cases (fun i => nomatch i)
    (Fin.cases (fun _ => P) (Fin.cases (fun i => nomatch i) (fun z => nomatch z)))
  clause := Fin.cases (three .zero .one .one)
    (Fin.cases (three (.recur (0 : Fin 1) 1) .zero
        (.tensor (.observe (0 : Fin 1)) (.recur (0 : Fin 1) 2)))
      (Fin.cases (three .zero
          (.tensor (.recur (0 : Fin 2) 0) (.recur (1 : Fin 2) 1))
          (.tensor (.recur (0 : Fin 2) 2) (.recur (1 : Fin 2) 2)))
        (fun z => nomatch z)))

abbrev treeForest {G s} (P : FirstOrder.Formula (s :: G)) : Family (treeClauses P) where
  sorts := 2
  result := Fin.cases 1 (Fin.cases 0 (Fin.cases 1 Fin.elim0))
  child := Fin.cases (fun j => nomatch j)
    (Fin.cases (fun _ => 1) (Fin.cases (Fin.cases 0 (fun _ => 1)) (fun z => nomatch z)))

/-- This simultaneous induction needs a different invariant at each sort.
    The cons step uses one of each in separate tensor branches. -/
theorem treeForestTags {G s m} (P : FirstOrder.Formula (s :: G)) (i : Fin 2) :
    Derivation (treeForest P) m i [] (.atom i.val) := by
  apply Derivation.inductionFamily (fun j => .atom j.val) (fun _ => .one)
  . intro _
    exact .oneR
  . intro k
    change Fin 3 at k
    cases k using Fin.cases with
    | zero => exact .id
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .oneL .id
      | succ l =>
        cases l using Fin.cases with
        | zero => exact .oneL (.tensorR (G := [_]) (D := [_]) .id .id)
        | succ z => exact Fin.elim0 z
  . exact .id

def tokenModel : FOModel where
  resources := Budget.model 0
  base := {Carrier := fun _ => Unit, function := fun _ _ => ()}
  predicate := fun _ _ => (Budget.model 0).pcm.val 1
  predicateStable := fun _ _ => (Budget.model 0).extend

/-- A finite constructor shape witnesses that its sort is inhabited. In the
    unit structure every ordinary field has a value, for every field sort. -/
theorem consistency {G} {d : Declaration G} {f : Family d} {i}
    (shape : Data f tokenModel.base i) : Not (Derivation f .full i [] .zero) := by
  intro p
  exact soundness p tokenModel (fun _ => ()) shape (0, 0) rfl

def label : FirstOrder.Formula [0] :=
  .atom {arity := 0, domain := Fin.elim0} (fun i => nomatch i)

def emptyForest : Data (treeForest label) tokenModel.base 1 :=
  .node (f := treeForest label) (M := tokenModel.base) (0 : Fin 3) (fun i => nomatch i) (fun j => nomatch j)

def leaf : Data (treeForest label) tokenModel.base 0 :=
  .node (f := treeForest label) (M := tokenModel.base) (1 : Fin 3) (fun _ => ()) (fun _ => emptyForest)

theorem noTreeDuplication :
    Not (Derivation (treeForest label) .full 0 [.atom 2] (.tensor (.atom 2) (.atom 2))) := by
  intro p
  let L := Positive.model (treeClauses label) tokenModel Fin.elim0 leaf.erase
  have v : L.Valid [.atom 2] (.tensor (.atom 2) (.atom 2)) := soundness p _ _ _
  change L.le (L.context [.atom 2]) _ at v
  rw [L.singleton] at v
  have weight {x : Budget.Stock} (h : (L.val 2).val x) : x.2 = 1 := by
    let .intro a (.intro b (.intro j (.intro ha hb))) := h
    change a.2 = 1 at ha
    change b.2 = 0 at hb
    change x = Budget.add a b at j
    rw [j]
    change a.2 + b.2 = 1
    rw [ha, hb]
  have paid : (L.val 2).val (0,1) := (Budget.model 0).pcm.starIntro
    (x := (0,1)) (y := (0,0)) rfl rfl rfl
  let .intro a (.intro b (.intro j (.intro ha hb))) := v _ paid
  have sum := congrArg Prod.snd j
  change 1 = a.2 + b.2 at sum
  rw [weight ha, weight hb] at sum
  contradiction

end Lucifer.Mutual
