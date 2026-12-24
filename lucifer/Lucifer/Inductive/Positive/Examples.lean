import Lucifer.Inductive.Positive.Semantics

namespace Lucifer.Positive
open FirstOrder (FOModel Ty Environment interp extendEnvironment)
open Formula

/-- The usual nil and cons signature. Both declared predicates use the
    same constructors but can impose different element requirements. -/
abbrev lists {G s} (P Q : FirstOrder.Formula (s :: G)) : Declaration G where
  constructors := [.mk [] 0 0, .mk [s] 1 2]
  baseConstructor := .intro (0 : Fin 2) rfl
  predicates := 2
  observe := Fin.cases (fun i => nomatch i)
    (Fin.cases (Fin.cases P (Fin.cases Q Fin.elim0)) (fun z => Fin.elim0 z))
  clause := Fin.cases (fun _ => .one)
    (Fin.cases (fun i => .tensor (.observe i) (.recur (0 : Fin 1) i)) (fun z => nomatch z))

def fromList {G s} {M : FOModel} (P Q : FirstOrder.Formula (s :: G)) :
    List (M.base.Carrier s) -> Data (lists P Q).constructors M.base
  | [] => .node (0 : Fin 2) (fun i => nomatch i) (fun i => nomatch i)
  | x :: xs => .node (1 : Fin 2) (extendEnvironment s x (context := []) (fun i => nomatch i))
      (fun _ => fromList P Q xs)

theorem listOfValue {G s} (M : FOModel) (env : Environment M.base G)
    (P Q : FirstOrder.Formula (s :: G)) (xs : List (M.base.Carrier s)) :
    (value (lists P Q) M env (fromList P Q xs) 0).val =
      FirstOrder.Lists.listResource M.resources (fun x => interp M P (extendEnvironment s x env)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change M.resources.pcm.star _ (value (lists P Q) M env (fromList P Q xs) 0).val = _
    rw [ih]
    rfl

/-- A leaf owns its observed label. A fork owns the resources of both
    subtrees, separated by tensor. -/
abbrev trees {G s} (P Q : FirstOrder.Formula (s :: G)) : Declaration G where
  constructors := [.mk [s] 0 2, .mk [] 2 0]
  baseConstructor := .intro (0 : Fin 2) rfl
  predicates := 2
  observe := Fin.cases (Fin.cases P (Fin.cases Q Fin.elim0))
    (Fin.cases (fun i => nomatch i) (fun z => Fin.elim0 z))
  clause := Fin.cases (fun i => .observe i)
    (Fin.cases (fun i => .tensor (.recur (0 : Fin 2) i) (.recur (1 : Fin 2) i)) (fun z => nomatch z))

-- Two arrows and two inputs suffice to transform a tensor. Each is used once.
private theorem tensorMap {m} (P Q R T : Formula) :
    Lucifer.Derives m [P -o Q, R -o T] ((P ** R) -o (Q ** T)) := by
  apply Derives.lolliR
  apply Derives.tensorL
  have app (A B : Formula) : Lucifer.Derives m [A -o B, A] B := .lolliL (G := [A]) (D := []) .id .id
  apply Derives.exchange _ (Derives.tensorR (app P Q) (app R T))
  exact (.swap _ _ _ : List.Perm _ _).trans
    ((@List.perm_middle Formula R [P -o Q, R -o T] []).cons P)

theorem treeMap {G s m} (P Q : FirstOrder.Formula (s :: G))
    (f : FirstOrder.Derives m [] (.lolli P Q)) :
    Derivation (trees P Q) m [.atom 0] (.atom 1) := by
  let I := (.atom 0 -o .atom 1)
  let F : Fin 2 -> Formula := Fin.cases I (fun _ => .one)
  apply Derivation.inductionData (d := trees P Q) I F
  . intro k
    change Fin 2 at k
    cases k using Fin.cases with
    | zero => exact f
    | succ j => cases j using Fin.cases with
                | zero => exact .oneR
                | succ z => exact Fin.elim0 z
  . intro k
    change Fin 2 at k
    cases k using Fin.cases with
    | zero => exact .id
    | succ j => cases j using Fin.cases with
                | zero => exact .oneL (tensorMap _ _ _ _)
                | succ z => exact Fin.elim0 z
  . exact .lolliL (G := [_]) (D := []) .id .id

theorem listMap {G s m} (P Q : FirstOrder.Formula (s :: G))
    (f : FirstOrder.Derives m [] (.lolli P Q)) :
    Derivation (lists P Q) m [.atom 0] (.atom 1) := by
  let I := (.atom 0 -o .atom 1)
  apply Derivation.inductionData (d := lists P Q) I (Fin.cases .one (fun _ => I))
  . intro k
    change Fin 2 at k
    cases k using Fin.cases with
    | zero => exact .oneR
    | succ j => cases j using Fin.cases with
                | zero => exact f
                | succ z => exact Fin.elim0 z
  . intro k
    change Fin 2 at k
    cases k using Fin.cases with
    | zero => exact .oneL (.lolliR .id)
    | succ j => cases j using Fin.cases with
                | zero => exact tensorMap _ _ _ _
                | succ z => exact Fin.elim0 z
  . exact .lolliL (G := [_]) (D := []) .id .id

/-- Two mutually recursive predicates with no element observations.
    The nil clauses distinguish even and odd, and cons swaps the slots. -/
abbrev parity (G : List Ty) (s : Ty) : Declaration G where
  constructors := [.mk [] 0 0, .mk [s] 1 0]
  baseConstructor := .intro (0 : Fin 2) rfl
  predicates := 2
  observe := Fin.cases (fun i => nomatch i)
    (Fin.cases (fun i => nomatch i) (fun z => Fin.elim0 z))
  clause := Fin.cases (Fin.cases .one (fun _ => .zero))
    (Fin.cases (Fin.cases (.recur (0 : Fin 1) 1) (fun _ => .recur (0 : Fin 1) 0))
      (fun z => Fin.elim0 z))

theorem evenOrOdd (G : List Ty) (s : Ty) :
    Derivation (parity G s) .free [] (.plus (.atom 0) (.atom 1)) := by
  apply Derivation.inductionData (d := parity G s) (.plus (.atom 0) (.atom 1)) (fun _ => .one)
  . intro k; exact .oneR
  . intro k
    change Fin 2 at k
    cases k using Fin.cases with
    | zero => exact .plusR1 .id
    | succ j => cases j using Fin.cases with
                | zero => exact .oneL (.plusL (.plusR2 .id) (.plusR1 .id))
                | succ z => exact Fin.elim0 z
  . exact .id

end Lucifer.Positive
