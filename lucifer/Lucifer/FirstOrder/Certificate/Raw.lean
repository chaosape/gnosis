import Lucifer.FirstOrder.Certificate.References

namespace Lucifer.FirstOrder.Certificate.Raw

/-- Raw input carries finite lists rather than dependent argument functions.
    The decoder checks all typing constraints before constructing typed terms. -/
structure Function where
  domain : List Ty
  result : Ty
  deriving Repr

def Function.symbol (f : Function) : FunctionSymbol :=
  .mk f.domain.length (fun i => f.domain[i.val]) f.result

inductive Term where
  | var (index : Nat)
  | app (function : Function) (arguments : List Term)
  deriving Repr

def decodeArguments {G} : (ds : List Ty) -> List (Sigma (FirstOrder.Term G)) ->
    Option ((i : Fin ds.length) -> FirstOrder.Term G ds[i.val])
  | [], [] => some (fun i => nomatch i)
  | d :: ds, .mk s t :: ts => do
    if h : s = d then
      let tail <- decodeArguments ds ts
      pure (Fin.cases (h.rec t) tail)
    else none
  | _, _ => none

def Term.infer (G : List Ty) : Term -> Option (Sigma (FirstOrder.Term G))
  | .var i =>
    if h : i < G.length then some (.mk G[i] (.var (.mk i h) rfl)) else none
  | .app f ts => do
    let terms <- ts.mapM (fun t => t.infer G)
    let args <- decodeArguments f.domain terms
    pure (.mk f.result (.apply f.symbol args))

def Term.decode (G : List Ty) (s : Ty) (t : Term) : Option (FirstOrder.Term G s) := do
  let .mk sort term <- t.infer G
  if h : sort = s then pure (h.rec term) else none

def Term.encode {G s} : FirstOrder.Term G s -> Term
  | .var i _ => .var i.val
  | .apply f args => .app (.mk (List.ofFn f.domain) f.result)
      (List.ofFn (fun i => Term.encode (args i)))

inductive Formula where
  | atom (domain : List Ty) (arguments : List Term)
  | one
  | tensor (left right : Formula)
  | lolli (domain codomain : Formula)
  | conj (left right : Formula)
  | plus (left right : Formula)
  | top
  | zero
  | bang (body : Formula)
  | all (sort : Ty) (body : Formula)
  | ex (sort : Ty) (body : Formula)
  deriving Repr

def Formula.decode (G : List Ty) : Formula -> Option (FirstOrder.Formula G)
  | .atom ds ts => do
    let terms <- ts.mapM (fun t => t.infer G)
    let args <- decodeArguments ds terms
    pure (.atom (.mk ds.length (fun i => ds[i.val])) args)
  | .one => some .one
  | .tensor a b => return .tensor (<- a.decode G) (<- b.decode G)
  | .lolli a b => return .lolli (<- a.decode G) (<- b.decode G)
  | .conj a b => return .conj (<- a.decode G) (<- b.decode G)
  | .plus a b => return .plus (<- a.decode G) (<- b.decode G)
  | .top => some .top
  | .zero => some .zero
  | .bang a => return .bang (<- a.decode G)
  | .all s a => return .all s (<- a.decode (s :: G))
  | .ex s a => return .ex s (<- a.decode (s :: G))

def Formula.encode {G} : FirstOrder.Formula G -> Formula
  | .atom p args => .atom (List.ofFn p.domain) (List.ofFn (fun i => Term.encode (args i)))
  | .one => .one
  | .tensor a b => .tensor (Formula.encode a) (Formula.encode b)
  | .lolli a b => .lolli (Formula.encode a) (Formula.encode b)
  | .conj a b => .conj (Formula.encode a) (Formula.encode b)
  | .plus a b => .plus (Formula.encode a) (Formula.encode b)
  | .top => .top
  | .zero => .zero
  | .bang a => .bang (Formula.encode a)
  | .all s a => .all s (Formula.encode a)
  | .ex s a => .ex s (Formula.encode a)

abbrev Context := List Formula

def decodeContext (H : List Ty) (G : Context) : Option (FirstOrder.Context H) :=
  G.mapM (fun a => a.decode H)

structure Sequent where
  variables : List Ty
  assumptions : Context
  conclusion : Formula
  deriving Repr

def Sequent.decode (s : Sequent) : Option Certificate.Sequent := do
  pure (.mk s.variables (<- decodeContext s.variables s.assumptions) (<- s.conclusion.decode s.variables))

def Sequent.encode (s : Certificate.Sequent) : Sequent :=
  .mk s.variables (s.assumptions.map Formula.encode) (Formula.encode s.conclusion)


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
  | allR (G : Context) (s : Ty) (A : Formula)
  | allL (G : Context) (s : Ty) (A : Formula) (t : Term) (C : Formula)
  | exR (G : Context) (s : Ty) (A : Formula) (t : Term)
  | exL (G : Context) (s : Ty) (A C : Formula)
  | cut (G D : Context) (A C : Formula)
  deriving Repr

def Rule.decode (H : List Ty) : Rule -> Option (Certificate.Rule H)
  | .identity A => return .identity (<- A.decode H)
  | .exchange G D C => return .exchange (<- decodeContext H G) (<- decodeContext H D) (<- C.decode H)
  | .oneR => some .oneR
  | .oneL G C => return .oneL (<- decodeContext H G) (<- C.decode H)
  | .tensorR G D A B => return .tensorR (<- decodeContext H G) (<- decodeContext H D) (<- A.decode H) (<- B.decode H)
  | .tensorL G A B C => return .tensorL (<- decodeContext H G) (<- A.decode H) (<- B.decode H) (<- C.decode H)
  | .lolliR G A B => return .lolliR (<- decodeContext H G) (<- A.decode H) (<- B.decode H)
  | .lolliL G D A B C => return .lolliL (<- decodeContext H G) (<- decodeContext H D) (<- A.decode H) (<- B.decode H) (<- C.decode H)
  | .withR G A B => return .withR (<- decodeContext H G) (<- A.decode H) (<- B.decode H)
  | .withL1 G A B C => return .withL1 (<- decodeContext H G) (<- A.decode H) (<- B.decode H) (<- C.decode H)
  | .withL2 G A B C => return .withL2 (<- decodeContext H G) (<- A.decode H) (<- B.decode H) (<- C.decode H)
  | .plusR1 G A B => return .plusR1 (<- decodeContext H G) (<- A.decode H) (<- B.decode H)
  | .plusR2 G A B => return .plusR2 (<- decodeContext H G) (<- A.decode H) (<- B.decode H)
  | .plusL G A B C => return .plusL (<- decodeContext H G) (<- A.decode H) (<- B.decode H) (<- C.decode H)
  | .topR G => return .topR (<- decodeContext H G)
  | .zeroL G C => return .zeroL (<- decodeContext H G) (<- C.decode H)
  | .promote G A => return .promote (<- decodeContext H G) (<- A.decode H)
  | .derelict G A C => return .derelict (<- decodeContext H G) (<- A.decode H) (<- C.decode H)
  | .weaken G A C => return .weaken (<- decodeContext H G) (<- A.decode H) (<- C.decode H)
  | .contract G A C => return .contract (<- decodeContext H G) (<- A.decode H) (<- C.decode H)
  | .allR G s A => return .allR (<- decodeContext H G) s (<- A.decode (s :: H))
  | .allL G s A t C => return .allL (<- decodeContext H G) s (<- A.decode (s :: H)) (<- t.decode H s) (<- C.decode H)
  | .exR G s A t => return .exR (<- decodeContext H G) s (<- A.decode (s :: H)) (<- t.decode H s)
  | .exL G s A C => return .exL (<- decodeContext H G) s (<- A.decode (s :: H)) (<- C.decode H)
  | .cut G D A C => return .cut (<- decodeContext H G) (<- decodeContext H D) (<- A.decode H) (<- C.decode H)

def Rule.encode {H} : Certificate.Rule H -> Rule
  | .identity A => .identity (Formula.encode A)
  | .exchange G D C => .exchange (G.map Formula.encode) (D.map Formula.encode) (Formula.encode C)
  | .oneR => .oneR
  | .oneL G C => .oneL (G.map Formula.encode) (Formula.encode C)
  | .tensorR G D A B => .tensorR (G.map Formula.encode) (D.map Formula.encode) (Formula.encode A) (Formula.encode B)
  | .tensorL G A B C => .tensorL (G.map Formula.encode) (Formula.encode A) (Formula.encode B) (Formula.encode C)
  | .lolliR G A B => .lolliR (G.map Formula.encode) (Formula.encode A) (Formula.encode B)
  | .lolliL G D A B C => .lolliL (G.map Formula.encode) (D.map Formula.encode) (Formula.encode A) (Formula.encode B) (Formula.encode C)
  | .withR G A B => .withR (G.map Formula.encode) (Formula.encode A) (Formula.encode B)
  | .withL1 G A B C => .withL1 (G.map Formula.encode) (Formula.encode A) (Formula.encode B) (Formula.encode C)
  | .withL2 G A B C => .withL2 (G.map Formula.encode) (Formula.encode A) (Formula.encode B) (Formula.encode C)
  | .plusR1 G A B => .plusR1 (G.map Formula.encode) (Formula.encode A) (Formula.encode B)
  | .plusR2 G A B => .plusR2 (G.map Formula.encode) (Formula.encode A) (Formula.encode B)
  | .plusL G A B C => .plusL (G.map Formula.encode) (Formula.encode A) (Formula.encode B) (Formula.encode C)
  | .topR G => .topR (G.map Formula.encode)
  | .zeroL G C => .zeroL (G.map Formula.encode) (Formula.encode C)
  | .promote G A => .promote (G.map Formula.encode) (Formula.encode A)
  | .derelict G A C => .derelict (G.map Formula.encode) (Formula.encode A) (Formula.encode C)
  | .weaken G A C => .weaken (G.map Formula.encode) (Formula.encode A) (Formula.encode C)
  | .contract G A C => .contract (G.map Formula.encode) (Formula.encode A) (Formula.encode C)
  | .allR G s A => .allR (G.map Formula.encode) s (Formula.encode A)
  | .allL G s A t C => .allL (G.map Formula.encode) s (Formula.encode A) (Term.encode t) (Formula.encode C)
  | .exR G s A t => .exR (G.map Formula.encode) s (Formula.encode A) (Term.encode t)
  | .exL G s A C => .exL (G.map Formula.encode) s (Formula.encode A) (Formula.encode C)
  | .cut G D A C => .cut (G.map Formula.encode) (D.map Formula.encode) (Formula.encode A) (Formula.encode C)

inductive Tree where
  | node (variables : List Ty) (rule : Rule) (children : List Tree)
  deriving Repr

def Tree.decode : Tree -> Option Certificate.Tree
  | .node H r cs => return .node (<- r.decode H) (<- cs.mapM Tree.decode)

def Tree.encode : Certificate.Tree -> Tree
  | @Certificate.Tree.node H r cs => .node H (Rule.encode r) (cs.map Tree.encode)

structure Entry where
  variables : List Ty
  rule : Rule
  premises : List Nat
  deriving Repr

def Entry.decode (e : Entry) : Option Certificate.Entry :=
  return .mk e.variables (<- e.rule.decode e.variables) e.premises

def Entry.encode (e : Certificate.Entry) : Entry :=
  .mk e.variables (Rule.encode e.rule) e.premises

end Lucifer.FirstOrder.Certificate.Raw
