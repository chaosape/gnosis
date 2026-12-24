import Lucifer.FirstOrder.Certificate.Raw

namespace Lucifer.FirstOrder.Certificate.Raw

private theorem finFunctionHEq {n m : Nat} {B : Type} (h : n = m)
    (f : Fin n -> B) (g : Fin m -> B)
    (point : forall i j, i.val = j.val -> f i = g j) : HEq f g := by
  subst m
  apply heq_of_eq
  funext i
  exact point i i rfl

private theorem functionSymbolRoundTrip (f : FunctionSymbol) :
    (Function.mk (List.ofFn f.domain) f.result).symbol = f := by
  cases f with
  | mk n domain result =>
    simp only [Function.symbol]
    congr
    . exact List.length_ofFn
    . apply finFunctionHEq List.length_ofFn
      intro i j h
      simp only [List.getElem_ofFn]
      exact congrArg domain (Fin.ext h)

private theorem argumentsOfFn {G} (ds : List Ty)
    (ts : (i : Fin ds.length) -> FirstOrder.Term G ds[i.val]) :
    decodeArguments ds (List.ofFn (fun i => Sigma.mk ds[i.val] (ts i))) = some ts := by
  induction ds with
  | nil =>
    simp only [List.ofFn_zero, decodeArguments]
    congr 1
    funext i
    nomatch i
  | cons d ds ih =>
    rw [List.ofFn_succ]
    simp [decodeArguments, ih]
    funext i
    cases i using Fin.cases <;> rfl

private theorem mapMOfFn {a b : Type} {n} (f : a -> Option b)
    (xs : Fin n -> a) (ys : Fin n -> b) (h : forall i, f (xs i) = some (ys i)) :
    (List.ofFn xs).mapM f = some (List.ofFn ys) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.mapM_cons, h 0,
      ih (fun i => xs i.succ) (fun i => ys i.succ) (fun i => h i.succ)]
    rfl

/-- Encoding typed terms and inferring their types recovers both the sort and
    the term. This includes extensional reconstruction of argument tuples. -/
theorem Term.inferEncode {G s} (t : FirstOrder.Term G s) :
    (Term.encode t).infer G = some (.mk s t) := by
  induction t with
  | var i typed =>
    cases typed
    simp only [Term.encode, Term.infer, dite_eq_left i.isLt]
    rfl
  | apply f args ih =>
    have repr : Exists fun raw : Function => raw.symbol = f :=
      .intro (.mk (List.ofFn f.domain) f.result) (functionSymbolRoundTrip f)
    cases repr with
    | intro raw eq =>
      cases eq
      change (i : Fin raw.domain.length) -> FirstOrder.Term G raw.domain[i.val] at args
      change forall i, (Term.encode (args i)).infer G = some (.mk raw.domain[i.val] (args i)) at ih
      simp only [Term.encode, Function.symbol, List.ofFn_getElem, Term.infer]
      rw [mapMOfFn (Term.infer G) _ _ ih]
      change (do
        let decoded <- decodeArguments raw.domain (List.ofFn (fun i => Sigma.mk raw.domain[i.val] (args i)))
        pure (Sigma.mk raw.result (FirstOrder.Term.apply raw.symbol decoded))) = _
      rw [argumentsOfFn]
      rfl

theorem Term.decodeEncode {G s} (t : FirstOrder.Term G s) :
    (Term.encode t).decode G s = some t := by
  simp [Term.decode, Term.inferEncode]

private theorem predicateSymbolRoundTrip (p : PredicateSymbol) :
    (PredicateSymbol.mk (List.ofFn p.domain).length
      (fun i => (List.ofFn p.domain)[i.val])) = p := by
  cases p with
  | mk n domain =>
    congr
    . exact List.length_ofFn
    . apply finFunctionHEq List.length_ofFn
      intro i j h
      simp only [List.getElem_ofFn]
      exact congrArg domain (Fin.ext h)

/-- Formula reconstruction preserves the variable context across every binder. -/
theorem Formula.decodeEncode {G} (a : FirstOrder.Formula G) :
    (Formula.encode a).decode G = some a := by
  induction a with
  | @atom G p args =>
    have repr : Exists fun ds : List Ty =>
        PredicateSymbol.mk ds.length (fun i => ds[i.val]) = p :=
      .intro (List.ofFn p.domain) (predicateSymbolRoundTrip p)
    cases repr with
    | intro ds eq =>
      cases eq
      simp only [Formula.encode, Formula.decode, List.ofFn_getElem]
      rw [mapMOfFn (Term.infer G) _ _ (fun i => Term.inferEncode (args i))]
      change (do
        let decoded <- decodeArguments ds (List.ofFn (fun i => Sigma.mk ds[i.val] (args i)))
        pure (FirstOrder.Formula.atom (.mk ds.length (fun i => ds[i.val])) decoded)) = _
      rw [argumentsOfFn]
      rfl
  | one => rfl
  | top => rfl
  | zero => rfl
  | tensor a b ih jh => simp [Formula.encode, Formula.decode, ih, jh]
  | lolli a b ih jh => simp [Formula.encode, Formula.decode, ih, jh]
  | conj a b ih jh => simp [Formula.encode, Formula.decode, ih, jh]
  | plus a b ih jh => simp [Formula.encode, Formula.decode, ih, jh]
  | bang a ih => simp [Formula.encode, Formula.decode, ih]
  | all s a ih => simp [Formula.encode, Formula.decode, ih]
  | ex s a ih => simp [Formula.encode, Formula.decode, ih]

private theorem mapMRoundTrip {a b : Type} (encode : a -> b) (decode : b -> Option a)
    (inverse : forall x, decode (encode x) = some x) (xs : List a) :
    (xs.map encode).mapM decode = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [inverse, ih]

theorem contextRoundTrip {H} (G : FirstOrder.Context H) :
    decodeContext H (G.map Formula.encode) = some G :=
  mapMRoundTrip Formula.encode (Formula.decode H) Formula.decodeEncode G

theorem Sequent.decodeEncode (s : Certificate.Sequent) :
    (Sequent.encode s).decode = some s := by
  cases s
  simp [Sequent.encode, Sequent.decode, contextRoundTrip, Formula.decodeEncode]

theorem Rule.decodeEncode {H} (r : Certificate.Rule H) :
    (Rule.encode r).decode H = some r := by
  cases r <;> simp [Rule.encode, Rule.decode, contextRoundTrip, Formula.decodeEncode, Term.decodeEncode]

/-- The raw data boundary preserves arbitrary trees, including invalid proofs;
    proof acceptance is a separate check after typing. -/
theorem Tree.decodeEncode (t : Certificate.Tree) :
    (Tree.encode t).decode = some t := by
  induction t using Certificate.Tree.rec
    (motive_2 := fun cs => (cs.map Tree.encode).mapM Tree.decode = some cs) with
  | @node H r cs ih => simp [Tree.encode, Tree.decode, Rule.decodeEncode, ih]
  | nil => rfl
  | cons c cs ih jh => simp [ih, jh]

theorem Entry.decodeEncode (e : Certificate.Entry) :
    (Entry.encode e).decode = some e := by
  cases e
  simp [Entry.encode, Entry.decode, Rule.decodeEncode]

theorem entriesRoundTrip (es : List Certificate.Entry) :
    (es.map Entry.encode).mapM Entry.decode = some es :=
  mapMRoundTrip Entry.encode Entry.decode Entry.decodeEncode es

end Lucifer.FirstOrder.Certificate.Raw
