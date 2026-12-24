import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Structural

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

def product (x y : Predicate h) : Predicate h := fun k m g =>
  exists d e, g = d ++ e /\ x k m d /\ y k m e

def union (x y : Predicate h) : Predicate h := fun k m g => x k m g \/ y k m g
def meet (x y : Predicate h) : Predicate h := fun k m g => x k m g /\ y k m g
def reusable (x : Predicate h) : Predicate h := fun k m g => Reusable g /\ x k m g

def arrow (x y : Predicate h) : Predicate h := fun k m g =>
  forall {R J} (l : History S N R J) (n : Action k l) d,
    x l (m.compose n) d -> y l (m.compose n) (d ++ n.context g)

theorem productNatural {x y : Predicate h} (nx : Natural x) (ny : Natural y) : Natural (product x y) := by
  intro Q R H J k l m n g member
  let .intro d (.intro e (.intro eq (.intro hd he))) := member
  subst g
  exact .intro (n.context d) (.intro (n.context e) (.intro (n.contextAppend d e) (.intro (nx m n d hd) (ny m n e he))))

theorem unionNatural {x y : Predicate h} (nx : Natural x) (ny : Natural y) : Natural (union x y) :=
  fun m n g member => member.elim (fun hx => .inl (nx m n g hx)) (fun hy => .inr (ny m n g hy))

theorem meetNatural {x y : Predicate h} (nx : Natural x) (ny : Natural y) : Natural (meet x y) :=
  fun m n g member => .intro (nx m n g member.1) (ny m n g member.2)

theorem meetClosed {x y : Predicate h} (cx : Closed x) (cy : Closed y) : Closed (meet x y) :=
  fun k m g member => .intro (cx k m g (closeMono (fun _ _ _ => And.left) k m g member))
    (cy k m g (closeMono (fun _ _ _ => And.right) k m g member))

theorem reusableNatural {x : Predicate h} (nx : Natural x) : Natural (reusable x) :=
  fun m n g member => .intro (n.reusable member.1) (nx m n g member.2)

theorem arrowNatural (x y : Predicate h) : Natural (arrow x y) := by
  intro Q R H J k l m n g member T L v u d hd
  rw [Action.contextComposition, Action.associative] at *
  exact member v (n.compose u) d hd

theorem arrowHere {x y : Predicate h} {Q H} {k : History S N Q H} {m : Action h k} {g d}
    (member : arrow x y k m g) (hd : x k m d) : y k m (d ++ g) := by
  have result := member k (Action.identity k) d
  simp only [Action.rightIdentity, Action.contextIdentity] at result
  exact result hd

def Saturated.tensor (x y : Saturated h) : Saturated h := Saturated.closure (product x.predicate y.predicate)
def Saturated.plus (x y : Saturated h) : Saturated h := Saturated.closure (union x.predicate y.predicate)
def Saturated.bang (x : Saturated h) : Saturated h := Saturated.closure (reusable x.predicate)
def Saturated.lolli (x y : Saturated h) : Saturated h := Saturated.closure (arrow x.predicate y.predicate)
def Saturated.conj (x y : Saturated h) : Saturated h := .mk (meet x.predicate y.predicate)
  (meetNatural x.natural y.natural) (meetClosed x.closed y.closed)

namespace Represents
variable {a b : Formula S N P G} {x y : Saturated h}

theorem tensor (hx : Represents a x) (hy : Represents b y) : Represents (.tensor a b) (x.tensor y) where
  identity := by
    intro Q H k m R J l n d c test
    have result := test.here (.intro [(m.compose n).apply a] (.intro [(m.compose n).apply b]
      (.intro rfl (.intro (hx.identity l _) (hy.identity l _)))))
    have proof := Derives.tensorL (Gamma := d) result
    simpa only [Action.context, List.map_cons, List.map_nil, Action.applyComposition,
      Action.applyTensor, List.singleton_append] using proof
  reflects := closeLeast (proofClosed _) (by
    intro Q H k m g member
    let .intro d (.intro e (.intro eq (.intro hd he))) := member
    subst g
    exact .tensorR (hx.reflects k m d hd) (hy.reflects k m e he))

theorem conj (hx : Represents a x) (hy : Represents b y) : Represents (.conj a b) (x.conj y) where
  identity := by
    intro Q H k m
    constructor
    . apply x.closed
      intro R J l n d c test
      have result := Derives.withL1 (Gamma := d) (B := (m.compose n).apply b) (test.here (hx.identity l (m.compose n)))
      simpa only [Action.context, List.map_cons, List.map_nil, Action.applyComposition,
        Action.applyConj, List.singleton_append] using result
    . apply y.closed
      intro R J l n d c test
      have result := Derives.withL2 (Gamma := d) (A := (m.compose n).apply a) (test.here (hy.identity l (m.compose n)))
      simpa only [Action.context, List.map_cons, List.map_nil, Action.applyComposition,
        Action.applyConj, List.singleton_append] using result
  reflects := fun k m g member => .withR (hx.reflects k m g member.1) (hy.reflects k m g member.2)

theorem plus (hx : Represents a x) (hy : Represents b y) : Represents (.plus a b) (x.plus y) where
  identity := by
    intro Q H k m R J l n d c test
    have result := Derives.plusL (Gamma := d)
      (test.here (.inl (hx.identity l (m.compose n)))) (test.here (.inr (hy.identity l (m.compose n))))
    simpa only [Action.context, List.map_cons, List.map_nil, Action.applyComposition,
      Action.applyPlus, List.singleton_append] using result
  reflects := closeLeast (proofClosed _) (fun k m g member => member.elim
    (fun p => .plusR1 (hx.reflects k m g p)) (fun p => .plusR2 (hy.reflects k m g p)))

theorem bang (hx : Represents a x) : Represents (.bang a) x.bang where
  identity := by
    intro Q H k m
    apply enter (reusableNatural x.natural)
    constructor
    . intro b hb
      cases hb with
      | head => exact Or.inl (.intro _ rfl)
      | tail _ no => cases no
    . apply x.closed
      intro R J l n d c test
      have result := Derives.derelict (Gamma := d) (test.here (hx.identity l (m.compose n)))
      simpa only [Action.context, List.map_cons, List.map_nil, Action.applyComposition,
        Action.applyBang, List.singleton_append] using result
  reflects := closeLeast (proofClosed (.bang a)) (fun k m g member => .promote member.1 (hx.reflects k m g member.2))

theorem lolli (hx : Represents a x) (hy : Represents b y) : Represents (.lolli a b) (x.lolli y) where
  identity := by
    intro Q H k m
    apply enter (arrowNatural x.predicate y.predicate)
    intro R J l n g member
    apply y.closed
    intro T L v u d c test
    have producer := hx.reflects v _ _ (x.natural _ u g member)
    have consumer := test.here (hy.identity v _)
    have result := Derives.lolliL producer consumer
    apply Derives.exchange _ result
    simp only [Action.context, List.map_append, List.map_cons, List.map_nil, Action.applyComposition,
      Action.applyLolli, Action.associative, List.append_assoc, List.singleton_append]
    exact List.perm_middle.symm
  reflects := closeLeast (proofClosed (.lolli a b)) (fun k m g member =>
    .lolliR (hy.reflects k m _ (arrowHere member (hx.identity k m))))
end Represents

def empty : Predicate h := fun _ _ g => g = []
theorem emptyNatural : Natural (empty : Predicate h) := by
  intro Q R H J k l m n g member
  subst g
  rfl

def unit : Saturated h := Saturated.closure empty
def bottom : Saturated h := Saturated.closure (fun _ _ _ => False)
def greatest : Saturated h := .mk (fun _ _ _ => True) (fun _ _ _ _ => True.intro) (fun _ _ _ _ => True.intro)

theorem unitRepresents : Represents (h := h) (.fixed .one) unit where
  identity := by
    intro Q H k m R J l n d c test
    have result := Derives.oneL (test.here (show empty l (m.compose n) [] from rfl))
    simpa only [Action.context, List.map_cons, List.map_nil, Action.applyOne, List.nil_append, List.singleton_append] using result
  reflects := closeLeast (proofClosed _) (by intro Q H k m g member; subst g; exact .oneR)

theorem bottomRepresents : Represents (h := h) (.fixed .zero) bottom where
  identity := by intro Q H k m R J l n d c test; exact .zeroL
  reflects := closeLeast (proofClosed _) (fun _ _ _ member => member.elim)

theorem greatestRepresents : Represents (h := h) (.fixed .top) greatest :=
  .mk (fun _ _ => True.intro) (fun _ _ _ _ => .topR)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
