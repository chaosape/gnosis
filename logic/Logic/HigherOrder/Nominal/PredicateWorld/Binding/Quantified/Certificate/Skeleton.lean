import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Routing
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tree

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- A promotion records which reusable occurrences are boxes. All the
    other occurrences at an accepted promotion are pure facts. -/
def boxed {P G} : Formula S N P G -> Bool
  | .bang _ => true
  | _ => false

def flags {P G} (g : Context S N P G) := g.map boxed

theorem flags_map {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (g : Context S N P G) (ok : reusable g = true) :
    flags (mapContext m g) = flags g := by
  unfold flags mapContext
  rw [List.map_map]
  apply List.map_congr_left
  intro a mem
  cases (reusable_iff _).mp ok a mem with
  | inl box =>
    let .intro b eq := box
    subst a
    rfl
  | inr fact =>
    let .intro f eq := fact
    subst a
    cases f <;> rfl

theorem flags_facts {P G} (fs : List (Equational.Fact S N G)) :
    flags (P := P) (fs.map Formula.fact) = List.replicate fs.length false := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.length_cons, List.replicate_succ, List.map_cons, <- ih]
    cases f <;> rfl

/-- Operational data retained across histories. Only the reusable positions
    at a promotion carry tags. In particular, a rewrite stores no formula
    tag. Its eventual consumer will determine the demanded connective. -/
inductive Skeleton where
  | id : Skeleton
  | exchange : Route -> Skeleton -> Skeleton
  | oneR : Skeleton
  | oneL : Skeleton -> Skeleton
  | tensorR : Skeleton -> Skeleton -> Skeleton
  | tensorL : Skeleton -> Skeleton
  | lolliR : Skeleton -> Skeleton
  | lolliL : Skeleton -> Skeleton -> Skeleton
  | withR : Skeleton -> Skeleton -> Skeleton
  | withL1 : Skeleton -> Skeleton
  | withL2 : Skeleton -> Skeleton
  | plusR1 : Skeleton -> Skeleton
  | plusR2 : Skeleton -> Skeleton
  | plusL : Skeleton -> Skeleton -> Skeleton
  | topR : Nat -> Skeleton
  | zeroL : Nat -> Skeleton
  | promote : List Bool -> Skeleton -> Skeleton
  | derelict : Skeleton -> Skeleton
  | weaken : Skeleton -> Skeleton
  | contract : Skeleton -> Skeleton
  | allR : Skeleton -> Skeleton
  | allL : Skeleton -> Skeleton
  | exR : Skeleton -> Skeleton
  | exL : Skeleton -> Skeleton
  | allPredR : Skeleton -> Skeleton
  | allPredL : Skeleton -> Skeleton
  | exPredR : Skeleton -> Skeleton
  | exPredL : Skeleton -> Skeleton
  | blockR : Nat -> Skeleton -> Skeleton
  | blockL : Nat -> Skeleton -> Skeleton
  | cut : Skeleton -> Skeleton -> Skeleton
  | factR : Skeleton -> Skeleton
  | factL : Skeleton -> Skeleton
  | contractFact : Skeleton -> Skeleton
  | facts : Nat -> Skeleton
  | absurdFacts : Nat -> Nat -> Skeleton
  | rewrite : Nat -> Skeleton -> Skeleton

def Tree.shape {m P G h g c} : Tree (S := S) (N := N) m (P := P) (G := G) h g c -> Skeleton
  | .id => .id
  | .exchange r p => .exchange r.route p.shape
  | .oneR => .oneR
  | .oneL p => .oneL p.shape
  | .tensorR p q => .tensorR p.shape q.shape
  | .tensorL p => .tensorL p.shape
  | .lolliR p => .lolliR p.shape
  | .lolliL p q => .lolliL p.shape q.shape
  | .withR p q => .withR p.shape q.shape
  | .withL1 p => .withL1 p.shape
  | .withL2 p => .withL2 p.shape
  | .plusR1 p => .plusR1 p.shape
  | .plusR2 p => .plusR2 p.shape
  | .plusL p q => .plusL p.shape q.shape
  | .topR (Gamma := g) => .topR g.length
  | .zeroL (Gamma := g) => .zeroL g.length
  | .promote (Gamma := g) p => .promote (flags g) p.shape
  | .derelict p => .derelict p.shape
  | .weaken p => .weaken p.shape
  | .contract p => .contract p.shape
  | .allR p => .allR p.shape
  | .allL t p => .allL p.shape
  | .exR t p => .exR p.shape
  | .exL p => .exL p.shape
  | .allPredR p => .allPredR p.shape
  | .allPredL t p => .allPredL p.shape
  | .exPredR t p => .exPredR p.shape
  | .exPredL p => .exPredL p.shape
  | .blockR (bodies := bodies) p => .blockR bodies.length p.shape
  | .blockL (bodies := bodies) p => .blockL bodies.length p.shape
  | .cut p q => .cut p.shape q.shape
  | .factR e p => .factR p.shape
  | .factL e p => .factL p.shape
  | .contractFact e p => .contractFact p.shape
  | .facts (fs := fs) e => .facts fs.length
  | .absurdFacts (fs := fs) (g := g) e => .absurdFacts fs.length g.length
  | .rewrite (fs := fs) e p => .rewrite fs.length p.shape

def Skeleton.width : Skeleton -> Nat
  | .id => 1
  | .exchange _ p => p.width
  | .oneR => 0
  | .oneL p => p.width + 1
  | .tensorR p q => p.width + q.width
  | .tensorL p => p.width - 1
  | .lolliR p => p.width - 1
  | .lolliL p q => p.width + q.width
  | .withR p _ => p.width
  | .withL1 p => p.width
  | .withL2 p => p.width
  | .plusR1 p => p.width
  | .plusR2 p => p.width
  | .plusL p _ => p.width
  | .topR z => z
  | .zeroL z => z + 1
  | .promote _ p => p.width
  | .derelict p => p.width
  | .weaken p => p.width + 1
  | .contract p => p.width - 1
  | .allR p => p.width
  | .allL p => p.width
  | .exR p => p.width
  | .exL p => p.width
  | .allPredR p => p.width
  | .allPredL p => p.width
  | .exPredR p => p.width
  | .exPredL p => p.width
  | .blockR _ p => p.width
  | .blockL _ p => p.width
  | .cut p q => p.width + (q.width - 1)
  | .factR p => p.width
  | .factL p => p.width + 1
  | .contractFact p => p.width - 1
  | .facts z => z
  | .absurdFacts z w => z + w
  | .rewrite z p => z + p.width

def Skeleton.active : Skeleton -> Bool
  | .id => false
  | .exchange _ p => p.active
  | .oneR => false
  | .oneL p => p.active
  | .tensorR p q => p.active || q.active
  | .tensorL p => p.active
  | .lolliR p => p.active
  | .lolliL p q => p.active || q.active
  | .withR p q => p.active || q.active
  | .withL1 p => p.active
  | .withL2 p => p.active
  | .plusR1 p => p.active
  | .plusR2 p => p.active
  | .plusL p q => p.active || q.active
  | .topR _ => false
  | .zeroL _ => false
  | .promote _ p => p.active
  | .derelict p => p.active
  | .weaken p => p.active
  | .contract p => p.active
  | .allR p => p.active
  | .allL p => p.active
  | .exR p => p.active
  | .exL p => p.active
  | .allPredR p => p.active
  | .allPredL p => p.active
  | .exPredR p => p.active
  | .exPredL p => p.active
  | .blockR _ p => p.active
  | .blockL _ p => p.active
  | .cut _ _ => true
  | .factR p => p.active
  | .factL p => p.active
  | .contractFact p => p.active
  | .facts _ => false
  | .absurdFacts _ _ => false
  | .rewrite _ p => p.active

theorem Tree.shape_active {m P G h g c} (p : Tree (S := S) (N := N) m (P := P) (G := G) h g c) :
    p.shape.active = p.hasCut := by
  induction p <;> simp [shape, Skeleton.active, hasCut, *]

theorem Tree.shape_width {m P G h g c} (p : Tree (S := S) (N := N) m (P := P) (G := G) h g c) :
    p.shape.width = g.length := by
  induction p <;> simp_all [shape, Skeleton.width, weakenTerm, weakenPredicate] <;> try omega
  case exchange r _ _ => exact r.sound.length_eq


end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
