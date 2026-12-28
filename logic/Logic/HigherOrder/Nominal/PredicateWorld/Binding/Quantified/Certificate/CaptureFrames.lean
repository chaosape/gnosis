import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ObservationExchange

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open Skeleton
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Credits belong to occurrences. Two occurrences of the same formula
    may be used at different times and carry different credits. -/
abbrev Wire (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity)))
    (G : List (Ty S.arity)) := Prod (Formula S N P G) Nat
abbrev Wires := List (Wire S N P G)
def types (xs : Wires (S := S) (N := N) (P := P) (G := G)) := xs.map Prod.fst
def credits (xs : Wires (S := S) (N := N) (P := P) (G := G)) := (xs.map Prod.snd).sum

def collapse {a : Formula S N P G} : ReusableHead a -> Skeleton -> Skeleton
  | .box _ => Skeleton.contract
  | .fact _ => Skeleton.contractFact

def discard {a : Formula S N P G} : ReusableHead a -> Skeleton -> Skeleton
  | .box _ => Skeleton.weaken
  | .fact _ => Skeleton.factL

/-- The evaluator can leave structural rules outside a contextually valid
    proof. Each rule records precisely which occurrences it relates. -/
inductive Framed (I : Assignment h) (c : Formula S N P G) : Wires -> Skeleton -> Type where
  | leaf {g z} (p : Tree .full h (types g) c) (good : GeneratorValid I p) (shape : p.shape = z) : Framed I c g z
  | perm {g d z} (r : Permutation g d) (t : Framed I c g z) : Framed I c d (.exchange r.route z)
  | copy {a n d z} (hd : ReusableHead a) (t : Framed I c ((a,n) :: (a,n) :: d) z) :
      Framed I c ((a,n) :: d) (collapse hd z)
  | drop {a n d z} (hd : ReusableHead a) (t : Framed I c d z) :
      Framed I c ((a,n) :: d) (discard hd z)

def Framed.cost {I : Assignment h} {c g z} : Framed I c g z -> Nat
  | .leaf .. => 0
  | .perm _ t | .drop _ t => t.cost
  | .copy (n := n) _ t => n + t.cost

def Framed.depth {I : Assignment h} {c g z} : Framed I c g z -> Nat
  | .leaf .. => 0
  | .perm _ t | .copy _ t | .drop _ t => t.depth + 1

theorem Framed.member {I : Assignment h} {c g z} (t : Framed I c g z) :
    Exists fun p : Tree .full h (types g) c => p.shape = z /\ (I c).predicate p := by
  induction t with
  | leaf p hp eq => exact .intro p (.intro eq (hp .empty trivial trivial))
  | perm perm _ ih =>
    let .intro p (.intro eq m) := ih
    refine .intro (.exchange (perm.map Prod.fst) p) (.intro ?_ (((I c).exchangeMember_iff _ p).mpr m))
    change exchange (perm.map Prod.fst).route p.shape = exchange perm.route _
    rw [Permutation.route_map, eq]
  | copy hd _ ih =>
    let .intro p (.intro eq m) := ih
    cases hd with
    | box _ => exact .intro (.contract p) (.intro (congrArg Skeleton.contract eq) (((I c).contractMember_iff p).mpr m))
    | fact f => exact .intro (.contractFact f p) (.intro (congrArg Skeleton.contractFact eq) (((I c).contractFactMember_iff f p).mpr m))

  | drop hd _ ih =>
    let .intro p (.intro eq m) := ih
    cases hd with
    | box a => exact .intro (.weaken p) (.intro (congrArg Skeleton.weaken eq) (((I c).weakenMember_iff p).mpr m))
    | fact f => exact .intro (.factL f p) (.intro (congrArg Skeleton.factL eq) (((I c).factLeftMember_iff f p).mpr m))

theorem Framed.discardCaptures {I : Assignment h} {c z d} (g : Wires) (ok : reusable (types g) = true)
    (t : Framed I c d z) :
    Exists fun f : Framed I c (g ++ d) (weakenList (flags (types g)) z) => f.cost = t.cost := by
  induction g with
  | nil => exact .intro t rfl
  | cons w gs ih =>
    cases w
    rename_i a n
    let .intro head tail := Bool.and_eq_true_iff.mp ok
    let .intro inner cost := ih tail
    cases reusableHead a head with
    | box _ => exact .intro (.drop (.box _) inner) cost
    | fact f => cases f <;> exact .intro (.drop (.fact _) inner) cost

/-- Merge both copies of a reusable capture list. Its cost is exactly the
    sum of the credits of the captures, independently of their formulas. -/
theorem Framed.merge {I : Assignment h} {c z d} (g : Wires) (ok : reusable (types g) = true)
    (t : Framed I c (g ++ (g ++ d)) z) :
    Exists fun r : Framed I c (g ++ d) (contractList (flags (types g)) z) =>
      r.cost = credits g + t.cost := by
  induction g generalizing d z with
  | nil => exact .intro t (Nat.zero_add _).symm
  | cons w gs ih =>
    cases w
    rename_i a n
    have legal := Bool.and_eq_true_iff.mp ok
    let adjacent := Framed.perm (.cons (a,n) (Permutation.pullFront (a,n) gs (gs ++ d))) t
    let colShape := if boxed a then Skeleton.contract (.exchange (Permutation.cons (a,n) (Permutation.pullFront (a,n) gs (gs ++ d))).route z)
      else Skeleton.contractFact (.exchange (Permutation.cons (a,n) (Permutation.pullFront (a,n) gs (gs ++ d))).route z)
    have collapse : Exists fun col : Framed I c ((a,n) :: (gs ++ (gs ++ d))) colShape =>
        col.cost = n + t.cost := by
      cases reusableHead a legal.1 with
      | box a =>
        exact .intro (Framed.copy (.box _) adjacent) rfl
      | fact f =>
        cases f <;> exact .intro (Framed.copy (.fact _) adjacent) rfl
    let .intro col hc := collapse
    let behind := Framed.perm ((Permutation.swapPrefix [(a,n)] gs d).appendLeft gs)
      (Framed.perm (Permutation.swapPrefix [(a,n)] gs (gs ++ d)) col)
    let .intro r hr := ih legal.2 behind
    let out := Framed.perm (Permutation.pullFront (a,n) gs d) r
    have castFrame {g s t} (eq : s = t) (v : Framed I c g s) :
        Exists fun u : Framed I c g t => u.cost = v.cost := by cases eq; exact .intro v rfl
    apply Exists.elim (castFrame (v := out) ?_)
    . intro u hu
      refine .intro u ?_
      simp only [out, Framed.cost, hr, behind, hc, credits, List.map_cons, List.sum_cons] at *
      omega
    . simp [colShape, contractList, flags, types, Permutation.route_pullFront, Permutation.route_left,
        Permutation.route_swapPrefix, Permutation.route]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
