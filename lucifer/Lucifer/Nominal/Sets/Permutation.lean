import Lucifer.Nominal.Names

namespace Lucifer.Nominal.Sets

/-- A bijection of names that moves only finitely many names. Equality is
    extensional: different swap presentations do not give different actions. -/
structure Permutation where
  apply : Name -> Name
  unapply : Name -> Name
  leftInv : forall n, unapply (apply n) = n
  rightInv : forall n, apply (unapply n) = n
  finite : Exists fun E : List Name => forall n, Outside n E -> apply n = n

namespace Permutation

theorem ext {p q : Permutation} (same : p.apply = q.apply) : p = q := by
  have inverse : p.unapply = q.unapply := by
    funext n
    calc
      p.unapply n = p.unapply (q.apply (q.unapply n)) := congrArg p.unapply (q.rightInv n).symm
      _ = q.unapply n := by rw [<- same, p.leftInv]
  cases p
  cases q
  cases same
  cases inverse
  rfl

def identity : Permutation where
  apply := id
  unapply := id
  leftInv := fun _ => rfl
  rightInv := fun _ => rfl
  finite := .intro [] (fun _ _ => rfl)

def compose (p q : Permutation) : Permutation where
  apply := fun n => p.apply (q.apply n)
  unapply := fun n => q.unapply (p.unapply n)
  leftInv := fun n => by rw [p.leftInv, q.leftInv]
  rightInv := fun n => by rw [q.rightInv, p.rightInv]
  finite := by
    let .intro E hp := p.finite
    let .intro F hq := q.finite
    refine .intro (E ++ F) (fun n outside => ?_)
    have both := outsideAppend.mp outside
    rw [hq n both.2, hp n both.1]

def inverse (p : Permutation) : Permutation where
  apply := p.unapply
  unapply := p.apply
  leftInv := p.rightInv
  rightInv := p.leftInv
  finite := by
    let .intro E hp := p.finite
    refine .intro E (fun n outside => ?_)
    have same := congrArg p.unapply (hp n outside)
    exact same.symm.trans (p.leftInv n)

theorem composeAssoc (p q r : Permutation) : (p.compose q).compose r = p.compose (q.compose r) := ext rfl
theorem identityLeft (p : Permutation) : identity.compose p = p := ext rfl
theorem identityRight (p : Permutation) : p.compose identity = p := ext rfl
theorem inverseLeft (p : Permutation) : p.inverse.compose p = identity := ext (funext p.leftInv)
theorem inverseRight (p : Permutation) : p.compose p.inverse = identity := ext (funext p.rightInv)
theorem inverseInverse (p : Permutation) : p.inverse.inverse = p := ext rfl
theorem inverseIdentity : identity.inverse = identity := ext rfl
theorem inverseCompose (p q : Permutation) : (p.compose q).inverse = q.inverse.compose p.inverse := ext rfl

def transposition (a b : Name) : Permutation where
  apply := swap a b
  unapply := swap a b
  leftInv := swap_twice a b
  rightInv := swap_twice a b
  finite := by
    refine .intro [a,b] (fun n outside => ?_)
    have na : Not (n = a) := by intro eq; subst n; exact outside (.head _)
    have nb : Not (n = b) := by intro eq; subst n; exact outside (.tail _ (.head _))
    simp only [swap, na, nb, ite_false]

def Fixes (p : Permutation) (S : List Name) : Prop := forall n, List.Mem n S -> p.apply n = n

theorem fixesAppend {p : Permutation} {S T : List Name} :
    p.Fixes (S ++ T) <-> p.Fixes S /\ p.Fixes T := by
  constructor
  . intro h
    exact .intro (fun n mem => h n (List.mem_append.mpr (.inl mem)))
      (fun n mem => h n (List.mem_append.mpr (.inr mem)))
  . intro h n mem
    exact (List.mem_append.mp mem).elim (h.1 n) (h.2 n)

theorem transpositionFixes {a b : Name} {S : List Name} (ha : Outside a S) (hb : Outside b S) :
    (transposition a b).Fixes S := by
  intro n mem
  have na : Not (n = a) := by intro eq; subst n; exact ha mem
  have nb : Not (n = b) := by intro eq; subst n; exact hb mem
  simp only [transposition, swap, na, nb, ite_false]

theorem conjugateFixes {p q : Permutation} {S : List Name} (fixed : q.Fixes (S.map p.apply)) :
    (p.inverse.compose (q.compose p)).Fixes S := by
  intro n mem
  change p.unapply (q.apply (p.apply n)) = n
  rw [fixed _ (List.mem_map.mpr (.intro n (.intro mem rfl))), p.leftInv]

end Permutation
end Lucifer.Nominal.Sets
