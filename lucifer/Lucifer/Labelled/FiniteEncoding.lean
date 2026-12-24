import Lucifer.Labelled.Transport

namespace Lucifer.Labelled

def Formula.atoms {L} : Formula L -> List L
  | .atom a => [a]
  | .one | .top | .zero => []
  | .tensor A B | .lolli A B | .conj A B | .plus A B => A.atoms ++ B.atoms
  | .bang A => A.atoms

def labelIndex {L} [DecidableEq L] : List L -> L -> Nat
  | [], _ => 0
  | a :: xs, b => if a = b then 0 else labelIndex xs b + 1

/-- Unknown indices decode to one. The inverse theorem only uses labels
    explicitly present in the finite sequent being transported. -/
def decodeLabel {L} : List L -> Nat -> Formula L
  | [], _ => .one
  | a :: _, 0 => .atom a
  | _ :: xs, n + 1 => decodeLabel xs n

theorem decodeIndex {L} [DecidableEq L] (xs : List L) (a : L) (h : List.Mem a xs) :
    decodeLabel xs (labelIndex xs a) = .atom a := by
  induction xs with
  | nil => cases h
  | cons b xs ih =>
    by_cases same : b = a
    . simp only [labelIndex, same, ite_true, decodeLabel]
    . have tail : List.Mem a xs := (List.mem_cons.mp h).elim (fun eq => False.elim (same eq.symm)) id
      simpa only [labelIndex, same, ite_false, decodeLabel] using ih tail

theorem Formula.roundTrip {L} [DecidableEq L] (xs : List L) (A : Formula L)
    (covers : forall a, List.Mem a A.atoms -> List.Mem a xs) :
    ofNat (decodeLabel xs) (A.toNat (labelIndex xs)) = A := by
  induction A with
  | atom a => exact decodeIndex xs a (covers a (.head _))
  | one | top | zero => rfl
  | bang A ih => exact congrArg Formula.bang (ih covers)
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    have left := ih (fun a h => covers a (List.mem_append.mpr (.inl h)))
    have right := jh (fun a h => covers a (List.mem_append.mpr (.inr h)))
    simp only [toNat, ofNat, left, right]

theorem contextRoundTrip {L} [DecidableEq L] (xs : List L) (G : Context L)
    (covers : forall A, List.Mem A G -> forall a, List.Mem a A.atoms -> List.Mem a xs) :
    (G.map (Formula.toNat (labelIndex xs))).map (Formula.ofNat (decodeLabel xs)) = G := by
  induction G with
  | nil => rfl
  | cons A G ih =>
    simp only [List.map_cons]
    rw [A.roundTrip xs (covers A (.head _)), ih (fun B h => covers B (.tail A h))]

end Lucifer.Labelled
