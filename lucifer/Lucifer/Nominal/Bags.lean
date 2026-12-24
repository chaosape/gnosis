import Lucifer.Nominal.Names
import Lucifer.Semantics.Partial

namespace Lucifer.Nominal

/-- Finite multisets of names, identified by their multiplicities. -/
structure Bag where
  count : Name -> Nat
  finite : Exists fun names : List Name => forall a, Outside a names -> count a = 0

namespace Bag

@[ext] theorem ext {x y : Bag} (h : forall n, x.count n = y.count n) : x = y := by
  cases x
  cases y
  congr
  exact funext h

def empty : Bag := .mk (fun _ => 0) (.intro [] (fun _ _ => rfl))

def single (a : Name) : Bag where
  count n := if n = a then 1 else 0
  finite := by
    refine .intro [a] (fun n hn => ?_)
    split
    . next eq => subst n; exact False.elim (hn (.head _))
    . rfl

def add (x y : Bag) : Bag where
  count n := x.count n + y.count n
  finite := by
    let .intro xs hx := x.finite
    let .intro ys hy := y.finite
    refine .intro (xs ++ ys) (fun n hn => ?_)
    have both := outsideAppend.mp hn
    rw [hx n both.1, hy n both.2]

def rename (a b : Name) (x : Bag) : Bag where
  count n := x.count (swap a b n)
  finite := by
    let .intro xs hx := x.finite
    refine .intro (a :: b :: xs) (fun n hn => ?_)
    have na : Not (n = a) := by rintro rfl; exact hn (.head _)
    have nb : Not (n = b) := by rintro rfl; exact hn (.tail _ (.head _))
    simp only [swap, na, nb, ite_false]
    exact hx n (fun h => hn (.tail _ (.tail _ h)))

theorem renameTwice (a b : Name) (x : Bag) : rename a b (rename a b x) = x :=
  ext fun n => by simp only [rename, swap_twice]

theorem renameSingle (a b n : Name) : rename a b (single n) = single (swap a b n) := by
  have same (i : Name) : swap a b i = n <-> i = swap a b n := by
    constructor <;> intro h <;> simpa only [swap_twice] using congrArg (swap a b) h
  exact ext fun i => by simp only [rename, single, same]

def model : PartialModel where
  Resource := Bag
  unit := empty
  Join x y r := add x y = r
  unique := fun h k => h.symm.trans k
  leftId := by
    intro x r
    have h : add empty x = x := ext fun n => Nat.zero_add (x.count n)
    change add empty x = r <-> r = x
    rw [h, eq_comm]
  comm := by
    rintro x y _ rfl
    exact ext fun n => Nat.add_comm (y.count n) (x.count n)
  reassoc := by
    rintro x y z _ _ rfl rfl
    exact .intro (add y z) (.intro rfl (ext fun n => (Nat.add_assoc _ _ _).symm))
  val a r := r = single a

theorem joinRename {x y r : Bag} (h : model.Join x y r) (a b : Name) :
    model.Join (rename a b x) (rename a b y) (rename a b r) := by
  cases h
  rfl

theorem absentSplit {x y r : Bag} (h : model.Join x y r) {a : Name} :
    r.count a = 0 <-> x.count a = 0 /\ y.count a = 0 := by
  cases h
  exact Nat.add_eq_zero_iff

/-- Extend the shared history before choosing how to divide the resource. -/
theorem freshForSplit {ks ns} (env : Admissible ks ns) (r : Bag) :
    Exists fun a => Admissible (.fresh :: ks) (a :: ns) /\
      forall x y, model.Join x y r -> x.count a = 0 /\ y.count a = 0 := by
  let .intro S hs := r.finite
  let .intro a ha := existsFresh (ns ++ S)
  have fresh := outsideAppend.mp ha
  exact .intro a (.intro (.fresh a fresh.1 env) (fun _ _ j => (absentSplit j).mp (hs a fresh.2)))

theorem renameAbsent {x : Bag} {a b : Name} (ha : x.count a = 0) (hb : x.count b = 0) :
    rename a b x = x := by
  apply ext
  intro n
  change x.count (swap a b n) = x.count n
  by_cases ea : n = a
  . simp [ea, ha, hb]
  by_cases eb : n = b
  . simp [eb, ha, hb]
  simp [swap, ea, eb]

theorem tensorSingles (a b : Name) (r : Bag) :
    model.interp (.tensor (.atom a) (.atom b)) r <-> add (single a) (single b) = r := by
  constructor
  . intro h
    let .intro x (.intro y (.intro j (.intro hx hy))) := h
    change x = single a at hx
    change y = single b at hy
    subst x y
    exact j
  . exact fun j => model.starIntro j rfl rfl

/-- A simultaneous transposition acts on the name argument and the resource.
    Fixed parameters can include the entire ordered environment. -/
def SupportsFamily (S : List Name) (P : Name -> Bag -> Prop) : Prop :=
  forall a b, Outside a S -> Outside b S -> forall n x,
    P (swap a b n) (rename a b x) <-> P n x

private theorem transport {S P} (h : SupportsFamily S P) {a b : Name} {x : Bag}
    (ha : Outside a S) (hb : Outside b S) (xa : x.count a = 0) (xb : x.count b = 0)
    (p : P a x) : P b x := by
  simpa only [swap_left, renameAbsent xa xb] using (h a b ha hb a x).mpr p

/-- A cofinite family of splits has one split that works cofinitely.
    Multiplicity ensures any name absent from the whole is absent from both parts. -/
theorem cofiniteTensor {S : List Name} {P Q : Name -> Bag -> Prop}
    (hp : SupportsFamily S P) (hq : SupportsFamily S Q) (r : Bag) :
    Cofinite (fun a => model.star (P a) (Q a) r) <->
      model.star (fun x => Cofinite (fun a => P a x)) (fun y => Cofinite (fun a => Q a y)) r := by
  constructor
  . intro co
    let .intro E he := co
    let .intro R hr := r.finite
    let .intro a ha := existsFresh ((S ++ R) ++ E)
    have parts := outsideAppend.mp ha
    have fresh := outsideAppend.mp parts.1
    let .intro x (.intro y (.intro j (.intro px qy))) := he a parts.2
    have absent := (absentSplit j).mp (hr a fresh.2)
    apply model.starIntro j
    . refine .intro (S ++ R) (fun b hb => ?_)
      have f := outsideAppend.mp hb
      exact transport hp fresh.1 f.1 absent.1 ((absentSplit j).mp (hr b f.2)).1 px
    . refine .intro (S ++ R) (fun b hb => ?_)
      have f := outsideAppend.mp hb
      exact transport hq fresh.1 f.1 absent.2 ((absentSplit j).mp (hr b f.2)).2 qy
  . intro h
    let .intro x (.intro y (.intro j (.intro (.intro E hp') (.intro F hq')))) := h
    refine .intro (E ++ F) (fun a ha => ?_)
    have fresh := outsideAppend.mp ha
    exact model.starIntro j (hp' a fresh.1) (hq' a fresh.2)

end Bag
end Lucifer.Nominal
