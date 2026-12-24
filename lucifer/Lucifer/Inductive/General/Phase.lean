import Lucifer.Inductive.General.Structural

/-! Continuation closure uses only cut-free proofs. No transitivity or cut
    property is assumed of that proof relation. Lists retain multiplicity;
    exchange makes all the predicates below invariant under permutations. -/
namespace Lucifer.Inductive.General.Phase

abbrev Pred := Context -> Prop
def Below (x y : Pred) : Prop := forall g, x g -> y g

def close (x : Pred) : Pred := fun g => forall d c,
  (forall h, x h -> CutFree (h ++ d) c) -> CutFree (g ++ d) c

def Closed (x : Pred) : Prop := Below (close x) x

theorem enter {x : Pred} {g} (h : x g) : close x g := fun _ _ k => k _ h

theorem closeMono {x y : Pred} (h : Below x y) : Below (close x) (close y) :=
  fun _ hx _ _ k => hx _ _ (fun g hg => k g (h g hg))

theorem closedClose (x : Pred) : Closed (close x) :=
  fun _ h d c k => h d c (fun _ hg => hg d c k)

theorem closeLeast {x y : Pred} (hy : Closed y) (h : Below x y) : Below (close x) y :=
  fun g hg => hy g (closeMono h g hg)

theorem closedProof (a : Formula) : Closed (fun g => CutFree g a) := by
  intro g h
  simpa only [List.append_nil] using h [] a (fun d hd => by simpa using hd)

theorem closedPerm {x : Pred} (hx : Closed x) {g d} (p : g.Perm d) (h : x g) : x d :=
  hx d (fun e _ k => .exchange (p.append_right e) (k _ h))

/-- Left rules can be applied inside every continuation without any cut. -/
theorem closedRule {x : Pred} (hx : Closed x) {g h}
    (rule : forall d c, CutFree (g ++ d) c -> CutFree (h ++ d) c)
    (hg : x g) : x h := hx h (fun d c k => rule d c (k _ hg))

def unit : Pred := close (fun g => g = [])
def bottom : Pred := close (fun _ => False)
def greatest : Pred := fun _ => True
def meet (x y : Pred) : Pred := fun g => x g /\ y g
def join (x y : Pred) : Pred := close (fun g => x g \/ y g)
def product (x y : Pred) : Pred := fun g =>
  Exists fun d => Exists fun e => g = d ++ e /\ x d /\ y e
def tensor (x y : Pred) : Pred := close (product x y)
def hom (x y : Pred) : Pred := fun g => forall d, x d -> y (d ++ g)
def box (x : Pred) : Pred := close (fun g => Reusable g /\ x g)

theorem closedTop : Closed greatest := fun _ _ => True.intro

theorem closedMeet {x y : Pred} (hx : Closed x) (hy : Closed y) : Closed (meet x y) :=
  fun g h => .intro (hx g (closeMono (fun _ => And.left) g h))
    (hy g (closeMono (fun _ => And.right) g h))

theorem closedHom (x : Pred) {y : Pred} (hy : Closed y) : Closed (hom x y) := by
  intro g h d hd
  apply hy
  intro e c k
  apply Derives.swapBlocks (g := g) (d := d)
  rw [List.append_assoc]
  apply h
  intro f hf
  simpa only [List.append_assoc] using
    Derives.swapBlocks (g := d) (d := f) (k _ (hf d hd))

structure Candidate (a : Formula) (x : Pred) : Prop where
  closed : Closed x
  identity : x [a]
  reflects : forall g, x g -> CutFree g a

/-- Candidates have an object formula witness. The witness is not required
    to have smaller size than an induction formula. -/
def Eligible (x : Pred) : Prop := Exists fun a => Candidate a x

def least (f : Pred -> Pred) : Pred :=
  fun g => forall x, Eligible x -> Below (f x) x -> x g

theorem closedLeast (f : Pred -> Pred) : Closed (least f) := by
  intro g h x hx pre
  let .intro a ha := hx
  exact ha.closed g (closeMono (fun _ k => k x (.intro a ha) pre) g h)

theorem leastInduction {f : Pred -> Pred} {x : Pred}
    (hx : Eligible x) (pre : Below (f x) x) : Below (least f) x :=
  fun _ h => h x hx pre

def Monotone (f : Pred -> Pred) : Prop :=
  forall {x y}, Below x y -> Below (f x) (f y)

theorem leastFold {f : Pred -> Pred} (mono : Monotone f) : Below (f (least f)) (least f) :=
  fun g h _x hx pre => pre g (mono (leastInduction hx pre) g h)

theorem boxMono {x y : Pred} (h : Below x y) : Below (box x) (box y) :=
  closeMono (fun g hg => .intro hg.left (h g hg.right))

theorem tensorMono {x y u v : Pred} (h : Below x y) (k : Below u v) :
    Below (tensor x u) (tensor y v) := by
  apply closeMono
  intro g hg
  let .intro d (.intro e (.intro eq (.intro hd he))) := hg
  exact .intro d (.intro e (.intro eq (.intro (h d hd) (k e he))))

theorem joinMono {x y u v : Pred} (h : Below x y) (k : Below u v) :
    Below (join x u) (join y v) := closeMono (fun g hg => hg.elim
      (fun hx => .inl (h g hx)) (fun hu => .inr (k g hu)))

end Lucifer.Inductive.General.Phase
