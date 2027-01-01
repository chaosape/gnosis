import Libraries.Api.Frame

/-! Partition exclusive keys into labeled shares. Every nonempty piece
can read. A change or retirement needs the entire key. Aliases name the
same key. Owning two different pieces never licenses disagreement. -/
namespace Gnosis.Libraries.Api.Shares

abbrev Pieces (K V I : Type) := Store (Prod K I) V
variable {K V I : Type}

def Consistent (x : Pieces K V I) :=
  forall k i j v w, x (k,i) = some v -> x (k,j) = some w -> v = w

abbrev Resource (K V I : Type) := {x : Pieces K V I // Consistent x}

def Join (x y z : Resource K V I) := Store.Join x.val y.val z.val

theorem included {x y z : Pieces K V I} (h : Store.Join x y z) {k : Prod K I} {v : V}
    (hit : x k = some v) : z k = some v := by
  rw [(h k).2,hit]
  rfl

theorem restrict {x y z : Pieces K V I} (h : Store.Join x y z) (ok : Consistent z) :
    Consistent x :=
  fun _ _ _ _ _ left right => ok _ _ _ _ _ (included h left) (included h right)

def pcm (K V I : Type) : Logic.PartialModel where
  Resource := Resource K V I
  unit := .mk (fun _ => none) (by intro k i j v w eq; contradiction)
  Join := Join
  unique := by
    intro x y r s h g
    exact Subtype.ext ((Store.pcm (Prod K I) V).unique h g)
  leftId := by
    intro x r
    change Store.Join _ x.val r.val <-> _
    exact ((Store.pcm (Prod K I) V).leftId _ _).trans Subtype.ext_iff.symm
  comm := fun h => (Store.pcm (Prod K I) V).comm h
  reassoc := by
    intro x y z xy r h g
    let M := Store.pcm (Prod K I) V
    let .intro yz (.intro first last) := M.reassoc h g
    exact .intro (.mk yz (restrict (M.comm last) r.property)) (.intro first last)
  val := fun _ _ => False

def whole (I : Type) (x : Store K V) : Resource K V I :=
  .mk (fun k => x k.1) (by
    intro k i j v w l r
    exact Option.some.inj (l.symm.trans r))

theorem whole_iff (index : I) {x y z : Store K V} :
    Join (whole I x) (whole I y) (whole I z) <-> Store.Join x y z :=
  .intro (fun h k => h (k,index)) (fun h k => h k.1)

def portion (x : Resource K V I) (pick : Prod K I -> Bool) : Resource K V I :=
  .mk (fun k => if pick k then x.val k else none) (by
    intro k i j v w left right
    dsimp only at left right
    split at left <;> split at right <;> try contradiction
    exact x.property k i j v w left right)

theorem partition (x : Resource K V I) (pick : Prod K I -> Bool) :
    Join (portion x pick) (portion x (fun k => !pick k)) x := by
  intro k
  cases h : pick k <;> simp [portion,h]

def Read (x : Resource K V I) (k : K) (v : V) := exists i, x.val (k,i) = some v

def Full (x : Resource K V I) (k : K) (v : V) := forall i, x.val (k,i) = some v

variable {x y z : Resource K V I} {k : K} {v w : V}

theorem agree (join : Join x y z) (left : Read x k v) (right : Read y k w) : v = w := by
  let .intro i l := left
  let .intro j r := right
  exact z.property k i j v w (included join l)
    (included ((Store.pcm (Prod K I) V).comm join) r)

theorem exclusive (join : Join x y z) (all : Full x k v) : Not (Read y k w) := by
  intro h
  let .intro i hit := h
  have apart := (join (k,i)).1
  rw [all i,hit] at apart
  simp at apart

theorem noCopy (has : Read x k v) : Not (Join x x z) := by
  let .intro i hit := has
  exact Store.exclusive hit hit

/-- A borrowed key cannot change under a framed interference step. -/
theorem stable {t u : Resource K V I} (before : Join x y z) (after : Join t y u)
    (held : Read y k v) : Read z k v /\ Read u k v /\ Not (Full x k w) /\ Not (Full t k w) := by
  let .intro i hit := held
  let M := pcm K V I
  exact .intro (.intro i (included (M.comm before) hit))
    (.intro (.intro i (included (M.comm after) hit))
      (.intro (fun h => exclusive before h held) (fun h => exclusive after h held)))

end Gnosis.Libraries.Api.Shares
