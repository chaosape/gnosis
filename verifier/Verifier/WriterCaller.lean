import Verifier.WriterContract
import Verifier.EnvironmentGuarantee

/-! Client reasoning for the inline block interface. Only the contract
and the block's syntactic scope are available. The client owns the
buffer, prepares each slice, and handles input errors and cleanup. -/
namespace Gnosis.Verifier.Stream.Copy.Writer
open Gnosis.Language

variable {p : Program} {block : Stmt} {cap n : Nat}

theorem read (writer : Contract p block) : PositiveRead p block := by
  intro z fd bs out pending cs tail pos le bound drain
  let .intro cursor run := (writer le bound drain).control z fd rfl
  have gt := positive pos (by omega)
  have ok : 0 <= Int64.ofNat bs.length := by
    rw [Int64.le_iff_toInt_le]
    rw [Int64.lt_iff_toInt_lt] at gt
    omega
  have step := readOk (p := p) (z := z) (fd := fd) (cs := cs) ok
  rw [after] at run
  split at run
  . rename_i eq
    rw [ite_eq_left eq]
    exact readIterationWith step (by rw [decide_eq_true gt]; exact run)
  . rename_i ne
    rw [ite_eq_right ne]
    exact readIterationWith step (by rw [decide_eq_true gt]; exact run)

theorem borrows (writer : Contract p block) (bound : cap < 2^63) : Borrows cap Authorized :=
  fun le drain => (writer le bound drain).borrow

/-- The slot in the caller's syntax is filled by this exact block.
The entry may regroup sequences and peel loops. This is an inline
link, with no external symbol or ABI assumption. -/
structure Link (p : Program) (cap : Nat) (block : Stmt) : Prop where
  scope : Fragment false block
  entry : exists body peel, lookupFunction p p.entry =
    some (.mk p.entry [("count", .i32)] .i32 body) /\
      SameControl (mainWith block cap) (Peeling.target peel body)

theorem Link.supported (link : Link p cap block) : SupportedEntry p := by
  let .intro body (.intro _ (.intro entry same)) := link.entry
  exact .intro body (.intro entry (Peeling.supported ((fragmentWith cap link.scope).transport same)))

theorem transfer {s t : Stmt} {peel : Bool} {env cs r tail}
    (run : Runs p s env cs r tail) (same : SameControl s (Peeling.target peel t)) :
    Runs p t env cs r tail := by
  have mark : Step p = marked p (fun _ _ => True) := by
    funext i x y
    cases i <;> simp [marked]
  unfold Runs at run
  rw [mark] at run
  exact marked.erase (Peeling.transferMarked run same)

theorem Link.path (link : Link p cap block) (writer : Contract p block)
    (bound : cap < 2^63) (indices : n < 2147483647) {cs io}
    (session : Protocol.Admitted cap n cs io) :
    EntryPath p n cs (status io.failed) := by
  let .intro body (.intro peel (.intro entry same)) := link.entry
  have run := Protocol.Admitted.bodyWithClient (read writer) session bound indices
  exact .intro body (.intro entry (transfer run same))

theorem Link.copy (link : Link p cap block) (writer : Contract p block)
    (bound : cap < 2^63) (indices : n < 2147483647) {cs io}
    (session : Protocol.Admitted cap n cs io) :
    Copied p cap n cs io := by
  have path := link.path writer bound indices session
  have mem := Protocol.Admitted.memoryWith (borrows writer bound) session authorize
  exact Copied.ofUniform link.supported (UniformCopy.introduce session path session.descriptors
    (Resource.travel_iff.mpr (.intro session.safe mem)) session.accounted)

theorem Link.boundary (link : Link p cap block) (writer : Contract p block)
    (bound : cap < 2^63) (indices : n < 2147483647) {es t}
    (run : Environment.Run cap (.start n) es t) : Environment.Boundary p cap n es t :=
  run.boundary bound link.supported (fun h => link.copy writer bound indices h.proves)

end Gnosis.Verifier.Stream.Copy.Writer
