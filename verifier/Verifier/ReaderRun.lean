import Verifier.ReaderSteps

/-! Unbounded composition at the read and byte labels. One induction
consumes a chunk and another composes arbitrary short reads. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream IR.Pattern
open Scan (Counts Input Spec Reads)

variable {site : Site} {s : Spec} {rows : Scan.Table} {i : Input}
  {cs : Calls} {xs : List UInt8} {err : Bool}

theorem Steps.chunkPass (ok : Steps site s rows) (i : Input) (bs : List UInt8) (off : Nat)
    (small : bs.length < 2^63) (c : Counts) {old : Bool} (valid : Scan.allowed site.assertion old) :
    site.g.Pass site.loop site.read (chunk site.ports old i c off bs.length)
      (events (Scan.loads i.handle off bs)) (base site.ports i (s.scan bs c) true old) := by
  induction bs generalizing c off with
  | nil => exact (ok.state old valid).next c.flag i c rfl off
  | cons b bs ih =>
    rw [List.length_cons] at small
    have first := ((ok.state old valid).byte c.flag b).2 i c rfl off bs.length small
    exact first.trans (ih (off+1) (by omega) (c.plus (s.delta c.flag b)))

theorem Steps.readPass (ok : Steps site s rows) (schedule : Reads i cs xs err) (c : Counts)
    {old : Bool} (valid : Scan.allowed site.assertion old) :
    site.g.Pass site.read site.leave (base site.ports i c true old)
      (events cs) (base site.ports i (s.scan xs c) false err) := by
  induction schedule generalizing c old with
  | eof => exact (ok.state old valid).stop c.flag false i c rfl 0 rfl
  | error neg => exact (ok.state old valid).stop c.flag true i c rfl _ neg
  | @more bs cs xs err pos fit _ ih =>
    have small := Nat.lt_of_le_of_lt fit i.small
    let .intro new (.intro allowed enter) := (ok.state old valid).start c.flag
    have first := enter i c rfl bs.length pos small
    have whole := first.trans ((ok.chunkPass i bs 0 small c allowed).trans (ih (s.scan bs c) allowed))
    simp only [Spec.scan,List.foldl_append,events,List.map_cons,List.map_append] at whole |-
    exact whole

def Correct (site : Site) (s : Spec) :=
  forall (i : Input) cs xs err, Reads i cs xs err -> xs.length < 2^63 ->
    let c := s.result xs
    site.g.Pass site.read site.leave (base site.ports i (.start s.initial) true false)
      (events cs) (base site.ports i c false err) /\
    (Int64.ofNat c.x).toInt = Scan.count s.classOf s.first s.initial xs /\
    (Int64.ofNat c.y).toInt = Scan.count s.classOf s.second s.initial xs /\
    (Int64.ofNat c.z).toInt = Scan.count s.classOf s.third s.initial xs

theorem Steps.correct (ok : Steps site s rows) : Correct site s := by
  intro i cs xs err schedule small
  have meaning := s.meaning xs (.start s.initial)
  simp only [Counts.start,Nat.zero_add] at meaning
  have safe := s.noOverflow xs small
  refine .intro (ok.readPass schedule _ ok.initial) ?_
  rw [safe.1,safe.2.1,safe.2.2]
  exact .intro (congrArg Nat.cast meaning.1) (.intro (congrArg Nat.cast meaning.2.1)
    (congrArg Nat.cast meaning.2.2))

/-- The initial bank and a complete schedule both exist for each
string and both outcomes. No assumption about reaching the read label
from the entry of the enclosing function is made. -/
theorem Correct.inhabited (ok : Correct site s) (i : Input) (xs : List UInt8)
    (small : xs.length < 2^63) (err : Bool) (reserve : Nat) :
    exists b cs k b' j, Matches site.g.layout (base site.ports i (.start s.initial) true false) b /\
      Reads i cs xs err /\ Scan.Canonical i cs /\
      Matches site.g.layout (base site.ports i (s.result xs) false err) b' /\
      Preserved site.g.writes b b' /\ reserve <= j /\
      (site.g.run site.read b k).follow (events cs) = some (site.g.run site.leave b' j) := by
  let .intro b frame := possible site i (.start s.initial)
  let .intro cs (.intro path canonical) := Scan.Reads.coverCanonical i xs err
  let .intro k run := (ok i cs xs err path small).1 reserve
  let .intro b' (.intro j done) := run b k frame (Nat.le_refl _)
  exact .intro b (.intro cs (.intro k (.intro b' (.intro j
    (.intro frame (.intro path (.intro canonical done)))))))

end Gnosis.Verifier.FileProof.Reader
