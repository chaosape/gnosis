import Verifier.WriterClient

/-! Close a checked caller with a separately checked implementation of
its one imported service. The proof of a client claim is reusable. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Imported
open Gnosis.Language

variable {spec mapping ws wm impl proof wi wp : String} {deps : List String}
  {i : Interface spec mapping deps} {w : Signature ws wm}

def program (c : Caller i w impl proof) (v : Provider w wi wp) :=
  Linking.link c.source (target w.symbol) v.checked.stmt

structure Guarantee (p : Program) (b : Binding) (s : Specification) : Prop extends Provides p b s where
  copy : forall {n cs io}, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
    Copied (b.target p) s.capacity n cs io
  witnesses : Witnesses (b.target p) s

theorem connect {p : Program} {t : Target} {b : Binding} {s : Specification} {body : Stmt}
    (eligible : Eligible s) (client : OpenEntry p t b s) (provider : Service t body) :
    Guarantee (Linking.link p t body) b s := by
  let q := Linking.link p t body
  have h : Entry (b.target q) t body s.capacity := client.entry.link body
  have sig : b.signature q = some ([.i32], .i32) := by
    have entry : lookupFunction q b.entry =
        some (.mk b.entry [("count", .i32)] .i32 (entryBody t body s.capacity)) := h
    have eq : b.moduleName = q.moduleName := client.moduleEq
    simp [Binding.signature, eq, entry]
  have small := eligible.sizes.2.1
  have copy : forall {n cs io}, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
      Copied (b.target q) s.capacity n cs io :=
    fun bound session => h.copy provider small (Nat.lt_of_lt_of_le bound eligible.sizes.2.2.2) session
  exact .mk (.mk sig (client.claims _ (h.execution provider small)) (fun _ _ _ bound run =>
    h.boundary provider small (Nat.lt_of_lt_of_le bound eligible.sizes.2.2.2) run))
    copy (Witnesses.ofCopy eligible.sizes.1 eligible.sizes.2.2.1 copy)

structure Linked (c : Caller i w impl proof) (v : Provider w wi wp) : Prop where
  typed : checkProgram (program c v) = .ok ()
  symbol : lookupFunction (program c v) w.symbol =
    some (.mk w.symbol Standalone.parameters .i32 v.checked.stmt)
  exports : forall b s, List.Mem (b,s) i.exports -> Guarantee (program c v) b s

def link (c : Caller i w impl proof) (v : Provider w wi wp) :
    Except String (PLift (Linked c v)) := do
  let .mk _ typed <- Interface.parse "link" (checkProgram (program c v))
  if found : lookupFunction (program c v) w.symbol =
      some (.mk w.symbol Standalone.parameters .i32 v.checked.stmt) then
    return .up (.mk typed found (fun b s hit => connect
      (i.eligible s ((i.exported ..).mp hit).2.1) (c.entries b s hit) v.service))
  else throw "import does not resolve to the certified writer"

variable {c : Caller i w impl proof} {v : Provider w wi wp}

theorem Linked.replacement {newImpl newProof : String} {other : Provider w newImpl newProof}
    (old : Linked c v) (new : Linked c other) :
    forall b s, List.Mem (b,s) i.exports ->
      Guarantee (program c v) b s /\ Guarantee (program c other) b s :=
  fun b s hit => .intro (old.exports b s hit) (new.exports b s hit)

/-- A fresh replay with the same submitted files yields precisely the
same linked source, even when the old caller proof was reused in memory. -/
theorem Linked.replay {j : Interface spec mapping deps} {u : Signature ws wm}
    {d : Caller j u impl proof} {r : Provider u wi wp}
    (_ : Linked c v) (_ : Linked d r) : program c v = program d r := by
  have sym := (Prod.mk.inj (Except.ok.inj (w.bound.symm.trans u.bound))).2
  have openEq := c.parsed
  rw [sym] at openEq
  have eq := Except.ok.inj (openEq.symm.trans d.parsed)
  have same := Except.ok.inj (v.checked.parsed.symm.trans r.checked.parsed)
  have f := v.checked.single
  rw [same, r.checked.single] at f
  have body := (Function.mk.inj (List.cons.inj f).1).2.2.2
  unfold program
  rw [eq, <- body, sym]

structure Emission (c : Caller i w impl proof) (v : Provider w wi wp)
    (lower : Program -> Except String String) where
  ir : String
  linked : Linked c v
  entry : c.source.entry = "gnosis_main"
  compiled : lower (program c v) = .ok ir

def Linked.emit (ok : Linked c v) (lower : Program -> Except String String) :
    Except String (Emission c v lower) := do
  if eq : c.source.entry = "gnosis_main" then
    let .mk ir compiled <- Interface.parse "compiler" (lower (program c v))
    return .mk ir ok eq compiled
  else throw "Linux build requires gnosis_main"

theorem Emission.sourceGuarantee {lower} (a : Emission c v lower) :
    ML.parseOpen [target w.symbol] impl = .ok c.source /\
    Source.parseProgram wi = .ok v.checked.source /\
    checkProgram (program c v) = .ok () /\ lower (program c v) = .ok a.ir /\
    (forall b s, List.Mem (b,s) i.exports -> Guarantee (program c v) b s) /\
    exists s, List.Mem s i.contracts /\ s.holds (program c v) /\ Witnesses (program c v) s /\
      (forall n cs io, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
        Copied (program c v) s.capacity n cs io) /\
      forall n es t, n < s.limit -> Environment.Run s.capacity (.start n) es t ->
        Environment.Boundary (program c v) s.capacity n es t := by
  let .intro b (.intro hit eq) := List.mem_map.mp c.bound
  let .intro s (.intro mem _) := i.covers b hit
  have g := a.linked.exports b s mem
  have same : b.target (program c v) = program c v := by
    simp [Binding.target, program, Linking.link, eq]
  refine .intro c.parsed (.intro v.checked.parsed (.intro a.linked.typed (.intro a.compiled
    (.intro a.linked.exports (.intro s (.intro ((i.exported ..).mp mem).2.1 ?_))))))
  rw [<- same]
  exact .intro g.contract (.intro g.witnesses (.intro (fun _ _ _ => g.copy) g.boundary))

end Gnosis.Verifier.Stream.Copy.Writer.Imported
