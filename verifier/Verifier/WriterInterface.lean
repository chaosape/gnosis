import Verifier.WriterImport
import Verifier.WriterModule

/-! The first library signature for an imported function. Its R domain is
Protocol.Drains. The only accepted effect is a borrow of allocation 1,
with the specified writes and two explicit SL endpoint proofs. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Imported
open Gnosis.Language Gnosis.Language.Tokens

structure Description where
  name : String
  handle : Nat
  success : Nat
  failure : Nat
  first : Sequent
  last : Sequent
  deriving DecidableEq

def promise (name : String) : Description :=
  .mk name 1 0 1 (.mk .before (.tensor .action (.pack .before)))
    (.mk .after (.tensor .action (.pack .after)))

private def number : Parser Nat := do
  let word <- nextToken
  let some n := word.toNat? | throw s!"expected number, got '{word}'"
  return n

/-- A restricted quantified schema. Parse the entire proposition,
including both endpoint formulas with the regular SL parser. -/
def parseSpec := parseAll (do
  let h <- header
  if h.ns.isEmpty || h.imports != [streamModule] then
    throw "expected a writer namespace and import Gnosis.Stream"
  expect "spec"
  let name := qualify h.ns (<- identifier)
  expectWords "forall buffer cap bytes calls tail out pending heap received accepted"
  expectWords "requires buffer ="
  let handle <- number
  expectWords "requires length bytes <= cap and cap < 9223372036854775808"
  expectWords "requires read heap buffer 0 (length bytes) = some bytes"
  expectWords "requires drains 0 bytes calls tail out pending"
  expectWords "ensures execution : runs buffer (length bytes) calls (if pending = [] then"
  let ok <- number
  expect "else"
  let bad <- number
  expectWords ") tail"
  expectWords "ensures accounting : out ++ pending = bytes and"
  expectWords "(exists writes, onlyWrites writes and"
  expectWords "calls = writes ++ (if pending = [] then tail else report 0 :: tail))"
  expectWords "ensures resources : path cap calls heap received accepted tail heap received (accepted ++ out)"
  let .endpoints first last <- PredicateParser.evaluate library []
    | throw "expected two SL endpoint judgments"
  expect "end"
  return Description.mk name handle ok bad first last)

def parseBind := parseAll (do
  let h <- header
  expect "bind"
  let contract <- h.contractName
  expect "="
  let (ns, entry) <- h.reference
  h.checkUses [namespaceOf contract, ns]
  if ns.isEmpty || ns == streamModule then throw "expected a qualified writer function"
  expectWords ": i64 -> i64 -> i32"
  return (contract, qualify ns entry))

structure Signature (spec mapping : String) where
  name : String
  symbol : String
  parsed : parseSpec spec = .ok (promise name)
  bound : parseBind mapping = .ok (name, symbol)

def resolve (spec mapping : String) : Except String (Signature spec mapping) := do
  let .mk d parsed <- Interface.parse "writer spec" (parseSpec spec)
  let .mk b bound <- Interface.parse "writer bind" (parseBind mapping)
  if eq : d = promise b.1 then
    return .mk b.1 b.2 (by rw [parsed, eq]) bound
  else throw "expected the bound borrowing contract at handle 1, status 0/1 and exact SL endpoints"

private def rest (a b : Tree) : List Discharge :=
  [.mk "accounting" .drainAccounting, .mk "resources" (.linear a b)]

variable {spec mapping impl proof : String} {i : Signature spec mapping}

structure Provider (i : Signature spec mapping) (impl proof : String) where
  first : Tree
  last : Tree
  checked : Standalone.Checked i.symbol impl proof i.name (rest first last)
  before : Lifts (promise i.name).first.holds
  after : Lifts (promise i.name).last.holds

def provide (i : Signature spec mapping) (impl proof : String) :
    Except String (Provider i impl proof) := do
  match ev : parseProof proof with
  | .error msg => throw s!"writer proof: {msg}"
  | .ok (.mk name [] [.mk "execution" (.writeLoop a peel), .mk "accounting" .drainAccounting,
      .mk "resources" (.linear first last)]) =>
    if key : name = i.name then
      let c <- Standalone.checkEvidence (contract := i.name) (proof := proof)
        (extra := rest first last) i.symbol impl a peel (by rw [<- key]; exact ev)
      let .up left <- first.check (promise i.name).first
      let .up right <- last.check (promise i.name).last
      return .mk first last c left right
    else throw "wrong writer proof name"
  | _ => throw "expected proofs of writer execution, accounting and resources"

/-- The submitted proofs discharge the same obligations used at the call
site. Closed action evidence is required even when the context is nonempty. -/
theorem Provider.service (v : Provider i impl proof) :
    Service (target i.symbol) v.checked.stmt := by
  refine .mk (Peeling.supported ((Standalone.supported v.checked.cert).transport v.checked.same)) ?_
  intro cap bs cs tail out pending le bound drain
  let .intro eq events := accounting drain
  refine .mk eq events (fun p => transfer
    (Standalone.run (p := p) v.checked.valid drain (by omega)) v.checked.same) ?_
  have lift : Lifts Authorized := fun g h op action =>
    .intro (authorize g h op action).1 (.intro (v.before g h op action) (v.after g h op action))
  exact fun _ hit => drain.path lift (by omega) hit

theorem Provider.guarantee (v : Provider i impl proof) {cap : Nat} {bs out pending : Data}
    {cs tail : Calls} {h : Gnosis.Libraries.Memory.Heap}
    (le : bs.length <= cap) (bound : cap < 2^63)
    (hit : Gnosis.Libraries.Memory.read h base bs.length = some bs)
    (drain : Protocol.Drains 0 bs cs tail out pending) :
    parseSpec spec = .ok (promise i.name) /\ parseBind mapping = .ok (i.name,i.symbol) /\
    Source.parseProgram impl = .ok v.checked.source /\ checkProgram v.checked.source = .ok () /\
    Tokens.qualify v.checked.source.moduleName v.checked.source.entry = i.symbol /\
    Standalone.Returns v.checked.source bs cs tail pending /\ out ++ pending = bs /\
    Writes cs tail pending /\ forall a b, Path cap Authorized cs h a b tail h a (b ++ out) := by
  have e := v.service.effect le bound drain
  exact .intro i.parsed (.intro i.bound (.intro v.checked.parsed (.intro v.checked.typed
    (.intro v.checked.named (.intro (v.checked.returns drain (by omega))
      (.intro e.balance (.intro e.events (e.borrow h hit))))))))

/-- Meaning of the file schema, with the parsed handle, status codes and
SL judgments. Both the interpreter and the resource path use exactly
the calls, suffix and initialized bytes in the R domain. -/
def Description.holds (d : Description) (p : Program) : Prop :=
  forall (buffer cap : Nat) (bs : Data) (cs tail : Calls) (out pending : Data)
      (heap : Gnosis.Libraries.Memory.Heap) (received accepted : Data),
    buffer = d.handle -> bs.length <= cap -> cap < 2^63 ->
    Gnosis.Libraries.Memory.read heap {id := buffer} bs.length = some bs ->
    Protocol.Drains 0 bs cs tail out pending ->
    let args := [Language.Value.i64 (Int64.ofNat buffer), .i64 (Int64.ofNat bs.length)]
    let code := Language.Value.i32 (Int32.ofNat (if pending = [] then d.success else d.failure))
    (exists bound, forall fuel, bound <= fuel ->
      executeWithFuel p args {} fuel cs = (.returned code, {remainingCalls := tail})) /\
    (forall fuel v state, executeWithFuel p args {} fuel cs = (.returned v, state) ->
      v = code /\ state = {remainingCalls := tail}) /\
    out ++ pending = bs /\ Writes cs tail pending /\
    Path cap (fun g h a => (Sequent.mk .empty .action).holds g h a /\
      d.first.holds g h a /\ d.last.holds g h a) cs heap received accepted
      tail heap received (accepted ++ out)

theorem Provider.correct (v : Provider i impl proof) {d : Description}
    (parsed : parseSpec spec = .ok d) :
    parseBind mapping = .ok (d.name, Tokens.qualify v.checked.source.moduleName v.checked.source.entry) /\
    d.holds v.checked.source := by
  have eq := Except.ok.inj (parsed.symm.trans i.parsed)
  subst d
  refine .intro (by rw [v.checked.named]; exact i.bound) ?_
  intro buffer cap bs cs tail out pending heap received accepted handle le bound hit drain
  subst buffer
  have ret := v.checked.returns drain (by omega)
  have e := v.service.effect le bound drain
  have code : Int32.ofNat (if pending = [] then (promise i.name).success else (promise i.name).failure) =
      Standalone.code pending := by cases pending <;> rfl
  dsimp only
  rw [code]
  exact .intro ret.enough (.intro ret.all (.intro e.balance (.intro e.events
    (e.borrow heap hit received accepted))))

end Gnosis.Verifier.Stream.Copy.Writer.Imported
