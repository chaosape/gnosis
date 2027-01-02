import Verifier.FileReader
import Verifier.Release

/-! Untrusted hints for locating a buffered reader. Replay checks every
label, register and byte case against the file before returning the text. -/
namespace Gnosis.Verifier.FileProof.Export
open Gnosis.Language Gnosis.Compiler.Machine Gnosis.Prover.Reasoning
open Gnosis.Verifier.Stream

private def goals {p s spec o lib cmd plan} :
    Scan.Paths.Checked p s spec o lib cmd plan -> Except String (List String)
  | .empty => throw "no scan paths"
  | .proved _ cert => do
    let facts := cert.ctx.map fun e => "  premise " ++ e.1
    let trees <- (<- cert.trees).items.mapM fun e => do
      return "  show " ++ e.name ++ " by replay \"" ++ (<- Ground.bounded e.evidence) ++ "\""
    return facts ++ trees

private def list (xs : List String) := "[" ++ String.intercalate ", " xs ++ "]"

private def increment (n : Scan.Names) (c : Scan.Counts) : String :=
  let xs := [(n.x,c.x),(n.y,c.y),(n.z,c.z)].filterMap fun (k,v) => if v == 1 then some k else none
  "add " ++ list xs ++ " set " ++ n.flag ++ " " ++ toString c.flag

private def renderRow (n : Scan.Names) (r : Scan.Row) :=
  "      when " ++ list (r.bytes.map toString) ++ " => if " ++ n.flag ++
    " then " ++ increment n r.on ++ " else " ++ increment n r.off

private def service (op : StreamOp) : IR.Line -> Bool
  | .assign _ (.service sym _ _) => sym == op.signature.symbol
  | _ => false

private def labels (xs : List IR.Line) := xs.filterMap fun
  | .label k => some k
  | _ => none

private def stores (x : IR.Layout) (op : StreamOp) :=
  (x.code.dropWhile fun l => !service op l).filterMap fun
    | .store addr _ => IR.address x addr.1
    | _ => none

private def hints (x : IR.Layout) (s : Scan.Spec) (layout : List Nat) :
    Except String (List String) := do
  let before := (x.code.takeWhile fun l => !service .read l).reverse
  let inner := (x.code.takeWhile fun l => !service .bufferByte l).reverse
  let _ :: a :: _ := labels before | throw "missing read loop"
  let _ :: b :: _ := labels inner | throw "missing byte loop"
  let some e := before.findSome? (fun l => match l with
    | .branch _ _ no => some no
    | _ => none) | throw "missing reader guard"
  let cap :: block :: fd :: buf :: running :: _ := before.filterMap (fun l => match l with
    | .assign _ (.load addr) => IR.address x addr.1
    | _ => none) | throw "missing read arguments"
  let len :: off :: _ := stores x .read | throw "missing read result"
  let byte :: _ := stores x .bufferByte | throw "missing byte result"
  let names := (Exchange.reorder layout (Scan.seeds s)).reverse.map Prod.fst
  let n := s.names
  let base := running - names.idxOf n.active
  let localSlot := fun key => base + names.idxOf key
  let ports := Reader.Ports.mk fd buf cap running (localSlot "readError")
    (localSlot n.x) (localSlot n.y) (localSlot n.z) (localSlot n.flag) block len off byte
  return ["  labels " ++ list ([a,b,e].map toString), "  slots " ++ list (ports.indices.map toString)]

private def renderScan {i impl proof p snapshot} (x : IR.Layout)
    (e : Release.Evidence i impl proof p snapshot) : Except String String :=
  match e with
  | .scan _ v => do
    let s := v.contract.spec
    let lines <- hints x s v.layout
    let claims <- goals v.paths
    return String.intercalate "\n" (["file scan " ++ v.contract.key] ++ lines ++
      ["  invariant " ++ Ground.conclusion Reader.controls v.action.assertion,
       "  show counts by induction input",
       "    case empty => " ++ increment s.names (.start s.initial), "    case step =>"] ++
      v.table.map (renderRow s.names) ++ ["  end"] ++ claims ++ ["end"])
  | _ => throw "no scan certificate"

def scan {review impl proof ir} (r : Release.Receipt review impl proof ir)
    (fuel : Nat) : Except String String := do
  let some m := IR.decode ir | throw "invalid stream IR"
  let some fn := IR.lookup m Reader.entry | throw "missing entry"
  let text <- renderScan fn.layout r.evidence
  if text.utf8ByteSize + 1 > Logic.Certificate.Input.maxBytes then throw "file size limit exceeded"
  discard <| Reader.check r.inputs.specification ir text fuel
  return text

end Gnosis.Verifier.FileProof.Export
