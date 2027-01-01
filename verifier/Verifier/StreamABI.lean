import Compiler.IRSafety
import Runtime.StreamABI

/-! Cross-check decoded stream calls against a separately specified C
interface. The C compiler checks definitions including this exact header.
Native linkage and foreign behavior still require their own guarantees. -/
namespace Gnosis.Verifier.Stream.ABI
open Gnosis.Compiler.Machine.IR
open Gnosis.Runtime.StreamABI
open Gnosis.Language

def width : Width -> Ty
  | .i32 => .i32
  | .i64 => .i64

def signature (d : Declaration) : Signature :=
  .mk d.name ((d.result.map width).getD .unit) (d.args.map (fun a => width a.1))

def header := include_str "../../runtime/streams.h"

theorem source : header = Runtime.StreamABI.source := by decide +kernel

theorem signatures : table.map signature = services := by decide +kernel

theorem entryType : signature entry = .mk "gnosis_main" .i32 [.i32] := by decide +kernel

theorem namesUnique : ((entry :: table).map Declaration.name).Nodup := by decide +kernel

def Calls (m : Module) :=
  forall f, List.Mem f m -> forall dst name t args,
    List.Mem (.assign dst (.service name t args)) f.layout.code ->
    exists decl, List.Mem decl table /\ signature decl = .mk name t (args.map Prod.fst) /\
      (dst = none <-> t = .unit)

theorem linkage {s : String} {m : Module} (ok : decode s = some m) :
    header = Runtime.StreamABI.source /\ Calls m := by
  refine .intro source ?_
  intro f inside dst name t args hit
  let .intro pre (.intro tail eq) := List.append_of_mem hit
  have legal := (validity ok inside eq).1
  simp only [compatible,compatibleWith,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,<- signatures] at legal
  let .intro decl (.intro found same) := List.mem_map.mp legal.2
  refine .intro decl (.intro found (.intro same ?_))
  rw [<- Option.isNone_iff_eq_none,legal.1,beq_iff_eq]

end Gnosis.Verifier.Stream.ABI
