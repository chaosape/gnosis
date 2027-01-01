import Language.Core

/-! The checked memory-function ABI uses opaque 64-bit tokens. It
never exports host pointers. Temporary byte vectors belong to one call. -/
namespace Gnosis.Runtime.HeapABI
open Gnosis.Language

def lower : Ty -> Ty
  | .ptr | .bytes => .i64
  | t => t

inductive Service where
  | enter | leave | literal | appendByte | memory (op : MemoryOp)
  deriving DecidableEq

def Service.name : Service -> String
  | .enter => "gnosis_heap_enter"
  | .leave => "gnosis_heap_leave"
  | .literal => "gnosis_heap_literal"
  | .appendByte => "gnosis_heap_append"
  | .memory op => "gnosis_heap_" ++ op.name

def Service.args : Service -> List Ty
  | .enter | .literal => [.i64]
  | .leave => [.i64]
  | .appendByte => [.i64,.i32]
  | .memory op => op.args.map lower

def Service.result : Service -> Ty
  | .enter => .unit
  | .leave | .literal | .appendByte => .i64
  | .memory op => lower op.result

def all := [Service.enter,.leave,.literal,.appendByte] ++ MemoryOp.operations.map Service.memory

def ctype : Ty -> String
  | .i32 => "int32_t"
  | .i64 => "int64_t"
  | _ => "void"

def header := String.intercalate "\n" ([
  "/* Generated from Runtime.HeapABI. */",
  "#ifndef GNOSIS_HEAP_H",
  "#define GNOSIS_HEAP_H",
  "#include <stdint.h>",
  "int64_t gnosis_heap_main(int64_t);"] ++
  all.map (fun op => ctype op.result ++ " " ++ op.name ++ "(" ++
    String.intercalate ", " (op.args.map ctype) ++ ");") ++ ["#endif",""])

end Gnosis.Runtime.HeapABI
