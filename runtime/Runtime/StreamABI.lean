/-! Linux stream entry points. Names of formals are documentation.
The types and order also determine the declarations compiled with the
native definitions in entry.c and streams.c. -/
namespace Gnosis.Runtime.StreamABI

inductive Width where
  | i32
  | i64
  deriving DecidableEq

structure Declaration where
  name : String
  result : Option Width
  args : List (Prod Width String)

def entry : Declaration := .mk "gnosis_main" (some .i32) [(.i32,"count")]

def table : List Declaration := [
  .mk "gnosis_buffer_new" (some .i64) [(.i64,"capacity")],
  .mk "gnosis_buffer_free" none [(.i64,"token")],
  .mk "gnosis_open_input_arg" (some .i32) [(.i32,"index")],
  .mk "gnosis_stream_read" (some .i64) [(.i32,"fd"),(.i64,"token"),(.i64,"count")],
  .mk "gnosis_stream_write" (some .i64)
    [(.i32,"fd"),(.i64,"token"),(.i64,"offset"),(.i64,"count")],
  .mk "gnosis_stream_close" (some .i32) [(.i32,"fd")],
  .mk "gnosis_report_error" none [(.i32,"index")],
  .mk "gnosis_buffer_byte" (some .i64) [(.i64,"token"),(.i64,"offset")],
  .mk "gnosis_arg_byte" (some .i64) [(.i32,"index"),(.i64,"offset")],
  .mk "gnosis_stream_put_byte" (some .i32) [(.i32,"fd"),(.i64,"byte")],
  .mk "gnosis_stream_put_int" (some .i32) [(.i32,"fd"),(.i64,"value")],
  .mk "gnosis_select_inputs" (some .i32) [(.i32,"first")]]

def Width.text : Width -> String
  | .i32 => "int32_t"
  | .i64 => "int64_t"

def Declaration.text (d : Declaration) :=
  let ty := (d.result.map Width.text).getD "void"
  let xs := d.args.map fun (w,n) => w.text ++ " " ++ n
  ty ++ " " ++ d.name ++ "(" ++ String.intercalate ", " xs ++ ");"

def source := String.intercalate "\n" ([
  "#ifndef GNOSIS_STREAMS_H",
  "#define GNOSIS_STREAMS_H",
  "#include <stdint.h>",
  "",
  "/* Generated from Runtime.StreamABI. Single-threaded Linux bootstrap.",
  "   Process arguments start at one. Select the first argument of the",
  "   new suffix with gnosis_select_inputs. It returns its size or -1.",
  "   Buffer tokens are positive. Counts are signed to represent failure.",
  "   Byte reads return 0..255 or -1. Scalar writes retry short writes",
  "   and return 0 or -1. */"
  ] ++ (entry :: table).map Declaration.text ++ ["#endif",""])

end Gnosis.Runtime.StreamABI
