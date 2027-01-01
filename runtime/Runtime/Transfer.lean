/-! A pending retry keeps the operation and every argument fixed. The
interrupt flag models errno == EINTR. It matters only on a failure. -/
namespace Gnosis.Runtime.Transfer

inductive Operation where
  | read
  | write
  deriving DecidableEq

structure Request where
  operation : Operation
  fd : Int32
  token : Nat
  offset : Nat
  size : Nat
  deriving DecidableEq

inductive Test where
  | failed
  | interrupted

def tests : List Test := [.failed,.interrupted]

def Test.eval (n : Int64) (eintr : Bool) : Test -> Bool
  | .failed => n < 0
  | .interrupted => eintr

def Test.text : Test -> String
  | .failed => "n < 0"
  | .interrupted => "errno == EINTR"

def retry (n : Int64) (eintr : Bool) := tests.all (Test.eval n eintr)

def Operation.name : Operation -> String
  | .read => "read"
  | .write => "write"

def loop (op : Operation) :=
  let qualifier := match op with | .read => "" | .write => "const "
  let condition := String.intercalate " && " (tests.map Test.text)
  String.intercalate "\n" [
    "static ssize_t transfer_" ++ op.name ++ "(int fd, " ++ qualifier ++ "void *bytes, size_t length) {",
    "    ssize_t n;",
    "    do {",
    "        n = " ++ op.name ++ "(fd, bytes, length);",
    "    } while (" ++ condition ++ ");",
    "    return n;",
    "}", ""]

def source :=
  "/* Generated from Runtime.Transfer for the Linux stream service. */\n" ++
    loop .read ++ "\n" ++ loop .write

end Gnosis.Runtime.Transfer
