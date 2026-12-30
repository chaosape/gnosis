import Verifier.CopyProtocol

/-! A reusable source-level lemma for the iterative buffered copy algorithm.
The verifier checks the control script up to sequence association. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

def writeCond : Expr := .unary .i64SgtZero (.var "pending")

def writeBody : Stmt :=
  .bind "k" (.stream .write [.i32Lit 1, .var "buffer", .var "offset", .var "pending"])
    (.ite (.unary .i64SgtZero (.var "k"))
      (.seq (.assign "offset" (.binary .i64Add (.var "offset") (.var "k")))
        (.assign "pending" (.binary .i64Sub (.var "pending") (.var "k"))))
      (.seq (.discard (.stream .report [.i32Lit 0]))
        (.seq (.assign "status" (.i32Lit 1))
          (.seq (.assign "pending" (.i64Lit 0))
            (.seq (.assign "reading" (.boolLit false)) (.assign "left" (.i32Lit 1)))))))

def loop (cond : Expr) (body : Stmt) := Stmt.whileDo cond body (.discard .unit)

def failInput : Stmt :=
  .seq (.discard (.stream .report [.var "index"])) (.assign "status" (.i32Lit 1))

def readWith (block : Stmt) : Stmt :=
  .bind "n" (.stream .read [.var "input", .var "buffer", .var "capacity"])
    (.local "offset" .i64 (.i64Lit 0)
      (.local "pending" .i64 (.var "n")
        (.seq (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
          (.seq (.assign "reading" (.unary .i64SgtZero (.var "n")))
            (loop writeCond block)))))

def readBody := readWith writeBody

def hasPath : Expr := .unary .i32SgtZero (.var "index")
def acquire : Stmt :=
  .ite hasPath (.assign "input" (.stream .openInput [.var "index"])) (.discard .unit)

def finish : Stmt :=
  .ite hasPath (.ite (.unary .i32LtZero (.stream .close [.var "input"])) failInput
    (.discard .unit)) (.discard .unit)

def handleUsing (reader : Stmt) : Stmt :=
  .ite (.unary .i32LtZero (.var "input")) failInput
    (.seq (loop (.var "reading") reader) finish)

def handleWith (block : Stmt) := handleUsing (readWith block)

def handleInput := handleWith writeBody

def filesUsing (reader : Stmt) : Stmt :=
  .local "input" .i32 (.i32Lit 0) (.local "reading" .bool (.boolLit true)
    (.seq acquire (.seq (handleUsing reader)
      (.seq (.assign "index" (.binary .i32Add (.var "index") (.i32Lit 1)))
        (.assign "left" (.binary .i32Sub (.var "left") (.i32Lit 1)))))))

def filesWith (block : Stmt) := filesUsing (readWith block)

def filesBody := filesWith writeBody

def fileCond : Expr := .unary .i32SgtZero (.var "left")
def mainUsing (reader : Stmt) (cap : Nat) : Stmt :=
  .bind "capacity" (.i64Lit (Int64.ofNat cap))
    (.bind "buffer" (.stream .newBuffer [.var "capacity"])
      (.local "index" .i32 (.i32Lit 0)
        (.local "left" .i32 (.var "count")
          (.local "status" .i32 (.i32Lit 0)
            (.ite (.unary .i64SltZero (.var "buffer"))
              (.seq (.discard (.stream .report [.i32Lit 0])) (.return (.i32Lit 1)))
              (.seq (.ite (.unary .i32EqZero (.var "count"))
                (.assign "left" (.i32Lit 1)) (.assign "index" (.i32Lit 1)))
                (.seq (loop fileCond (filesUsing reader))
                  (.seq (.discard (.stream .freeBuffer [.var "buffer"]))
                    (.return (.var "status"))))))))))

def mainWith (block : Stmt) := mainUsing (readWith block)

def mainBody := mainWith writeBody

def program (cap : Nat) : Program :=
  { entry := "gnosis_main", functions := [.mk "gnosis_main" [("count", .i32)] .i32 (mainBody cap)] }

def status (b : Bool) : Int32 := if b then 1 else 0

def initial (count : Nat) : EvalEnv := .mk [("count", .i32 (Int32.ofNat count))]

structure Frame where
  cap : Nat
  count : Nat
  i : Nat
  left : Nat
  bad : Bool

def Frame.env (z : Frame) : EvalEnv :=
  .mk [("status", .i32 (status z.bad)), ("left", .i32 (Int32.ofNat z.left)),
       ("index", .i32 (Int32.ofNat z.i)), ("buffer", .i64 1),
       ("capacity", .i64 (Int64.ofNat z.cap)), ("count", .i32 (Int32.ofNat z.count))]

def Frame.reading (z : Frame) (fd : Int32) (b : Bool) : EvalEnv :=
  (z.env.bind "input" (.i32 fd)).bind "reading" (.bool b)

def Frame.writing (z : Frame) (fd : Int32) (n : Int64) (off : Nat) (rem : Int64)
    (b : Bool := true) : EvalEnv :=
  (((z.reading fd b).bind "n" (.i64 n)).bind "offset" (.i64 (Int64.ofNat off))).bind
    "pending" (.i64 rem)

def Frame.update (z : Frame) (r : Result) : Frame :=
  { z with bad := z.bad || r.failed, left := if r.stopped then 1 else z.left }

def Frame.abort (z : Frame) : Frame := {z with bad := true, left := 1}

end Gnosis.Verifier.Stream.Copy
