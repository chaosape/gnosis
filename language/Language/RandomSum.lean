import Language.Interpreter

/-! The typed `randomSum` program used by interpretation, verification and IR
generation.  All state that the program owns is created by the program itself:
the entry function begins with only its count argument. -/

namespace Gnosis.Language.RandomSum

open Gnosis.Language

private def isFalse (expression : Expr) : Expr :=
  .unary .boolNot expression

private def notNull (name : String) : Expr :=
  isFalse (.unary .ptrIsNull (.var name))

private def u32Nonzero (name : String) : Expr :=
  isFalse (.binary .u32Eq (.var name) (.u32Lit 0))

private def i32Nonzero (name : String) : Expr :=
  isFalse (.unary .i32EqZero (.var name))

private def positive (expression : Expr) : Expr :=
  .unary .i64SgtZero expression

private def releaseThenCloseAndReturn (label head rng : String) (status : Int32) : Stmt :=
  let cursor := label ++ ".cursor"
  let next := label ++ ".next"
  .local cursor .ptr (.var head)
    (.whileDo (notNull cursor)
      (.bind next (.builtin .loadNext [.var cursor])
        (.effect (.builtin .releaseNode [.var cursor])
          (.assign cursor (.var next))))
      (.effect (.builtin .rngClose [.var rng]) (.return (.i32Lit status))))

private def releaseAndContinue (label head : String) (continuation : Stmt) : Stmt :=
  let cursor := label ++ ".cursor"
  let next := label ++ ".next"
  .local cursor .ptr (.var head)
    (.whileDo (notNull cursor)
      (.bind next (.builtin .loadNext [.var cursor])
        (.effect (.builtin .releaseNode [.var cursor])
          (.assign cursor (.var next))))
      continuation)

private def buildLoop (failureStatus : Int32) : Stmt :=
  .bind "cell" (.builtin .allocNode [])
    (.ite (.unary .ptrIsNull (.var "cell"))
      (releaseThenCloseAndReturn "alloc.cleanup" "head" "rng" failureStatus)
      (.bind "draw.result" (.builtin .rngDraw [.var "rng"])
        (.ite (isFalse (.builtin .drawIsOk [.var "draw.result"]))
          (.effect (.builtin .releaseNode [.var "cell"])
            (releaseThenCloseAndReturn "draw.cleanup" "head" "rng" failureStatus))
          (.bind "draw.value" (.builtin .drawValue [.var "draw.result"])
            (.effect (.builtin .storeValue [.var "cell", .var "draw.value"])
              (.effect (.builtin .storeNext [.var "cell", .var "head"])
                (.seq (.assign "head" (.var "cell"))
                  (.assign "remaining"
                    (.binary .u32Sub (.var "remaining") (.u32Lit 1))))))))))

private def writeLoop (total : String) : Stmt :=
  .local "pending" .bytes (.builtin .decimal [.var total])
    (.whileDo (positive (.builtin .bytesLength [.var "pending"]))
      (.bind "write.remaining" (.builtin .bytesLength [.var "pending"])
        (.bind "accepted" (.builtin .stdoutWrite [.var "pending"])
          (.ite (isFalse (positive (.var "accepted")))
            (.return (.i32Lit 1))
            (.ite (isFalse (.binary .i64Ule (.var "accepted")
                (.var "write.remaining")))
              (.return (.i32Lit 1))
              (.assign "pending"
                (.builtin .bytesDrop [.var "pending", .var "accepted"]))))))
      (.return (.i32Lit 0)))

private def sumAndOutput : Stmt :=
  .local "total" .i64 (.i64Lit 0)
    (.local "cursor" .ptr (.var "head")
      (.whileDo (notNull "cursor")
        (.bind "value" (.builtin .loadValue [.var "cursor"])
          (.bind "wide" (.unary .i32ToI64 (.var "value"))
            (.seq (.assign "total" (.binary .i64Add (.var "total") (.var "wide")))
              (.bind "next" (.builtin .loadNext [.var "cursor"])
                (.assign "cursor" (.var "next"))))))
        (releaseAndContinue "sum.cleanup" "head" (writeLoop "total"))))

private def launchBody : Stmt :=
  .local "head" .ptr .null
    (.bind "rng" (.builtin .rngOpen [])
      (.ite (.unary .i32LtZero (.var "rng"))
        (.return (.i32Lit 1))
        (.local "remaining" .u32 (.var "count")
          (.whileDo (u32Nonzero "remaining")
            (buildLoop 1)
            (.bind "close.status" (.builtin .rngClose [.var "rng"])
              (.ite (i32Nonzero "close.status")
                (releaseAndContinue "close.cleanup" "head" (.return (.i32Lit 1)))
                sumAndOutput))))))

def launchFunction : Function where
  name := "random_sum"
  params := [("count", .u32)]
  result := .i32
  body := launchBody

def program : Program where
  entry := "random_sum"
  functions := [launchFunction]

def scriptedDraws (values : List Int32) : List DrawReply :=
  values.map DrawReply.ok

def defaultTestScript (values : List Int32) : Script :=
  { drawReplies := scriptedDraws values }

end Gnosis.Language.RandomSum
