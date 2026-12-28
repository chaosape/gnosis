import Libraries.Api.Clauses

/-! Library clauses for the initial service bundle. All arguments are
trees. This module depends on neither the interpreter nor the verifier. -/

namespace Gnosis.Libraries.Services

open Logic.HigherOrder
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Object Api

abbrev relations : List (List (Ty signature.arity)) :=
  List.replicate 18 [U]

def lookupSlot : Slot relations [U] := .here
def updateValueSlot : Slot relations [U] := .there .here
def updateNextSlot : Slot relations [U] := .there (.there .here)
def removeSlot : Slot relations [U] := .there (.there (.there .here))
def takeSlot : Slot relations [U] := .there (.there (.there (.there .here)))
def openStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there .here))))
def allocStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there .here)))))
def drawStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there .here))))))
def storeValueStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there .here)))))))
def storeNextStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
def loadValueStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
def loadNextStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))
def releaseStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))
def closeStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))
def writeStepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))))
def stepSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))))
def traceSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))))))
def appendSlot : Slot relations [U] :=
  .there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))))))

def leaf {G : Scope} : Expr G := .leaf
def fork {G : Scope} (l r : Expr G) : Expr G := .fork l r
def quote {G : Scope} (d : Data) : Expr G := .lit d

def pair {G : List (Ty signature.arity)}
    (left right : Expr G) : Expr G :=
  fork left right

def pack2 {G : List (Ty signature.arity)}
    (a b : Expr G) : Expr G :=
  pair a b

def pack3 {G : List (Ty signature.arity)}
    (a b c : Expr G) : Expr G :=
  pair a (pair b c)

def pack4 {G : List (Ty signature.arity)}
    (a b c d : Expr G) : Expr G :=
  pair a (pair b (pair c d))

def stateTerm {G : List (Ty signature.arity)}
    (heap used next rng out : Expr G) : Expr G :=
  pair heap (pair used (pair next (pair rng out)))

def some {G : List (Ty signature.arity)}
    (value : Expr G) : Expr G :=
  pair leaf value

def nil {G : List (Ty signature.arity)} : Expr G := leaf
def cons {G : List (Ty signature.arity)}
    (head tail : Expr G) : Expr G := fork head tail

def rawNode {G : List (Ty signature.arity)} : Expr G := leaf

def valueNode {G : List (Ty signature.arity)}
    (value : Expr G) : Expr G :=
  pair leaf value

def readyNode {G : List (Ty signature.arity)}
    (value next : Expr G) : Expr G :=
  pair (pair leaf leaf) (pair value next)

def nonnegativeInt {G : List (Ty signature.arity)}
    (magnitude : Expr G) : Expr G :=
  pair leaf magnitude

def negativeInt {G : List (Ty signature.arity)}
    (magnitude : Expr G) : Expr G :=
  pair (pair leaf leaf) magnitude

def tagTerm {G : List (Ty signature.arity)} (tag : Nat) :
    Expr G := quote (Gnosis.Libraries.Object.tagCode tag)

def event {G : List (Ty signature.arity)} (tag : Nat)
    (payload : Expr G) : Expr G :=
  pair (tagTerm tag) payload

def v0 {G : List (Ty signature.arity)} : Expr (U :: G) := .var .here
def v1 {G : List (Ty signature.arity)} : Expr (U :: U :: G) :=
  .var (.there .here)
def v2 {G : List (Ty signature.arity)} : Expr (U :: U :: U :: G) :=
  .var (.there (.there .here))
def v3 {G : List (Ty signature.arity)} : Expr (U :: U :: U :: U :: G) :=
  .var (.there (.there (.there .here)))
def v4 {G : List (Ty signature.arity)} :
    Expr (U :: U :: U :: U :: U :: G) :=
  .var (.there (.there (.there (.there .here))))
def v5 {G : List (Ty signature.arity)} :
    Expr (U :: U :: U :: U :: U :: U :: G) :=
  .var (.there (.there (.there (.there (.there .here)))))
def v6 {G : List (Ty signature.arity)} :
    Expr (U :: U :: U :: U :: U :: U :: U :: G) :=
  .var (.there (.there (.there (.there (.there (.there .here))))))
def v7 {G : List (Ty signature.arity)} :
    Expr (U :: U :: U :: U :: U :: U :: U :: U :: G) :=
  .var (.there (.there (.there (.there (.there (.there (.there .here)))))))
def v8 {G : List (Ty signature.arity)} :
    Expr (U :: U :: U :: U :: U :: U :: U :: U :: U :: G) :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
def v9 {G : List (Ty signature.arity)} :
    Expr
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G) :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
def v10 {G : List (Ty signature.arity)} :
    Expr
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G) :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))
def v11 {G : List (Ty signature.arity)} :
    Expr
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G) :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))

def exists3 {G : Scope} (body : Body relations (U :: U :: U :: G)) : Body relations G :=
  .someValue (.someValue (.someValue body))

def exists4 {G : Scope} (body : Body relations (U :: U :: U :: U :: G)) : Body relations G :=
  .someValue (.someValue (.someValue (.someValue body)))

def exists5 {G : Scope} (body : Body relations (U :: U :: U :: U :: U :: G)) : Body relations G :=
  .someValue (.someValue (.someValue (.someValue (.someValue body))))

def exists6 {G : Scope} (body : Body relations (U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  .someValue (.someValue (.someValue (.someValue (.someValue (.someValue body)))))

def exists7 {G : Scope} (body : Body relations (U :: U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  .someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue body))))))

def exists8 {G : Scope} (body : Body relations (U :: U :: U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  .someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue body)))))))

def exists9 {G : Scope} (body : Body relations (U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  .someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue body))))))))

def exists11 {G : Scope} (body : Body relations (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  .someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue (.someValue body))))))))))

/-- A successful lookup of an entry in the encoded heap. -/
def lookupBody : Body relations [U] :=
  let head : Body relations [U] :=
    exists4
      (Body.both
        (Body.equal v4 (pack3 v3 v2 v1))
        (Body.both
          (Body.equal v3 (cons (pair v2 v1) v0))
          Body.yes))
  let rest : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6 (pack3 v5 v4 v3))
        (Body.both
          (Body.equal v5 (cons (pair v2 v1) v0))
          (Body.call lookupSlot (pack3 v0 v4 v3))))
  Body.either head rest

def updateValueBody : Body relations [U] :=
  let head : Body relations [U] :=
    exists5
      (Body.both
        (Body.equal v5 (pack4 v4 v3 v2 v1))
        (Body.both
          (Body.equal v4 (cons (pair v3 rawNode) v0))
          (Body.equal v1 (cons (pair v3 (valueNode v2)) v0))))
  let rest : Body relations [U] :=
    exists8
      (Body.both
        (Body.equal v8 (pack4 v7 v6 v5 v4))
        (Body.both
          (Body.equal v7 (cons (pair v3 v2) v1))
          (Body.both
            (Body.equal v4 (cons (pair v3 v2) v0))
            (Body.call updateValueSlot (pack4 v1 v6 v5 v0)))))
  Body.either head rest

def updateNextBody : Body relations [U] :=
  let head : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6 (pack4 v5 v4 v3 v2))
        (Body.both
          (Body.equal v5 (cons (pair v4 (valueNode v1)) v0))
          (Body.equal v2 (cons (pair v4 (readyNode v1 v3)) v0))))
  let rest : Body relations [U] :=
    exists8
      (Body.both
        (Body.equal v8 (pack4 v7 v6 v5 v4))
        (Body.both
          (Body.equal v7 (cons (pair v3 v2) v1))
          (Body.both
            (Body.equal v4 (cons (pair v3 v2) v0))
            (Body.call updateNextSlot (pack4 v1 v6 v5 v0)))))
  Body.either head rest

def removeBody : Body relations [U] :=
  let head : Body relations [U] :=
    exists5
      (Body.both
        (Body.equal v5 (pack3 v4 v3 v2))
        (Body.both
          (Body.equal v4 (cons (pair v3 v1) v0))
          (Body.equal v2 v0)))
  let rest : Body relations [U] :=
    exists7
      (Body.both
        (Body.equal v7 (pack3 v6 v5 v4))
        (Body.both
          (Body.equal v6 (cons (pair v3 v2) v1))
          (Body.both
            (Body.equal v4 (cons (pair v3 v2) v0))
            (Body.call removeSlot (pack3 v1 v5 v0)))))
  Body.either head rest

def takeBody : Body relations [U] :=
  let empty : Body relations [U] :=
    exists3
      (Body.both
        (Body.equal v3 (pack3 v2 v1 v0))
        (Body.both
          (Body.equal v1 nil)
          (Body.equal v0 nil)))
  let next : Body relations [U] :=
    exists7
      (Body.both
        (Body.equal v7 (pack3 v6 v5 v4))
        (Body.both
          (Body.equal v6 (cons v3 v2))
          (Body.both
            (Body.equal v5 (cons leaf v1))
            (Body.both
              (Body.equal v4 (cons v3 v0))
              (Body.call takeSlot (pack3 v2 v1 v0))))))
  Body.either empty next

def appendBody : Body relations [U] :=
  let empty : Body relations [U] :=
    exists3
      (Body.both
        (Body.equal v3 (pack3 v2 v1 v0))
        (Body.both
          (Body.equal v2 nil)
          (Body.equal v0 v1)))
  let next : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6 (pack3 v5 v4 v3))
        (Body.both
          (Body.equal v5 (cons v2 v1))
          (Body.both
            (Body.equal v3 (cons v2 v0))
            (Body.call appendSlot (pack3 v1 v4 v0)))))
  Body.either empty next

def openStepBody : Body relations [U] :=
  let success : Body relations [U] :=
    exists5
      (Body.both
        (Body.equal v5
          (pack3 (stateTerm v4 v3 v2 nil v1)
            (event 0 (pair (nonnegativeInt v0)
              (some (nonnegativeInt v0))))
            (stateTerm v4 v3 v2 (some (nonnegativeInt v0)) v1)))
        Body.yes)
  let failure : Body relations [U] :=
    exists5
      (Body.both
        (Body.equal v5
          (pack3 (stateTerm v4 v3 v2 nil v1)
            (event 0 (pair (negativeInt v0) nil))
            (stateTerm v4 v3 v2 nil v1)))
        Body.yes)
  Body.either success failure

def allocStepBody : Body relations [U] :=
  let failure : Body relations [U] :=
    exists5
      (Body.equal v5
        (pack3 (stateTerm v4 v3 v2 v1 v0)
          (event 1 nil)
          (stateTerm v4 v3 v2 v1 v0)))
  let success : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6
          (pack3 (stateTerm v5 v4 v3 v2 v1)
            (event 1 (some v0))
            (stateTerm (cons (pair v0 rawNode) v5)
              (cons v0 v4) (fork leaf v3) v2 v1)))
        (Body.equal v0 v3))
  Body.either failure success

def drawStepBody : Body relations [U] :=
  exists6
    (Body.equal v6
      (pack3 (stateTerm v5 v4 v3 (some v1) v2)
        (event 2 (pair v1 v0))
        (stateTerm v5 v4 v3 (some v1) v2)))

def storeValueStepBody : Body relations [U] :=
  exists8
    (Body.both
      (Body.equal v8
        (pack3 (stateTerm v7 v6 v5 v4 v3)
          (event 3 (pair v2 v1))
          (stateTerm v0 v6 v5 v4 v3)))
      (Body.call updateValueSlot (pack4 v7 v2 v1 v0)))

def storeNextStepBody : Body relations [U] :=
  exists8
    (Body.both
      (Body.equal v8
        (pack3 (stateTerm v7 v6 v5 v4 v3)
          (event 4 (pair v2 v1))
          (stateTerm v0 v6 v5 v4 v3)))
      (Body.call updateNextSlot (pack4 v7 v2 v1 v0)))

def loadValueStepBody : Body relations [U] :=
  let valueField : Body relations [U] :=
    exists7
      (Body.both
        (Body.equal v7
          (pack3 (stateTerm v6 v5 v4 v3 v2)
            (event 5 (pair v1 v0))
            (stateTerm v6 v5 v4 v3 v2)))
        (Body.call lookupSlot (pack3 v6 v1 (valueNode v0))))
  let readyField : Body relations [U] :=
    exists8
      (Body.both
        (Body.equal v8
          (pack3 (stateTerm v7 v6 v5 v4 v2)
            (event 5 (pair v3 v0))
            (stateTerm v7 v6 v5 v4 v2)))
        (Body.call lookupSlot (pack3 v7 v3 (readyNode v0 v1))))
  Body.either valueField readyField

def loadNextStepBody : Body relations [U] :=
  exists8
    (Body.both
      (Body.equal v8
        (pack3 (stateTerm v7 v6 v5 v4 v2)
          (event 6 (pair v3 v1))
          (stateTerm v7 v6 v5 v4 v2)))
      (Body.call lookupSlot (pack3 v7 v3 (readyNode v0 v1))))

def releaseStepBody : Body relations [U] :=
  exists7
    (Body.both
      (Body.equal v7
        (pack3 (stateTerm v6 v5 v4 v3 v2)
          (event 7 v1)
          (stateTerm v0 v5 v4 v3 v2)))
      (Body.call removeSlot (pack3 v6 v1 v0)))

def closeStepBody : Body relations [U] :=
  exists6
    (Body.equal v6
      (pack3 (stateTerm v5 v4 v3 (some v1) v2)
        (event 8 (pair v1 v0))
        (stateTerm v5 v4 v3 nil v2)))

def writeStepBody : Body relations [U] :=
  let accepted : Body relations [U] :=
    exists11
      (Body.both
        (Body.equal v11
          (pack3 (stateTerm v10 v9 v8 v7 v6)
            (event 9 (pair v4 (nonnegativeInt v5)))
            (stateTerm v10 v9 v8 v7 v2)))
        (Body.both
          (Body.equal v4 (cons v1 v0))
          (Body.both
            (Body.call takeSlot (pack3 v4 v5 v3))
            (Body.call appendSlot (pack3 v6 v3 v2)))))
  let zero : Body relations [U] :=
    exists9
      (Body.both
        (Body.equal v9
          (pack3 (stateTerm v8 v7 v6 v5 v4)
            (event 9 (pair v2 (negativeInt v3)))
            (stateTerm v8 v7 v6 v5 v4)))
        (Body.equal v2 (cons v1 v0)))
  Body.either accepted zero

def stepBody : Body relations [U] :=
  let q := v0
  Body.either (Body.call openStepSlot q)
    (Body.either (Body.call allocStepSlot q)
      (Body.either (Body.call drawStepSlot q)
        (Body.either (Body.call storeValueStepSlot q)
          (Body.either (Body.call storeNextStepSlot q)
            (Body.either (Body.call loadValueStepSlot q)
              (Body.either (Body.call loadNextStepSlot q)
                (Body.either (Body.call releaseStepSlot q)
                  (Body.either (Body.call closeStepSlot q)
                    (Body.call writeStepSlot q)))))))))

def traceBody : Body relations [U] :=
  let empty : Body relations [U] :=
    exists3
      (Body.both
        (Body.equal v3 (pack3 v2 v1 v0))
        (Body.both
          (Body.equal v1 nil)
          (Body.equal v0 v2)))
  let next : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6 (pack3 v5 v4 v3))
        (Body.both
          (Body.equal v4 (cons v2 v1))
          (Body.both
            (Body.call stepSlot (pack3 v5 v2 v0))
            (Body.call traceSlot (pack3 v0 v1 v3)))))
  Body.either empty next

def equation : {G : Scope} -> Slot relations G -> Body relations G
  | _, .here => lookupBody
  | _, .there rest1 =>
      match rest1 with
      | .here => updateValueBody
      | .there rest2 =>
          match rest2 with
          | .here => updateNextBody
          | .there rest3 =>
              match rest3 with
              | .here => removeBody
              | .there rest4 =>
                  match rest4 with
                  | .here => takeBody
                  | .there rest5 =>
                      match rest5 with
                      | .here => openStepBody
                      | .there rest6 =>
                          match rest6 with
                          | .here => allocStepBody
                          | .there rest7 =>
                              match rest7 with
                              | .here => drawStepBody
                              | .there rest8 =>
                                  match rest8 with
                                  | .here => storeValueStepBody
                                  | .there rest9 =>
                                      match rest9 with
                                      | .here => storeNextStepBody
                                      | .there rest10 =>
                                          match rest10 with
                                          | .here => loadValueStepBody
                                          | .there rest11 =>
                                              match rest11 with
                                              | .here => loadNextStepBody
                                              | .there rest12 =>
                                                  match rest12 with
                                                  | .here => releaseStepBody
                                                  | .there rest13 =>
                                                      match rest13 with
                                                      | .here => closeStepBody
                                                      | .there rest14 =>
                                                          match rest14 with
                                                          | .here => writeStepBody
                                                          | .there rest15 =>
                                                              match rest15 with
                                                              | .here => stepBody
                                                              | .there rest16 =>
                                                                  match rest16 with
                                                                  | .here => traceBody
                                                                  | .there rest17 =>
                                                                      match rest17 with
                                                                      | .here => appendBody
                                                                      | .there impossible => nomatch impossible

def program : Api.Program relations := { body := equation }

end Gnosis.Libraries.Services
