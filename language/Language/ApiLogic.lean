import Libraries.Api.Services
import Language.ApiCode

/-! SL view of the library service bundle. Keep the allocation and draw
presentations from the original direct proofs as independent checks on
the compiled clauses. -/

namespace Gnosis.Language.ApiLogic

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries.Object (Data)

abbrev signature := Gnosis.Libraries.Object.signature
abbrev U := Gnosis.Libraries.Object.U

def leaf {G : List (Ty signature.arity)} : Term signature G U :=
  Gnosis.Libraries.Object.leaf

def fork {G : List (Ty signature.arity)}
    (left right : Term signature G U) : Term signature G U :=
  Gnosis.Libraries.Object.fork left right

def quote {G : List (Ty signature.arity)} (value : Data) :
    Term signature G U :=
  Gnosis.Libraries.Object.quote value

def pair {G : List (Ty signature.arity)}
    (left right : Term signature G U) : Term signature G U :=
  fork left right

def pack2 {G : List (Ty signature.arity)}
    (a b : Term signature G U) : Term signature G U :=
  pair a b

def pack3 {G : List (Ty signature.arity)}
    (a b c : Term signature G U) : Term signature G U :=
  pair a (pair b c)

def pack4 {G : List (Ty signature.arity)}
    (a b c d : Term signature G U) : Term signature G U :=
  pair a (pair b (pair c d))

def stateTerm {G : List (Ty signature.arity)}
    (heap used next rng out : Term signature G U) : Term signature G U :=
  pair heap (pair used (pair next (pair rng out)))

def some {G : List (Ty signature.arity)}
    (value : Term signature G U) : Term signature G U :=
  pair leaf value

def nil {G : List (Ty signature.arity)} : Term signature G U := leaf
def cons {G : List (Ty signature.arity)}
    (head tail : Term signature G U) : Term signature G U := fork head tail

def rawNode {G : List (Ty signature.arity)} : Term signature G U := leaf

def valueNode {G : List (Ty signature.arity)}
    (value : Term signature G U) : Term signature G U :=
  pair leaf value

def readyNode {G : List (Ty signature.arity)}
    (value next : Term signature G U) : Term signature G U :=
  pair (pair leaf leaf) (pair value next)

def nonnegativeInt {G : List (Ty signature.arity)}
    (magnitude : Term signature G U) : Term signature G U :=
  pair leaf magnitude

def negativeInt {G : List (Ty signature.arity)}
    (magnitude : Term signature G U) : Term signature G U :=
  pair (pair leaf leaf) magnitude

def tagTerm {G : List (Ty signature.arity)} (tag : Nat) :
    Term signature G U := quote (Gnosis.Libraries.Object.tagCode tag)

def event {G : List (Ty signature.arity)} (tag : Nat)
    (payload : Term signature G U) : Term signature G U :=
  pair (tagTerm tag) payload

export Gnosis.Libraries.Services (relations lookupSlot updateValueSlot updateNextSlot removeSlot takeSlot openStepSlot allocStepSlot drawStepSlot storeValueStepSlot storeNextStepSlot loadValueStepSlot loadNextStepSlot releaseStepSlot closeStepSlot writeStepSlot stepSlot traceSlot appendSlot)

def v0 {G : List (Ty signature.arity)} : Term signature (U :: G) U := .var .here
def v1 {G : List (Ty signature.arity)} : Term signature (U :: U :: G) U :=
  .var (.there .here)
def v2 {G : List (Ty signature.arity)} : Term signature (U :: U :: U :: G) U :=
  .var (.there (.there .here))
def v3 {G : List (Ty signature.arity)} : Term signature (U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there .here)))
def v4 {G : List (Ty signature.arity)} :
    Term signature (U :: U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there (.there .here))))
def v5 {G : List (Ty signature.arity)} :
    Term signature (U :: U :: U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there (.there (.there .here)))))
def v6 {G : List (Ty signature.arity)} :
    Term signature (U :: U :: U :: U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there (.there (.there (.there .here))))))
def v7 {G : List (Ty signature.arity)} :
    Term signature (U :: U :: U :: U :: U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there (.there (.there (.there (.there .here)))))))
def v8 {G : List (Ty signature.arity)} :
    Term signature (U :: U :: U :: U :: U :: U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
def v9 {G : List (Ty signature.arity)} :
    Term signature
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
def v10 {G : List (Ty signature.arity)} :
    Term signature
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))
def v11 {G : List (Ty signature.arity)} :
    Term signature
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G) U :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))

def equality {N : List (Ty signature.arity)} {P G}
    (left right : Term signature G U) : Template signature N P G :=
  .fixed (.equal left right)

def truth {N : List (Ty signature.arity)} {P G} : Template signature N P G :=
  .fixed .one

def falsity {N : List (Ty signature.arity)} {P G} : Template signature N P G :=
  .fixed .zero

def guardAnd {N P G} (left right : Template signature N P G) :
    Template signature N P G :=
  .tensor left right

def choice {N P G} (left right : Template signature N P G) :
    Template signature N P G :=
  .plus left right

def exists1 {N P G} (body : Template signature N P (U :: G)) :
    Template signature N P G :=
  .ex U body

def exists2 {N P G} (body : Template signature N P (U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U body)

def exists3 {N P G} (body : Template signature N P (U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U body))

def exists4 {N P G} (body : Template signature N P (U :: U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U (.ex U body)))

def exists5 {N P G} (body : Template signature N P (U :: U :: U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U (.ex U (.ex U body))))

def exists6 {N P G}
    (body : Template signature N P (U :: U :: U :: U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U (.ex U (.ex U (.ex U body)))))

def exists7 {N P G}
    (body : Template signature N P (U :: U :: U :: U :: U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U body))))))

def exists8 {N P G}
    (body : Template signature N P (U :: U :: U :: U :: U :: U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U body)))))))

def exists9 {N P G}
    (body : Template signature N P
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U body))))))))

def exists10 {N P G}
    (body : Template signature N P
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U body)))))))))

def exists11 {N P G}
    (body : Template signature N P
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) :
    Template signature N P G :=
  .ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U (.ex U body))))))))))

def call {N G} (slot : Slot relations [U]) (term : Term signature G U) :
    Template signature N relations G :=
  .hole slot (Gnosis.Libraries.Object.unarySubstitution term)

def allocStepBody : Template signature [] relations [U] :=
  let failure : Template signature [] relations [U] :=
    exists5
      (equality v5
        (pack3 (stateTerm v4 v3 v2 v1 v0)
          (event 1 nil)
          (stateTerm v4 v3 v2 v1 v0)))
  let success : Template signature [] relations [U] :=
    exists6
      (guardAnd
        (equality v6
          (pack3 (stateTerm v5 v4 v3 v2 v1)
            (event 1 (some v0))
            (stateTerm (cons (pair v0 rawNode) v5)
              (cons v0 v4) (fork leaf v3) v2 v1)))
        (equality v0 v3))
  choice failure success

def drawStepBody : Template signature [] relations [U] :=
  exists6
    (equality v6
      (pack3 (stateTerm v5 v4 v3 (some v1) v2)
        (event 2 (pair v1 v0))
        (stateTerm v5 v4 v3 (some v1) v2)))

def lookupBody : Template signature [] relations [U] :=
  Libraries.Services.lookupBody.compile

def updateValueBody : Template signature [] relations [U] :=
  Libraries.Services.updateValueBody.compile

def updateNextBody : Template signature [] relations [U] :=
  Libraries.Services.updateNextBody.compile

def removeBody : Template signature [] relations [U] :=
  Libraries.Services.removeBody.compile

def takeBody : Template signature [] relations [U] :=
  Libraries.Services.takeBody.compile

def appendBody : Template signature [] relations [U] :=
  Libraries.Services.appendBody.compile

def openStepBody : Template signature [] relations [U] :=
  Libraries.Services.openStepBody.compile

def storeValueStepBody : Template signature [] relations [U] :=
  Libraries.Services.storeValueStepBody.compile

def storeNextStepBody : Template signature [] relations [U] :=
  Libraries.Services.storeNextStepBody.compile

def loadValueStepBody : Template signature [] relations [U] :=
  Libraries.Services.loadValueStepBody.compile

def loadNextStepBody : Template signature [] relations [U] :=
  Libraries.Services.loadNextStepBody.compile

def releaseStepBody : Template signature [] relations [U] :=
  Libraries.Services.releaseStepBody.compile

def closeStepBody : Template signature [] relations [U] :=
  Libraries.Services.closeStepBody.compile

def writeStepBody : Template signature [] relations [U] :=
  Libraries.Services.writeStepBody.compile

def stepBody : Template signature [] relations [U] :=
  Libraries.Services.stepBody.compile

def traceBody : Template signature [] relations [U] :=
  Libraries.Services.traceBody.compile

def equations : Equations signature [] relations := Libraries.Services.program.equations

theorem allocEquation : equations allocStepSlot = allocStepBody := rfl
theorem drawEquation : equations drawStepSlot = drawStepBody := rfl

theorem equationsAccepted : check equations = true := Libraries.Services.program.accepted

end Gnosis.Language.ApiLogic
