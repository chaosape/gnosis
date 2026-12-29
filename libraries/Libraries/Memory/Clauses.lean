import Libraries.Memory.Operations

namespace Gnosis.Libraries.Memory

namespace Allocator

open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 pack3 pack4)

abbrev extra : Api.Slots := List.replicate 8 [U]
abbrev slots : Api.Slots := signatureSlots ++ extra
def overwrite : Slot slots [U] := .here
def plusSlot : Slot slots [U] := .there .here
def timesSlot : Slot slots [U] := .there (.there .here)
def sizeSlot : Slot slots [U] := .there (.there (.there .here))
def issueSlot : Slot slots [U] := .there (.there (.there (.there .here)))
def editSlot : Slot slots [U] := .there (.there (.there (.there (.there .here))))
def fetchSlot : Slot slots [U] := .there (.there (.there (.there (.there (.there .here)))))
def stepSlot : Slot slots [U] := .there (.there (.there (.there (.there (.there (.there .here))))))
def traceSlot : Slot slots [U] := .there (.there (.there (.there (.there (.there (.there (.there .here)))))))

abbrev extend : Nat -> Scope
  | 0 => [U]
  | n+1 => U :: extend n

def hide {R : Api.Slots} : (n : Nat) -> Body R (extend n) -> Body R [U]
  | 0, a => a
  | n+1, a => hide n (.someValue a)

def succ {G : Scope} (x : Expr G) : Expr G := .fork .leaf x
def pairResult {G : Scope} (h id : Expr G) : Expr G := .fork h (.fork .leaf (.fork id .leaf))

def plusBody : Body slots [U] :=
  .either (hide 1 (.equal v1 (pack3 .leaf v0 v0)))
    (hide 3 (.both (.equal v3 (pack3 (succ v2) v1 (succ v0)))
      (.call plusSlot (pack3 v2 v1 v0))))

def timesBody : Body slots [U] :=
  .either (hide 1 (.equal v1 (pack3 .leaf v0 .leaf)))
    (hide 4 (.both (.equal v4 (pack3 (succ v3) v2 v1))
      (.both (.call timesSlot (pack3 v3 v2 v0))
        (.call plusSlot (pack3 v0 v2 v1)))))

/- size(limit, old, n, pad, out) copies a prefix then pads at end.
The limit and n decrease together. No clause can overrun the limit. -/
def sizeBody : Body slots [U] :=
  .either (hide 3 (.equal v3 (pack4 v2 v1 .leaf (.fork v0 .leaf))))
    (.either (hide 6 (.both
      (.equal v6 (pack4 (succ v5) (.fork v4 v3) (succ v2) (.fork v1 (.fork v4 v0))))
      (.call sizeSlot (pack4 v5 v3 v2 (.fork v1 v0)))))
      (hide 4 (.both
        (.equal v4 (pack4 (succ v3) .leaf (succ v2) (.fork v1 (.fork v1 v0))))
        (.call sizeSlot (pack4 v3 .leaf v2 (.fork v1 v0))))))

/- Every entry, including a tombstone, contributes to the new identity. -/
def issueBody : Body slots [U] :=
  .either (hide 1 (.equal v1 (pack4 .leaf v0 (succ .leaf) (.fork (succ v0) .leaf))))
    (hide 5 (.both (.equal v5 (pack4 (.fork v4 v3) v2 (succ v1) (.fork v4 v0)))
      (.call issueSlot (pack4 v3 v2 v1 v0))))

/- edit(table, identity, old, replacement, result) selects one live
entry at a positive index. The replacement can be a tombstone. -/
def editBody : Body slots [U] :=
  .either (hide 3 (.equal v3 (pack4 (.fork (succ v2) v1) (succ .leaf) v2
      (.fork v0 (.fork v0 v1)))))
    (hide 6 (.both (.equal v6 (pack4 (.fork v5 v4) (succ v3) v2
      (.fork v1 (.fork v5 v0))))
      (.call editSlot (pack4 v4 v3 v2 (.fork v1 v0)))))

/- Reads reject uninitialized positions even if they encode no data. -/
def fetchBody : Body slots [U] :=
  .either (hide 1 (.equal v1 (pack4 v0 .leaf .leaf .leaf)))
    (.either (hide 4 (.both
      (.equal v4 (pack4 (.fork (succ v3) v2) .leaf (succ v1) (.fork v3 v0)))
      (.call fetchSlot (pack4 v2 .leaf v1 v0))))
      (hide 5 (.both
        (.equal v5 (pack4 (.fork v4 v3) (succ v2) v1 v0))
        (.call fetchSlot (pack4 v3 v2 v1 v0)))))

def mallocBody : Body slots [U] := hide 6
  (.both (.equal v6 (pack4 v5 v4 (Services.event 0 v3) (pairResult v2 v1)))
    (.both (.call sizeSlot (pack4 v5 .leaf v3 (.fork .leaf v0)))
      (.call issueSlot (pack4 v4 v0 v1 v2))))

def callocBody : Body slots [U] := hide 8
  (.both (.equal v8 (pack4 v7 v6 (Services.event 1 (.fork v5 v4)) (pairResult v3 v2)))
    (.both (.call timesSlot (pack3 v5 v4 v1))
      (.both (.call sizeSlot (pack4 v7 .leaf v1 (.fork (succ .leaf) v0)))
        (.call issueSlot (pack4 v6 v0 v2 v3)))))

def freeBody : Body slots [U] := hide 5
  (.both (.equal v5 (pack4 v4 v3 (Services.event 2 (.fork v2 .leaf)) (.fork v1 .leaf)))
    (.call editSlot (pack4 v3 v2 v0 (.fork .leaf v1))))

def reallocBody : Body slots [U] := hide 9
  (.both (.equal v9 (pack4 v8 v7 (Services.event 3 (.fork (.fork v6 .leaf) v5))
      (pairResult v4 v3)))
    (.both (.call editSlot (pack4 v7 v6 v2 (.fork .leaf v1)))
      (.both (.call sizeSlot (pack4 v8 v2 v5 (.fork .leaf v0)))
        (.call issueSlot (pack4 v1 v0 v3 v4)))))

def readBody : Body slots [U] := hide 8
  (.both (.equal v8 (pack4 v7 v6 (Services.event 4 (.fork (.fork v5 v4) v3))
      (.fork v6 (Services.event 1 v2))))
    (.both (.call editSlot (pack4 v6 v5 v1 (.fork .leaf v0)))
      (.call fetchSlot (pack4 v1 v4 v3 v2))))

def writeBody : Body slots [U] := hide 8
  (.both (.equal v8 (pack4 v7 v6 (Services.event 5 (.fork (.fork v5 v4) v3))
      (.fork v2 .leaf)))
    (.both (.call editSlot (pack4 v6 v5 v1 (.fork (succ v0) v2)))
      (.call overwrite (pack4 v1 v4 v3 v0))))

def stepBody : Body slots [U] :=
  .either mallocBody (.either callocBody (.either freeBody
    (.either reallocBody (.either readBody writeBody))))

def traceBody : Body slots [U] :=
  .either (hide 2 (.equal v2 (pack4 v1 v0 .leaf v0)))
    (hide 7 (.both (.equal v7 (pack4 v6 v5 (.fork (.fork v4 v3) v2) v1))
      (.both (.call stepSlot (pack4 v6 v5 v4 (.fork v0 v3)))
        (.call traceSlot (pack4 v6 v0 v2 v1)))))

def clause : {G : Scope} -> Slot slots G -> Body slots G
  | _, .here => patchBody.map (Slots.left extra)
  | _, .there .here => plusBody
  | _, .there (.there .here) => timesBody
  | _, .there (.there (.there .here)) => sizeBody
  | _, .there (.there (.there (.there .here))) => issueBody
  | _, .there (.there (.there (.there (.there .here)))) => editBody
  | _, .there (.there (.there (.there (.there (.there .here))))) => fetchBody
  | _, .there (.there (.there (.there (.there (.there (.there .here)))))) => stepBody
  | _, .there (.there (.there (.there (.there (.there (.there (.there .here))))))) => traceBody
  | _, .there (.there (.there (.there (.there (.there (.there (.there (.there (i))))))))) => nomatch i

def theory : Api.Program slots := {body := clause}

theorem includesPatch : Api.Preserves Memory.program theory (Slots.left extra) := by
  intro G i
  cases i with
  | here => rfl
  | there i => nomatch i

theorem overwrite_iff (d : Data) :
    Holds theory overwrite d <-> Holds Memory.program patchSlot d := by
  rw [<- Api.adequate, <- Api.adequate]
  exact Api.transport includesPatch patchSlot d

end Allocator

end Gnosis.Libraries.Memory
