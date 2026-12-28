import Logic.Reasoning.Specification.Indexed.Reuse

/-! A position is a path, not a search by value. Repeated entries of
one type stay distinct. Scope and entry elements can have any encoding. -/

namespace Logic.Reasoning.Specification.Indexed.Lookup
open Higher.Horn Higher.Horn.Algebra BinderTrial

variable {X : Type} [Algebra X]
def atIndex (g i s : X) := pair g (pair i s)
def up (i : X) := fork (leaf 1) i

def program : Program :=
  let first : Program := .bind (.bind
    (.head (atIndex (fork (.var 1) (.var 0)) (leaf 0) (.var 1))))
  let later : Program := .bind (.bind (.bind (.bind
    (.need (atIndex (.var 2) (.var 1) (.var 0))
      (.head (atIndex (fork (.var 3) (.var 2)) (up (.var 1)) (.var 0)))))))
  .alt first later

inductive Entry : Bits -> Bits -> Bits -> Prop where
  | head (s g) : Entry (fork s g) (leaf 0) s
  | tail (t) {g i s} : Entry g i s -> Entry (fork t g) (up i) s

def position (g i s : Bits) := ask program (atIndex g i s)

theorem entry_iff {m : RMode} {g i s : Bits} :
    Higher.Derives m [] (position g i s) <-> Entry g i s := by
  constructor
  next =>
    intro h
    let meaning : Bits -> Prop
      | .pair t (.pair w k) => Entry t w k
      | _ => False
    have closed : Closed program meaning := And.intro Entry.head
      (fun t _ _ _ p => Entry.tail t p)
    exact sound closed h
  next =>
    intro h
    have laws := groundRules program m (V := []) []
    induction h with
    | head s g => exact laws.1 s g
    | tail t _ ih => exact laws.2 t _ _ _ ih

end Logic.Reasoning.Specification.Indexed.Lookup
