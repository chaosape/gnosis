import Logic.Reasoning.Higher.Examples
import Logic.Reasoning.Higher.Format
import Logic.Reasoning.Specification.Propositional.Internal.ListInduction

/-! Produce independently replayable fixtures in a caller-supplied
directory. Raw malformed inputs are constructed before serialization. -/

namespace Logic.Reasoning.Higher.Files

open BinderTrial Examples Wire Wire.Raw

-- The invalid variant has a correctly shaped invariant family but
-- attempts to use the second obligation as an unproved hypothesis.
def stepTree (skipSecond : Bool) : Tree [] :=
  let A : Formula [.name] := .eq x (.atom 0)
  let B : Formula [.name] := .eq (.app constant (.atom 0)) (.atom 0)
  let C : Formula [fn] := .eq (.app f (.atom 0)) (.atom 0)
  let l : Formula [] := .all .name (.imp (.disj A B) A)
  let r : Formula [] := .all fn (.imp C C)
  .pair l (.conj r truth)
    (.allI .name (.imp (.disj A B) A)
      (.introImp (.disj A B) A (.casesOnSum A B A (.hyp (.disj A B)) (.hyp A)
        (.replace .name (.app constant (.atom 0)) x
          (.eq (.var (.head Ty.name)) (.atom 0))
          (.beta .name .name (.var (.tail Ty.name (.head Ty.name))) (.atom 0)) (.hyp B)))))
    (.pair r truth (if skipSecond then .hyp r else .allI fn (.imp C C) (.introImp C C (.hyp C)))
      (.introImp .bot .bot (.hyp .bot)))

def conclusion := entails (point .least Examples.block) (family I)

def mutualTree (skipSecond : Bool) : Tree [] :=
  .applyImp (entails (equations Examples.block (family I)) (family I)) conclusion
    (.principle (.induction Examples.block I)) (stepTree skipSecond)

def coconclusion := entails (family J) (point .greatest Examples.block)

def costepTree : Tree [] :=
  let A : Formula [.name] := .eq x (.atom 0)
  let L : Formula [] := .all .name (.imp truth (.disj A truth))
  let R : Formula [] := .all fn (.imp truth truth)
  .pair L (.conj R truth)
    (.allI .name (.imp truth (.disj A truth))
      (.introImp truth (.disj A truth) (.inr A truth (.hyp truth))))
    (.pair R truth (.allI fn (.imp truth truth) (.introImp truth truth (.hyp truth)))
      (.introImp .bot .bot (.hyp .bot)))

def cotree : Tree [] :=
  .applyImp (entails (family J) (equations Examples.block (family J))) coconclusion
    (.principle (.coinduction Examples.block J)) costepTree

def base : Claim := .mk .free [.name] [] (.eq x x)
def finalClaim : Claim := .mk .free [] [] (.eq (.atom 2) (.atom 2))

def useBase (n : Nat) (expected args : Raw) (selfRef : Bool := false) : Raw :=
  let entry := pair base.encode (pair (if selfRef then refs else num 0)
    (tree (V := [.name]) (.same .name x)))
  pair (pair entry (num 0)) (pair refs (tree (.hyp finalClaim.goal)))
where
  refs := pair (pair (num n) (pair expected args)) (num 0)

-- Replay a real instance of the reusable-zone definition. Each branch
-- projects the one fold law and supplies the exact existential witnesses.
namespace Data
open Horn Horn.Algebra Specification.Propositional.Internal

def introList (x : Code []) (child : Tree []) : Tree [] :=
  let body := equations (Horn.block boxedLists) (point .least (Horn.block boxedLists)) _ selfSlot
  let rule := Formula.imp body (query boxedLists v0)
  .applyImp (instanceAt body x) (query boxedLists x)
    (.allE dataTy rule x
      (.first (.all dataTy rule) (.imp .bot .bot) (.principle (.fold .least (Horn.block boxedLists)))))
    child

def branch (t : Code []) : Formula [dataTy] :=
  .ex dataTy (.conj (query boxedLists v0)
    (.eq (up (up t)) (pushF (box (up v0)) v0)))

def emptyList : Tree [] :=
  introList tip (.inl (.eq (tip : Code []) tip) (.ex dataTy (branch tip)) (.same dataTy tip))

def single (head : Code []) : Tree [] :=
  let t := pushF head tip
  introList t (.inr (.eq t tip) (.ex dataTy (branch t))
    (.exI dataTy (branch t) unitF
      (.exI dataTy (.conj (query boxedLists v0)
        (.eq (up t) (pushF (box unitF) v0))) tip
        (.pair (query boxedLists tip) (.eq t (pushF (box unitF) tip)) emptyList
          (.same dataTy t)))))

def dataClaim (head : Code []) : Claim :=
  .mk .free [] [] (query boxedLists (pushF head tip))

end Data

open Specification.Propositional.Internal (box unitF)

def fixtures : List (Prod String Raw) :=
  let args := pair (term (V := []) (.atom 2)) (num 0)
  let declaration := Principle.induction Examples.block I
  let missing := pair (num 3) (pair (seq ty slots)
    (pair (Wire.block Examples.block) (invariants (S := [.name]) (.cons (.eq x (.atom 0)) .nil))))
  [("generic-claim", (Claim.mk .free [] [] genericFresh).encode),
   ("generic", direct genericTree),
   ("boxed-claim", (Data.dataClaim (box unitF)).encode),
   ("boxed", direct (Data.single (box unitF))),
   ("unboxed-claim", (Data.dataClaim unitF).encode),
   ("unboxed", direct (Data.single unitF)),
   ("mutual-claim", (Claim.mk .free [] [] conclusion).encode),
   ("mutual", direct (mutualTree false)),
   ("skipped", direct (mutualTree true)),
   ("coinduction-claim", (Claim.mk .free [] [] coconclusion).encode),
   ("coinduction", direct cotree),
   ("rule-claim", (Claim.mk .free [] [] declaration.law).encode),
   ("rule", direct (V := []) (.principle declaration)),
   ("missing", pair (num 0) (pair (num 0) (pair (num 22) missing))),
   ("ref-claim", finalClaim.encode),
   ("ref", useBase 0 base.encode args),
   ("stale", useBase 0 finalClaim.encode args),
   ("cycle", useBase 0 base.encode args true),
   ("wrong-index", useBase 1 base.encode args),
   ("wrong-sort", useBase 0 base.encode (pair (term (V := []) (.lam x)) (num 0))),
   ("unbound", useBase 0 base.encode (pair (num 0) (num 0)))]

end Logic.Reasoning.Higher.Files

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  for (name, raw) in Logic.Reasoning.Higher.Files.fixtures do
    IO.FS.writeFile (dir ++ "/" ++ name ++ ".txt")
      (Logic.Reasoning.Higher.Wire.render (Logic.Reasoning.Higher.Wire.emit raw []) ++ "\n")
