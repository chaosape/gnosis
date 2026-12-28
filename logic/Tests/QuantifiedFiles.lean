import Logic.Reasoning.Adequacy.Quantified.File

/-! Independent file fixtures, including malformed and stale inputs. -/
namespace Logic.Reasoning.Adequacy.Quantified.Fixtures

open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open File

def standard : Presentation := .mk [] []
abbrev S := standard.signature
abbrev F := Binding.Formula S [] [] []
def atom : Binding.Formula S [] [[]] [] := .pred .here Logic.HigherOrder.Term.var
def poly : F := .allPred [] (.lolli atom atom)
def unit : F := .fixed .one
def claim (m : Logic.Mode) (g : List F) (c : F) : Expected :=
  .mk standard (.mk [] m [] [] .empty g c)
def polyId (m : Logic.Mode) : Proof (claim m [] poly) := .allPredR (.lolliR .id)
def self (m : Logic.Mode) : Proof (claim m [] poly) :=
  .cut (polyId m) (.allPredL poly (.lolliL (polyId m) .id))

def repeated := claim .free [poly, poly] (.tensor poly poly)
def split : Proof repeated := .tensorR (Gamma := [poly]) (Delta := [poly]) .id .id

def generic (s : Ty S.arity) : Binding.Formula S [s] [] [] :=
  .nabla s (.head _) (.fixed (.equal (.var (A := s) .here) (.var .here)))
def shared (s : Ty S.arity) : Expected :=
  .mk standard (.mk [s] .free [] [] .empty [generic s] (generic s))
def scope (s : Ty S.arity) : Proof (shared s) :=
  Tree.blockR (allowed := .head (a := s) []) (bodies := [.fixed (.equal
    (.var (A := s) .here) (.var .here))]) (g := []) .id

def history (b : Bool) : Expected :=
  let s : Ty S.arity := .base 3
  let h : History S [s] [[s]] [s, s] := if b then
    .ordinary s (.predicate [s] (.fresh s (.head _) .empty))
    else .fresh s (.head _) (.predicate [s] (.ordinary s .empty))
  .mk standard (.mk [s] .free [[s]] [s,s] h [] (.fixed .one))

def table : Presentation :=
  .mk [1] [.mk 1 (.arrow (.param 0) (.con 0 (fun _ => .param 0)))]
def fn := Logic.HigherOrder.Term.const (S := table.signature) (G := []) 0 (fun _ => .base 2)
def funClaim : Expected :=
  let a : Binding.Formula table.signature [] [] [] := .fixed (.equal fn fn)
  .mk table (.mk [] .free [] [] .empty [a] a)

def alt : Expected := .mk table (.mk [] .free [] [] .empty [] (.fixed .one))

def dump (path : String) (name : String) (e : Expected) (t : Proof e) : IO Unit := do
  IO.FS.writeFile (path ++ "/" ++ name ++ "-claim.txt") (writeClaim e ++ "\n")
  IO.FS.writeFile (path ++ "/" ++ name ++ ".txt") (writeProof e t ++ "\n")

def raw (c : Code) := Higher.Wire.render (Higher.Wire.emit (toRaw c) [])

def generate (p : String) : IO Unit := do
  dump p "poly" (claim .free [] poly) (polyId .free)
  dump p "self" (claim .full [] poly) (self .full)
  dump p "freecut" (claim .free [] poly) (self .free)
  dump p "pair" repeated split
  dump p "name" (shared (.base 0)) (scope _)
  dump p "name2" (shared (.base 1)) (scope _)
  dump p "older" (history true) .oneR
  dump p "recent" (history false) .oneR
  dump p "unit" (claim .free [] unit) .oneR
  dump p "different" alt .oneR
  dump p "scheme" funClaim .id
  let save := fun name s => IO.FS.writeFile (p ++ "/" ++ name ++ ".txt") (s ++ "\n")
  let writeBad := fun name e code =>
    save name (raw (.pair (.nat 138) (.pair (encode e) code)))
  let g := claim .free [poly] (.tensor poly poly)
  save "dup-claim" (writeClaim g)
  writeBad "dup" g (put split)
  writeBad "wrong-variable" (shared (.base 0)) (put (scope (.base 1)))
  writeBad "unrelated" (claim .free [] unit) (put (polyId .free))
  let invalid : Code := .pair (.nat 137) (.pair (.nat 0)
    (.pair (.pair (.pair (.nat 0) (.pair (.nat 0) (.nat 0))) (.nat 0)) (put alt.claim)))
  save "invalid" (raw invalid)
  save "depth" (String.join (List.replicate 514 "0 ") ++ "1")
  save "oversize" "11111111111"
  save "trailing" (writeProof repeated split ++ " 1")
  save "truncated" ((writeProof repeated split).dropEnd 2).toString

end Logic.Reasoning.Adequacy.Quantified.Fixtures

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  Logic.Reasoning.Adequacy.Quantified.Fixtures.generate dir
