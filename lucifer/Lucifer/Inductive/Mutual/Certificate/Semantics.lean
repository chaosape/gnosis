import Lucifer.Inductive.Mutual.Certificate.Check
import Lucifer.Inductive.Mutual.Semantics

namespace Lucifer.Mutual.Certificate
open FirstOrder (Ty FOModel Environment)
open Positive (Declaration)

theorem valid {G d} {f : Family (G := G) d} {s certificate claim}
    (h : accepts (f := f) (s := s) certificate claim = true)
    (M : FOModel) (env : Environment M.base G) (t : Data f M.base s) :
    (Positive.model d M env t.erase).Valid claim.1 claim.2 := soundness (sound h) M env t

theorem positiveValid {G} {d : Declaration G} {certificate claim}
    (h : accepts (f := singleSort d) (s := 0) certificate claim = true)
    (M : FOModel) (env : Environment M.base G) (t : Positive.Data d.constructors M.base) :
    (Positive.model d M env t).Valid claim.1 claim.2 :=
  Positive.soundness (positiveSound h) M env t

end Lucifer.Mutual.Certificate
