import Language.ProgramContext

namespace Gnosis.Language.ProgramMachine.Linear

open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic
open ApiCorrespondence


theorem payload {i : Nat} {v w : Data} (eq : fact i v = fact i w) : v = w := by
  unfold fact at eq
  injection eq with _ _ he
  injection he with _ _ same
  have terms : Object.quote (G := []) v = Object.quote w := congrFun same 0
  have eval := congrArg (fun t => Logic.HigherOrder.Nominal.eval ObjectModel.objectModel
    t ObjectModel.objectEnvironment) terms
  rw [ObjectModel.quote_eval, ObjectModel.quote_eval] at eval
  exact eval

theorem cell_injective {i j : Nat} {v w : Node} (eq : cell i v = cell j w) :
    i = j /\ v = w := by
  have k := congrArg key eq
  change 3 + 6 * i = 3 + 6 * j at k
  have same : i = j := by omega
  subst j
  exact .intro rfl (ApiCode.node_injective (payload eq))

/-- A pointer never owns a cell. Walking takes the matching cell from
anywhere in the finite context and follows its link in the remainder.
Only the observed values have a traversal order. -/
inductive Walk : Context -> Ptr -> List Int32 -> Prop where
  | empty : Walk [] Ptr.null []
  | next {g rest p xs} (q : Ptr) (x : Int32) (nz : Not (q.id = 0))
      (take : g.Perm (cell q.id (.ready x p) :: rest))
      (tail : Walk rest p xs) : Walk g q (x :: xs)

theorem Walk.exchange {g d p xs} (h : Walk g p xs) (order : g.Perm d) : Walk d p xs := by
  cases h with
  | empty => rw [order.symm.eq_nil]; exact .empty
  | next _ x nz take tail => exact .next _ x nz (order.symm.trans take) tail

theorem Walk.length {g p xs} (h : Walk g p xs) : g.length = xs.length := by
  induction h with
  | empty => rfl
  | next q x _ take _ ih => rw [take.length_eq, List.length_cons, List.length_cons, ih]

private theorem pick {a b : Atom} {g d : Context} (uniq : Unique (a :: g))
    (perm : (a :: g).Perm (b :: d)) (same : key a = key b) : a = b := by
  have mem : Membership.mem (a :: g) b := perm.mem_iff.mpr (.head _)
  cases mem with
  | head => rfl
  | tail _ hit =>
    exact False.elim ((List.nodup_cons.mp uniq).1 (List.mem_map.mpr
      (.intro b (.intro hit same.symm))))

private theorem lookup {g p xs} (h : Walk g p xs) (nz : Not (p.id = 0)) :
    exists y q rest ys, xs = y :: ys /\ g.Perm (cell p.id (.ready y q) :: rest) /\
      Walk rest q ys := by
  cases h with
  | empty => exact False.elim (nz rfl)
  | next _ x _ take tail => exact .intro x (.intro _ (.intro _ (.intro _ (.intro rfl
      (.intro take tail)))))

private theorem keyCell (id : Nat) (n : Node) : key (cell id n) = 3 + 6 * id := rfl

private theorem agree {g d : Context} {x y : Int32} {q r : Ptr} {k : Nat}
    (uniq : Unique (cell k (.ready x q) :: g))
    (perm : (cell k (.ready x q) :: g).Perm (cell k (.ready y r) :: d)) :
    x = y /\ q = r /\ g.Perm d := by
  have same : cell k (.ready x q) = cell k (.ready y r) :=
    pick uniq perm ((keyCell _ _).trans (keyCell _ _).symm)
  have fields := Node.ready.inj (cell_injective same).2
  rw [same] at perm
  exact .intro fields.1 (.intro fields.2 perm.cons_inv)

theorem Walk.determined {g p xs ys} (h : Walk g p xs) (uniq : Unique g)
    (other : Walk g p ys) : xs = ys := by
  induction h generalizing ys with
  | empty => exact List.eq_nil_of_length_eq_zero other.length.symm |>.symm
  | next _ x nz take _ ih =>
    let .intro y (.intro q (.intro rest (.intro vs
      (.intro eq (.intro pickY tail))))) := lookup other nz
    have unique := uniquePerm uniq take
    let .intro xy (.intro link perm) := agree unique (take.symm.trans pickY)
    subst ys y q
    have small := (List.nodup_cons.mp unique).2
    exact congrArg (List.cons x) (ih small (tail.exchange perm.symm))

end Gnosis.Language.ProgramMachine.Linear
