import Language.ProgramRules

namespace Gnosis.Language.ProgramMachine.Linear

open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic
open ApiCorrespondence

abbrev Atom := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula signature [] [] []
abbrev Context := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Context signature [] [] []

/- Linear predicate names distinguish service state, allocation identities
and lexical slots. Arguments contain their current values. -/
def fact (key : Nat) (payload : Data) : Atom :=
  .fixed (.atom { name := key, arity := 1, domain := fun _ => U }
    (fun _ => Object.quote payload))

def allocator (next : Nat) (used : List Nat) :=
  fact 0 (.fork (natCode next) (ApiCode.list natCode used))

def rng (h : Option Int32) := fact 1 (ApiCode.option ApiCode.int32 h)
def stdout (bs : List UInt8) := fact 2 (ApiCode.list ApiCode.byte bs)
def cell (id : Nat) (v : Node) := fact (3 + 6 * id) (ApiCode.node v)
def slot (depth : Nat) (name v : Data) := fact (4 + 2 * depth) (.fork name v)

def key : Atom -> Nat
  | .fixed (.atom sym _) => sym.name
  | _ => 0

def Unique (g : Context) := (g.map key).Nodup

def cells (xs : Heap) : Context := xs.map (fun kv => cell kv.1 kv.2)
def services (s : ApiState) : Context :=
  [allocator s.nextId s.used, rng s.openRng, stdout s.stdout] ++ cells s.heap

/-- Stack depth from the bottom is stable under pushes. Shadowed variables
have different slots even when both names and values are the same. -/
def locals : Data -> Context
  | .fork (.fork name v) tail =>
      slot (locals tail).length name v :: locals tail
  | _ => []

def envPart : Data -> Data
  | .fork _ (.fork env _) => env
  | _ => .leaf

def resources (d : Data) (s : ApiState) : Context := locals (envPart d) ++ services s

theorem cellsPerm {xs ys : Heap} (p : xs.Perm ys) : (cells xs).Perm (cells ys) :=
  p.map _

theorem uniquePerm {g d : Context} (h : Unique g) (p : g.Perm d) : Unique d :=
  (p.map key).nodup_iff.mp h

theorem uniqueCells {xs : Heap} (ok : (Keys xs).Nodup) : Unique (cells xs) := by
  induction xs with
  | nil => exact .nil
  | cons kv xs ih =>
    rw [Keys, List.map_cons, List.nodup_cons] at ok
    apply List.nodup_cons.mpr
    refine .intro ?_ (ih ok.2)
    intro hit
    let .intro a (.intro member eq) := List.mem_map.mp hit
    let .intro b (.intro present same) := List.mem_map.mp member
    subst a
    change 3 + 6 * b.1 = 3 + 6 * kv.1 at eq
    exact ok.1 (List.mem_map.mpr (.intro b (.intro present (by omega))))

private theorem cellKey {xs : Heap} {i : Nat} (m : Membership.mem ((cells xs).map key) i) :
    exists j, i = 3 + 6 * j := by
  let .intro a (.intro member eq) := List.mem_map.mp m
  let .intro b (.intro _ same) := List.mem_map.mp member
  subst a
  exact .intro b.1 eq.symm

theorem uniqueServices {s : ApiState} (good : Good s) : Unique (services s) := by
  change (0 :: 1 :: 2 :: (cells s.heap).map key).Nodup
  simp only [List.nodup_cons, List.mem_cons, not_or]
  refine .intro (.intro (by decide) (.intro (by decide) ?_))
    (.intro (.intro (by decide) ?_) (.intro ?_ (uniqueCells good.2.1)))
  all_goals
    intro hit
    let .intro j eq := cellKey hit
    omega

private theorem localKey {e : Data} {i : Nat} (m : Membership.mem ((locals e).map key) i) :
    exists j, j < (locals e).length /\ i = 4 + 2 * j := by
  induction e with
  | leaf => cases m
  | fork a tail _ ih =>
    cases a with
    | leaf => cases m
    | fork name v =>
      rw [locals, List.map_cons, List.mem_cons] at m
      rw [locals, List.length_cons]
      cases m with
      | inl same => exact .intro _ (.intro (Nat.lt_succ_self _) same)
      | inr hit =>
        let .intro j (.intro lt eq) := ih hit
        exact .intro j (.intro (Nat.lt_succ_of_lt lt) eq)

theorem unique (d : Data) {s : ApiState} (good : Good s) : Unique (resources d s) := by
  suffices h : forall e, Unique (locals e ++ services s) from h (envPart d)
  intro e
  induction e with
  | leaf => exact uniqueServices good
  | fork a tail _ ih =>
    cases a with
    | leaf => exact uniqueServices good
    | fork name v =>
      apply List.nodup_cons.mpr
      refine .intro ?_ ih
      change Not (Membership.mem (((locals tail) ++ services s).map key)
        (4 + 2 * (locals tail).length))
      rw [List.map_append, List.mem_append]
      intro conflict
      cases conflict with
      | inl hit =>
        let .intro j (.intro lt eq) := localKey hit
        omega
      | inr hit =>
        change Membership.mem (0 :: 1 :: 2 :: (cells s.heap).map key) _ at hit
        simp only [List.mem_cons] at hit
        rcases hit with h | h | h | h
        all_goals first | omega | (let .intro j eq := cellKey h; omega)

/-- The same frame occurs at both endpoints, with multiplicity. The
operational rule supplies permission to replace used by made. -/
def Replace (used made g d : Context) : Prop :=
  exists frame, g.Perm (used ++ frame) /\ d.Perm (made ++ frame)

namespace Replace

variable {u v g d : Context}

theorem exactChange (u v : Context) : Replace u v u v :=
  .intro [] (by simp)

theorem idle (g : Context) : Replace [] [] g g := .intro g (.intro .rfl .rfl)

theorem exchange {a b : Context} (h : Replace u v g d) (p : g.Perm a) (q : d.Perm b) :
    Replace u v a b := by
  let .intro f (.intro pre post) := h
  exact .intro f (.intro (p.symm.trans pre) (q.symm.trans post))

theorem right (h : Replace u v g d) (f : Context) :
    Replace u v (g ++ f) (d ++ f) := by
  let .intro rest (.intro pre post) := h
  refine .intro (rest ++ f) ?_
  simpa only [List.append_assoc] using And.intro (pre.append_right f) (post.append_right f)

theorem left (h : Replace u v g d) (f : Context) :
    Replace u v (f ++ g) (f ++ d) :=
  (h.right f).exchange List.perm_append_comm List.perm_append_comm

private theorem rearrange (a b c d : Context) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    ((List.perm_append_comm : (b ++ c).Perm (c ++ b)).append_right d).append_left a

theorem combine {x y a b : Context} (h : Replace u v g d) (k : Replace x y a b) :
    Replace (u ++ x) (v ++ y) (g ++ a) (d ++ b) := by
  let .intro f (.intro pre post) := h
  let .intro r (.intro old new) := k
  exact .intro (f ++ r) (.intro ((pre.append old).trans (rearrange ..))
    ((post.append new).trans (rearrange ..)))

end Replace

open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified (CutFree)

def pack : Context -> Atom
  | [] => .fixed .one
  | a :: rest => .tensor a (pack rest)

theorem collect (g : Context) : CutFree .empty g (pack g) := by
  induction g with
  | nil => exact .oneR
  | cons _ _ ih => exact .tensorR .id ih

theorem Replace.sequents {u v g d : Context} (h : Replace u v g d) :
    exists f, CutFree .empty g (.tensor (pack u) (pack f)) /\
      CutFree .empty d (.tensor (pack v) (pack f)) := by
  let .intro f (.intro pre post) := h
  exact .intro f (.intro (.exchange pre.symm (.tensorR (collect u) (collect f)))
    (.exchange post.symm (.tensorR (collect v) (collect f))))

end Gnosis.Language.ProgramMachine.Linear
