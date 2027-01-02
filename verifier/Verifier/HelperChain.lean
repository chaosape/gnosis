import Verifier.ProtocolPool

/-! Sequential composition for helper contracts. A
helper temporarily receives part of the live set. Everything outside
that part is unchanged, including allocations a later helper needs.
The caller need not specify the contents of any of those allocations. -/
namespace Gnosis.Verifier.Stream.Helpers
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO
open Symbolic.Resource (memory)

variable {a b c pre post : Handles} {xs ys : Calls} {s t u : Device}

/-- Every entry outside the released set keeps its exact bytes.
The middle ownership set can only shrink. -/
theorem Delta.trans (first : Delta a b s t) (last : Delta b c t u)
    (left : List.Subset b a) (right : List.Subset c b) : Delta a c s u := by
  refine .intro last.1 (.intro ?_ ?_)
  . intro i mem gone
    by_cases mid : List.Mem i b
    . exact last.2.1 i mid gone
    . rw [last.2.2 i (.inl mid)]
      exact first.2.1 i mem mid
  . intro i keep
    rw [last.2.2 i (keep.imp_left (fun h m => h (left m)))]
    exact first.2.2 i (keep.imp_right (fun m => right m))

theorem Frame.append (first : Frame a xs b) (last : Frame b ys c)
    (left : List.Subset b a) (right : List.Subset c b) : Frame a (xs ++ ys) c := by
  intro limit start own
  let .intro existsFirst allFirst := first limit start own
  constructor
  . let .intro mid prior := existsFirst
    let .intro final tail := (last limit mid (allFirst mid prior).1).1
    exact .intro final (joinPath prior tail)
  . intro final path
    let .intro mid (.intro prior tail) := splitPath xs ys path
    have h := allFirst mid prior
    exact h.trans ((last limit mid h.1).2 _ tail) left right

def retain (a pre post : Handles) :=
  a.filter fun i => !pre.contains i || post.contains i

theorem retained {i : Nat} :
    List.Mem i (retain a pre post) <->
      List.Mem i a /\ (Not (List.Mem i pre) \/ List.Mem i post) := by
  unfold retain
  refine List.mem_filter.trans ?_
  simp [Membership.mem]

theorem retain_subset : List.Subset (retain a pre post) a :=
  fun _ h => (retained.mp h).1

theorem Frame.extend (f : Frame pre xs post) (owns : List.Subset pre a) :
    Frame a xs (retain a pre post) := by
  intro limit start live
  let .intro existsEnd allEnd := f limit start (fun i m => live i (owns m))
  refine .intro existsEnd ?_
  intro final path
  have delta := allEnd final path
  refine .intro ?_ (.intro ?_ ?_)
  . intro i m
    let .intro hit kept := retained.mp m
    rw [delta.2.2 i kept]
    exact live i hit
  . intro i m absent
    have input : List.Mem i pre := by
      by_cases h : List.Mem i pre
      . exact h
      . exact False.elim (absent (retained.mpr (.intro m (.inl h))))
    exact delta.2.1 i input (fun h => absent (retained.mpr (.intro m (.inr h))))
  . intro i kept
    cases kept with
    | inl missing => exact delta.2.2 i (.inl (fun h => missing (owns h)))
    | inr hit => exact delta.2.2 i (retained.mp hit).2

theorem Footprint.extend (f : Footprint pre xs post) (owns : List.Subset pre a) :
    Footprint a xs (retain a pre post) := by
  refine .mk (fun q => (f.unchanged q).extend owns) ?_ retain_subset
  intro limit start live fits
  let .intro runs all := f.effect limit start (fun i m => live _ (owns m)) fits
  refine .intro runs ?_
  intro final path
  have d := all final path
  refine .mk ?_ ?_ ?_ d.sizes
  . intro i mem
    let .intro hit kept := retained.mp mem
    cases kept with
    | inl missing =>
      rw [d.same i (.inl missing)]
      exact live _ hit
    | inr out => exact d.live _ out
  . intro i m absent
    by_cases input : List.Mem i pre
    . exact d.gone i input (fun h => absent (retained.mpr (.intro m (.inr h))))
    . exact False.elim (absent (retained.mpr (.intro m (.inl input))))
  . intro i kept
    apply d.same
    cases kept with
    | inl missing => exact .inl (fun h => missing (owns h))
    | inr out => exact (retained.mp out.1).2.imp_right (fun h => .intro h out.2)

theorem Footprint.append (first : Footprint a xs b) (last : Footprint b ys c) :
    Footprint a (xs ++ ys) c := by
  refine .mk ?_ (first.effect.append last.effect first.subset last.subset)
    (last.subset.trans first.subset)
  intro quiet
  unfold Quiet at quiet
  rw [List.all_append,Bool.and_eq_true_iff] at quiet
  exact (first.unchanged quiet.1).append (last.unchanged quiet.2) first.subset last.subset

structure Batch where
  steps : List Use
  after : Calls
  deriving DecidableEq

def Batch.script (x : Batch) := x.steps.flatMap Use.script

-- Each identity occurs once in the initial set, even if returned
-- by one call and transferred to the next.
def Batch.inputs (x : Batch) := (x.steps.flatMap Use.pre).eraseDups

def remaining : Handles -> List Use -> Handles
  | h, [] => h
  | h, x :: xs => remaining (retain h x.pre x.post) xs

def Batch.outputs (x : Batch) := remaining x.inputs x.steps

theorem remaining_subset (h : Handles) (steps : List Use) :
    List.Subset (remaining h steps) h := by
  induction steps generalizing h with
  | nil => exact List.Subset.refl _
  | cons x xs ih => exact (ih _).trans retain_subset

def Linked : Handles -> List Use -> Prop
  | _, [] => True
  | h, x :: xs =>
    List.Subset x.pre h /\ Footprint x.pre (x.script.filter memory) x.post /\
    Linked (retain h x.pre x.post) xs

theorem Linked.frame {steps : List Use} (links : Linked a steps) :
    Footprint a ((steps.flatMap Use.script).filter memory) (remaining a steps) := by
  induction steps generalizing a with
  | nil =>
    have id : Frame a [] a := .nil (.refl _)
    exact .mk (fun _ => id) (.pure id rfl) (List.Subset.refl _)
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append]
    exact (links.2.1.extend links.1).append (ih links.2.2)

/-- A resource simulation needs the exact instantiated footprint of
each call. Its implementation proof can be supplied separately. -/
abbrev ChainCheck := (h : Handles) -> (steps : List Use) -> Except String (PLift (Linked h steps))

def checkChain {p : Program} (rules : Rules p) :
    (h : Handles) -> (steps : List Use) -> Except String (PLift (Linked h steps))
  | _, [] => .ok (.up trivial)
  | h, x :: xs => do
    let some rule := rules.find? (fun r => r.call.key == x.key)
      | throw s!"missing helper case {x.key}"
    if same : rule.pre = x.pre /\ rule.post = x.post /\ rule.call.script = x.script then
      if live : x.pre.all h.contains then
        let .up tail <- checkChain rules (retain h x.pre x.post) xs
        return .up (by
          refine .intro (fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp live i m))
            (.intro ?_ tail)
          rw [<- same.1,<- same.2.1,<- same.2.2]
          exact rule.framed)
      throw s!"helper case {x.key} needs a previously released handle"
    throw s!"mismatched helper contract {x.key}"

end Gnosis.Verifier.Stream.Helpers
