import Language.ProgramServiceContext
import Language.ProgramLocalContext

namespace Gnosis.Language.ProgramMachine.Linear

open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic
open ApiCorrespondence


open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
  (CutFree interpContext soundness)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction

/-- Exchange is allowed at every program point, never a weakening or a
contraction. The code and continuation are control, not extra ownership. -/
def AtState (a : Data) (s : ApiState) (g : Context) :=
  apiPart a = ApiCode.state s /\ Good s /\ (resources a s).Perm g

theorem AtState.unique {a s g} (h : AtState a s g) : Unique g :=
  uniquePerm (Linear.unique a h.2.1) h.2.2

def label : Option Event -> Data
  | none => noEvent
  | some e => eventCode e

def instruction (a : Data) (e : Option Event) (b : Data) : Atom :=
  Source.call ProgramMachine.program.equations execSlot
    (unarySubstitution (Object.quote (transitionCode a (label e) b)))

/-- A transition is checked against the real finite contexts on both
sides. The same frame must remain. The operational label licenses the
change. There is no logical entailment from old contents to new ones. -/
def Fires (a : Data) (g : Context) (e : Option Event) (b : Data) (d : Context) :=
  exists l l' u v f, Edit l l' /\ Uses e u v /\
    g.Perm ((l ++ u) ++ f) /\ d.Perm ((l' ++ v) ++ f) /\
    CutFree .empty g (.tensor (instruction a e b) (.tensor (pack (l ++ u)) (pack f))) /\
    CutFree .empty d (.tensor (instruction a e b) (.tensor (pack (l' ++ v)) (pack f)))

theorem Fires.exchange {a g e b d x y} (h : Fires a g e b d)
    (p : g.Perm x) (q : d.Perm y) : Fires a x e b y := by
  let .intro l (.intro m (.intro u (.intro v (.intro f
    (.intro edit (.intro uses (.intro pre (.intro post (.intro first last))))))))) := h
  refine .intro l ?_
  refine .intro m ?_
  refine .intro u ?_
  refine .intro v ?_
  refine .intro f ?_
  exact .intro edit (.intro uses (.intro (p.symm.trans pre) (.intro (q.symm.trans post)
    (.intro (.exchange p first) (.exchange q last)))))

private theorem effects {a e b s} (step : Step a (label e) b)
    (good : Good s) (start : apiPart a = ApiCode.state s) :
    exists t, apiPart b = ApiCode.state t /\ Good t /\
      exists u v, Uses e u v /\ Replace u v (services s) (services t) := by
  cases e with
  | none =>
    exact .intro s (.intro (step.silent.trans start)
      (.intro good (.intro [] (.intro [] (.intro .silent (.idle _))))))
  | some ev =>
    have run : Execution 1 a [ev] b := .emit step (.stop _)
    let .intro t (.intro finish (.intro inv tr)) := run.apiTrace good start
    refine .intro t (.intro finish (.intro inv ?_))
    cases tr with
    | cons call rest =>
      cases rest
      exact serviceChange call

theorem fire {a e b s g} (step : Step a (label e) b) (before : AtState a s g) :
    exists t, AtState b t (resources b t) /\ Fires a g e b (resources b t) := by
  let .intro t (.intro finish (.intro good (.intro u (.intro v (.intro uses ext))))) :=
    effects step before.2.1 before.1
  let .intro l (.intro m (.intro edit loc)) := localChange step
  let .intro f (.intro pre post) := (loc.combine ext).exchange before.2.2 .rfl
  have call : CutFree .empty [] (instruction a e b) := Api.forward step
  refine .intro t (.intro (.intro finish (.intro good .rfl)) ?_)
  refine .intro l (.intro m (.intro u (.intro v (.intro f ?_))))
  refine .intro edit (.intro uses (.intro pre (.intro post (.intro ?_ ?_))))
  . exact .tensorR (Gamma := []) call (.exchange pre.symm (.tensorR (collect _) (collect _)))
  . exact .tensorR (Gamma := []) call (.exchange post.symm (.tensorR (collect _) (collect _)))

/- Erasure uses a separate model assigning the unit to each atom. It
recovers the instruction from its framed sequent even with a nonempty
linear context. Exact ownership is enforced by AtState and the two
permutations in Fires. -/
private def W : Api.World := Api.Store.world (K := Unit) (V := Unit) (fun _ => none)
private def HoldsAtUnit (g : Context) :=
  interpContext W.model W.emptyValuation g ObjectModel.objectEnvironment W.pcm.unit

private theorem add {g : Context} (h : HoldsAtUnit g) (k : Nat) (v : Data) :
    HoldsAtUnit (fact k v :: g) :=
  W.pcm.starIntro ((W.pcm.leftId _ _).mpr rfl) rfl h

private theorem units (a : Data) (s : ApiState) : HoldsAtUnit (resources a s) := by
  have heap : forall xs, HoldsAtUnit (cells xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons kv xs ih => exact add ih _ _
  suffices h : forall env, HoldsAtUnit (locals env ++ services s) from h (envPart a)
  intro env
  have svc : HoldsAtUnit (services s) := add (add (add (heap s.heap) _ _) _ _) _ _
  induction env with
  | leaf => exact svc
  | fork a tail _ ih =>
    cases a with
    | leaf => exact svc
    | fork k v => exact add ih _ _

theorem Fires.step {a e b s g d} (h : Fires a g e b d) (before : AtState a s g) :
    Step a (label e) b := by
  let .intro l (.intro _ (.intro u (.intro _ (.intro f
    (.intro _ (.intro _ (.intro _ (.intro _ (.intro first _))))))))) := h
  have proof := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Derives.exchange
    before.2.2.symm first
  have pair := soundness proof W.model W.emptyValuation
    ObjectModel.objectEnvironment trivial W.pcm.unit (units a s)
  change W.pcm.star (W.denotes (instruction a e b))
    (W.denotes (.tensor (pack (l ++ u)) (pack f))) W.pcm.unit at pair
  let .intro r (.intro _ (.intro _ (.intro call _))) := pair
  exact ((W.meaning ProgramMachine.program execSlot (transitionCode a (label e) b) r).mp call).2

/-- Both endpoints own exactly their finite context. All intermediate
contexts are explicit too, including those of silent assignments. -/
def Transition (a : Data) (g : Context) (e : Option Event) (b : Data) (d : Context) :=
  (exists s, AtState a s g) /\ (exists t, AtState b t d) /\ Fires a g e b d

theorem transition_iff {a g e b d s t} (pre : AtState a s g) (post : AtState b t d) :
    Transition a g e b d <-> Step a (label e) b := by
  constructor
  . exact fun tr => tr.2.2.step pre
  . intro step
    let .intro next (.intro endState h) := fire step pre
    have eq := ApiCode.state_injective (endState.1.symm.trans post.1)
    subst next
    exact .intro (.intro s pre) (.intro (.intro t post) (h.exchange .rfl post.2.2))

inductive Run : Nat -> Data -> Context -> List Event -> Data -> Context -> Prop where
  | stop {a g d s} (owned : AtState a s g) (same : g.Perm d) : Run 0 a g [] a d
  | silent {n a g b d c f es} (first : Transition a g none b d)
      (rest : Run n b d es c f) : Run (n + 1) a g es c f
  | emit {n a g b d c f e es} (first : Transition a g (some e) b d)
      (rest : Run n b d es c f) : Run (n + 1) a g (e :: es) c f

theorem Transition.erase {a g e b d} (h : Transition a g e b d) :
    Step a (label e) b := by
  let .intro _ before := h.1
  exact h.2.2.step before

theorem Run.erase {n a g es b d} (h : Run n a g es b d) : RunQuery n a es b := by
  apply (run_iff ..).mpr
  induction h with
  | stop => exact .stop _
  | silent first _ ih => exact .silent first.erase ih
  | emit first _ ih => exact .emit first.erase ih

theorem liftRun {n a g es b s} (h : RunQuery n a es b) (pre : AtState a s g) :
    exists t, AtState b t (resources b t) /\
      forall d : Context, (resources b t).Perm d -> Run n a g es b d := by
  replace h := (run_iff ..).mp h
  induction h generalizing s g with
  | stop =>
    exact .intro s (.intro (.intro pre.1 (.intro pre.2.1 .rfl))
      (fun _ order => .stop pre (pre.2.2.symm.trans order)))
  | silent first _ ih =>
    let .intro next (.intro owned checked) := fire (e := none) first pre
    let .intro t (.intro last cont) := ih owned
    exact .intro t (.intro last (fun d order =>
      .silent (.intro (.intro _ pre) (.intro (.intro _ owned) checked)) (cont d order)))
  | @emit n a e mid es b first _ ih =>
    let .intro next (.intro owned checked) := fire (e := some e) first pre
    let .intro t (.intro last cont) := ih owned
    exact .intro t (.intro last (fun d order =>
      .emit (.intro (.intro _ pre) (.intro (.intro _ owned) checked)) (cont d order)))

theorem linear_iff {n a g es b d s t} (pre : AtState a s g) (post : AtState b t d) :
    Run n a g es b d <-> RunQuery n a es b := by
  refine .intro Run.erase ?_
  intro proof
  let .intro next (.intro last cont) := liftRun proof pre
  have eq := ApiCode.state_injective (last.1.symm.trans post.1)
  subst next
  exact cont d post.2.2

theorem AtState.exchange {a s g d} (h : AtState a s g) (p : g.Perm d) : AtState a s d :=
  .intro h.1 (.intro h.2.1 (h.2.2.trans p))

theorem Transition.exchange {a g e b d x y} (h : Transition a g e b d)
    (p : g.Perm x) (q : d.Perm y) : Transition a x e b y := by
  let .intro s pre := h.1
  let .intro t post := h.2.1
  exact .intro (.intro s (pre.exchange p)) (.intro (.intro t (post.exchange q))
    (h.2.2.exchange p q))

theorem Run.exchange {n a g es b d x y} (h : Run n a g es b d)
    (p : g.Perm x) (q : d.Perm y) : Run n a x es b y := by
  induction h generalizing x with
  | stop owned same =>
    exact .stop (owned.exchange p) (p.symm.trans (same.trans q))
  | silent first _ ih => exact .silent (first.exchange p .rfl) (ih .rfl q)
  | emit first _ ih => exact .emit (first.exchange p .rfl) (ih .rfl q)

theorem Run.endpoints {n a g es b d} (h : Run n a g es b d) : Unique g /\ Unique d := by
  induction h with
  | stop owned same => exact .intro owned.unique (owned.exchange same).unique
  | silent first _ ih | emit first _ ih =>
    let .intro _ pre := first.1
    exact .intro pre.unique ih.2

theorem noAliasClaim (k : Nat) (v w : Node) (rest : Context) :
    Not (Unique (cell k v :: cell k w :: rest)) := by
  intro h
  apply (List.nodup_cons.mp h).1
  exact .head _

end Gnosis.Language.ProgramMachine.Linear
