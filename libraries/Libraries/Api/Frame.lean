import Libraries.Api.Resources
import Libraries.Api.Composition

/-! Local steps and ordered finite executions. A frame must fit both
endpoints of every step, including intermediate allocations. -/

namespace Gnosis.Libraries.Api

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries.Object

variable {S E : Type} {R : Slots} (M : Logic.PartialModel)

def Framed (own : S -> M.Resource) (step : S -> E -> S -> Prop)
    (x : M.Resource) (e : E) (y : M.Resource) : Prop :=
  exists s t f, step s e t /\ M.Join (own s) f x /\ M.Join (own t) f y

variable {own : S -> M.Resource} {step : S -> E -> S -> Prop}
  {x y f xf yf : M.Resource} {e : E}

theorem localStep {s t : S} (h : step s e t) :
    Framed M own step (own s) e (own t) :=
  .intro s (.intro t (.intro M.unit (.intro h (.intro
    (M.comm ((M.leftId _ _).mpr rfl)) (M.comm ((M.leftId _ _).mpr rfl))))))

theorem frame (h : Framed M own step x e y)
    (before : M.Join x f xf) (after : M.Join y f yf) :
    Framed M own step xf e yf := by
  let .intro s (.intro t (.intro g (.intro ok (.intro a b)))) := h
  let .intro gf (.intro joined pre) := M.reassoc a before
  let .intro other (.intro joined' post) := M.reassoc b after
  have same := M.unique joined joined'
  subst other
  exact .intro s (.intro t (.intro gf (.intro ok (.intro pre post))))

/-- The same ground query must hold at both endpoints. The unchanged
claim denotes exactly the same frame in both worlds. -/
def Guarded (own : S -> M.Resource) (p : Program R) (i : Slot R [U])
    (encode : S -> E -> S -> Data) (x : M.Resource) (e : E) (y : M.Resource) :=
  exists s t f,
    let atState := fun a => World.mk M (fun n => if n = 0 then own a else f)
    let query := Source.call p.equations i (unarySubstitution (Object.quote (encode s e t)))
    let check := Formula.tensor query (.tensor (token 0) (token 1))
    (atState s).denotes check x /\ (atState t).denotes check y

theorem guarded_iff (own : S -> M.Resource) (p : Program R) (i : Slot R [U])
    (encode : S -> E -> S -> Data) (x y : M.Resource) (e : E) :
    Guarded M own p i encode x e y <->
      Framed M own (fun s ev t => Provable p i (encode s ev t)) x e y := by
  unfold Guarded Framed
  apply exists_congr
  intro s
  apply exists_congr
  intro t
  apply exists_congr
  intro f
  dsimp only
  rw [World.withClaims, World.withClaims, adequate]
  exact Iff.intro (fun h => .intro h.1.1 (.intro h.1.2 h.2.2))
    (fun h => .intro (.intro h.1 h.2.1) (.intro h.1 h.2.2))

theorem guardedFrame {p : Program R} {i : Slot R [U]} {encode : S -> E -> S -> Data}
    (h : Guarded M own p i encode x e y)
    (before : M.Join x f xf) (after : M.Join y f yf) :
    Guarded M own p i encode xf e yf := by
  rw [guarded_iff] at h
  rw [guarded_iff]
  exact frame M h before after

inductive Path (next : S -> E -> S -> Prop) : S -> List E -> S -> Prop where
  | nil (s) : Path next s [] s
  | cons {s t u e es} (h : next s e t) (tail : Path next t es u) :
      Path next s (e :: es) u

theorem framePath {es : List E}
    (h : Path (fun a ev b => Framed M own step a ev b /\ M.Compatible b f) x es y)
    (before : M.Join x f xf) (after : M.Join y f yf) :
    Path (Framed M own step) xf es yf := by
  induction h generalizing xf with
  | nil =>
    have same := M.unique before after
    subst yf
    exact .nil _
  | cons h _ ih =>
    let .intro mid joins := h.2
    exact .cons (frame M h.1 before joins) (ih joins after)

end Gnosis.Libraries.Api
