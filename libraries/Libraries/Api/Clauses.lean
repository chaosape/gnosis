import Libraries.Object

/-!
Positive relational clauses over the free tree algebra. A rule argument is
one tree, so a tuple, an event and a pair of configurations need no extra
type constructors. Run is a finite evaluation tree, independent of object
derivability, models, any external interpreter and device-specific code.
-/
namespace Gnosis.Libraries.Api

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries.Object

abbrev Scope := List (Ty signature.arity)
abbrev Slots := List Scope
abbrev Inputs (G : Scope) := Var G U -> Data

def bind {G : Scope} (r : Inputs G) (d : Data) : Inputs (U :: G)
  | .here => d
  | .there i => r i

def single (d : Data) : Inputs [U] := bind (fun x => nomatch x) d

inductive Expr (G : Scope) where
  | var (i : Var G U)
  | leaf
  | fork (left right : Expr G)

variable {G : Scope} {R : Slots}

def Expr.lit (d : Data) : Expr G :=
  match d with
  | .leaf => .leaf
  | .fork a b => .fork (lit a) (lit b)

def Expr.get (r : Inputs G) : Expr G -> Data
  | .var i => r i
  | .leaf => .leaf
  | .fork a b => .fork (a.get r) (b.get r)

def Expr.term : Expr G -> Term signature G U
  | .var i => .var i
  | .leaf => Object.leaf
  | .fork a b => Object.fork a.term b.term

inductive Body (R : Slots) : Scope -> Type where
  | yes {G : Scope} : Body R G
  | no {G : Scope} : Body R G
  | equal {G : Scope} (x y : Expr G) : Body R G
  | both {G : Scope} (a b : Body R G) : Body R G
  | either {G : Scope} (a b : Body R G) : Body R G
  | someValue {G : Scope} (a : Body R (U :: G)) : Body R G
  | call {G : Scope} (i : Slot R [U]) (x : Expr G) : Body R G

structure Program (R : Slots) where
  body : {K : Scope} -> Slot R K -> Body R K

inductive Run (p : Program R) : {G : Scope} -> Inputs G -> Body R G -> Prop where
  | yes {G : Scope} {r : Inputs G} : Run p r .yes
  | equal {G : Scope} {r : Inputs G} {a b} (same : Expr.get r a = Expr.get r b) :
      Run p r (.equal a b)
  | both {G : Scope} {r : Inputs G} {a b} (left : Run p r a) (right : Run p r b) :
      Run p r (.both a b)
  | left {G : Scope} {r : Inputs G} {a b} (h : Run p r a) : Run p r (.either a b)
  | right {G : Scope} {r : Inputs G} {a b} (h : Run p r b) : Run p r (.either a b)
  | witness {G : Scope} {r : Inputs G} {a} (d : Data) (h : Run p (bind r d) a) :
      Run p r (.someValue a)
  | call {G : Scope} {r : Inputs G} {i x}
      (h : Run p (single (Expr.get r x)) (p.body i)) : Run p r (.call i x)

def Holds (p : Program R) (i : Slot R [U]) (d : Data) : Prop :=
  Run p (single d) (p.body i)

def Body.compile : {G : Scope} -> Body R G -> Template signature [] R G
  | _, .yes => .fixed .one
  | _, .no => .fixed .zero
  | _, .equal a b => .fixed (.equal a.term b.term)
  | _, .both a b => .tensor a.compile b.compile
  | _, .either a b => .plus a.compile b.compile
  | _, .someValue a => .ex U a.compile
  | _, .call i x => .hole i (unarySubstitution x.term)

def Program.equations (p : Program R) : Source.Equations signature [] R :=
  fun i => (p.body i).compile

theorem Body.positive (a : Body R G) :
    a.compile.checkVariance (fun _ => true) true = true := by
  induction a with
  | both a b ha hb | either a b ha hb =>
    simp only [compile, Template.checkVariance, ha, hb, Bool.and_self]
  | someValue a ha => exact ha
  | _ => rfl

theorem Program.accepted (p : Program R) : Source.check p.equations = true :=
  (Source.checkTrue _).mpr (fun i => (p.body i).positive)

end Gnosis.Libraries.Api
