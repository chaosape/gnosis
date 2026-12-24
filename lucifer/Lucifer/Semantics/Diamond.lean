import Lucifer.Semantics.Algebra

/-! A six-element algebra. The diamond consists of bottom, three incomparable
    elements and their common join. A new greatest element serves as unit. -/
namespace Lucifer.Diamond
open Formula

inductive Point where
  | bot | a | b | c | mid | unit
  deriving DecidableEq

open Point

def below (x y : Point) : Bool :=
  if x = bot then true
  else if y = unit then true
  else if x = unit then false
  else if y = mid then true
  else decide (x = y)

def meet (x y : Point) : Point :=
  if below x y then x else if below y x then y else bot

def join (x y : Point) : Point :=
  if below x y then y else if below y x then x else mid

/-- Any two elements strictly below the unit multiply to bottom. -/
def mul (x y : Point) : Point :=
  if x = unit then y else if y = unit then x else bot

def hom (x z : Point) : Point :=
  if x = unit then z else if below x z then unit else mid

def box (x : Point) : Point := if x = unit then unit else bot

-- Check the operation tables by finite case analysis in the kernel.
def model : AlgebraModel where
  Carrier := Point
  le x y := below x y = true
  refl := by intro x; cases x <;> decide
  trans := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  antisymm := by intro x y; cases x <;> cases y <;> decide
  unit := unit
  mul := mul
  hom := hom
  leftId := by intro x; cases x <;> decide
  comm := by intro x y; cases x <;> cases y <;> decide
  assoc := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  residual := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  meet := meet
  join := join
  greatest := unit
  least := bot
  glb := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  lub := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  leTop := by intro x; cases x <;> decide
  botLe := by intro x; cases x <;> decide
  box := box
  boxMono := by intro x y; cases x <;> cases y <;> decide
  boxUnit := by decide
  boxMul := by intro x y; cases x <;> cases y <;> decide
  unbox := by intro x; cases x <;> decide
  dig := by intro x; cases x <;> decide
  drop := by intro x; cases x <;> decide
  copy := by intro x; cases x <;> decide
  val := fun | 0 => a | 1 => b | _ => c

theorem refutesDistribution :
    Not (model.Valid [atom 0 & (atom 1 + atom 2)] ((atom 0 & atom 1) + (atom 0 & atom 2))) := by
  change Not (below a bot = true)
  decide

end Lucifer.Diamond
