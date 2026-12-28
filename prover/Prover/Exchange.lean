import Prover.Core

/-! Every exchange has an explicit occurrence witness. A source list
of positions determines the permutation even when formulas repeat. -/
namespace Prover.Linear

def sameOrder : List W -> W
  | [] => num 0
  | x :: rest => node 1 [x, vec rest, vec rest] (sameOrder rest)

-- Move x across left to the front. Reconstruct transitive middles.
def pick (x : W) (right : List W) : List W -> W
  | [] => sameOrder (x :: right)
  | y :: ys =>
    let moveTail := node 1 [y, vec (ys ++ x :: right), vec (x :: ys ++ right)] (pick x right ys)
    let swap := node 2 [x,y] (vec (ys ++ right))
    node 3 [vec (y :: x :: ys ++ right), moveTail] swap

def permute (values : List W) (order : List Nat) : List Nat -> Result W
  | [] => do
    require order.isEmpty "unconsumed positions"
    return num 0
  | i :: is => do
    let n := order.idxOf i
    require (n < order.length) "missing occurrence"
    let x <- parameter values i
    let l := order.take n
    let r := order.drop (n+1)
    let first := pick x (<- select values r) (<- select values l)
    let tail <- permute values (l ++ r) is
    if n == 0 then
      return node 1 [x, vec (<- select values r), vec (<- select values is)] tail
    let moved := vec (<- select values (l ++ r))
    let second := node 1 [x,moved,vec (<- select values is)] tail
    return node 3 [pair x moved, first] second

def shuffle (values : List W) (c : W) (order : List Nat) : Result (W -> W) := do
  let expected := List.range values.length
  if order == expected then return id
  let w <- permute values order expected
  let g := vec (<- select values order)
  return fun p => node 2 [g, vec values, c, w] p

-- Duplicate each shared input backwards exactly once. The suffix
-- contains all unsplit occurrences. Only boxes and pure tests qualify.
def duplicate (c : W) (original : List W) (shared : List Nat) : Result (Prod (List W) (W -> W)) := do
  let mut copies := []
  let mut wrap : W -> W := id
  for i in shared do
    let a <- parameter original i
    let xs := copies ++ original
    let k := copies.length + i
    let more := rest xs.length [k]
    let back <- shuffle xs c (k :: more)
    let ys <- select xs more
    let fields' <- match a with
      | .pair (.num 6) body => pure (fun t => node 19 [vec ys, body, c] t)
      | .pair (.num 0) (.pair (.num 1) eq) =>
        pure (fun t => node 33 [vec ys, c, pair (num 0) eq] t)
      | .pair (.num 0) (.pair (.num 2) fresh) =>
        pure (fun t => node 33 [vec ys, c, pair (num 1) fresh] t)
      | _ => throw s!"occurrence {i} cannot be shared"
    -- Child order a :: copies ++ original, then move its two
    -- selected occurrences to the first two positions for contraction.
    let arrange <- shuffle (a :: a :: ys) c
      (0 :: ((List.range k).map (fun j => j+2) ++ [1] ++
       (List.range (ys.length - k)).map (fun j => j+2+k)))
    let prev := wrap
    wrap := fun p => prev (back (fields' (arrange p)))
    copies := a :: copies
  return (copies, wrap)

end Prover.Linear
