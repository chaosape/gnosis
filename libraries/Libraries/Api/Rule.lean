import Libraries.Api.Clauses

namespace Gnosis.Libraries.Api
open Object

/- Name the existentially bound variables in one unary clause. This
expands only to typed de Bruijn variables and Body.someValue. -/
scoped macro "ruleFor " q:ident " with " xs:ident+ " => " b:term : term => do
  let mut args := #[]
  let mut i <- `(Logic.HigherOrder.Var.here)
  let mut g <- `([U])
  let mut clause := b
  for _ in xs do
    args := args.push (<- `(Api.Expr.var $i))
    i <- `(Logic.HigherOrder.Var.there $i)
    g <- `(U :: $g)
  args := (args.push (<- `(Api.Expr.var $i))).reverse
  let names := #[q] ++ xs
  for x in names.reverse, a in args.reverse do
    clause <- `((fun ($x : Api.Expr $g) => $clause) $a)
  for _ in xs do
    clause <- `(Api.Body.someValue $clause)
  return clause

end Gnosis.Libraries.Api
