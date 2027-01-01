namespace Examples.Initial

(* First byte of the final argument. A refused write has its own status. *)
executions
  def missing = runs [[], [""], [any,""]] [] returns 1
  def accepted = runs [[prefix "A"], [any,prefix "A"]] [streamPutByte 1 65 = 0] returns 0
  def refused = runs [[prefix "A"], [any,prefix "A"]] [streamPutByte 1 65 = ~1] returns 2
  ensures output : (accepted and refused)
  ensures empty : missing
end
