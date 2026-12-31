namespace Gnosis.Cli

(* Columns distinguish no following argument, a following argument,
   and another character in the current option cluster. *)
spec Advance
  forall event : Event, ahead : Ahead
  ensures action = select event ahead
    columns [last, nextArg, nextChar]
    operand    => [leave, leave, leave]
    terminator => [stop, stop, stop]
    flag       => [takeOne, takeOne, continue]
    value      => [reject, takeTwo, reject]
    unknown    => [reject, reject, reject]
end
