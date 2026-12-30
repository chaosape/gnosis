namespace Streams.Writer
import Gnosis.Stream

(* The count is the initialized part of allocation 1. Only accepted
   output is recorded. The caller retains the entire allocation. *)
spec drain
  forall buffer cap bytes calls tail out pending heap received accepted
  requires buffer = 1
  requires length bytes <= cap and cap < 9223372036854775808
  requires read heap buffer 0 (length bytes) = some bytes
  requires drains 0 bytes calls tail out pending

  ensures execution :
    runs buffer (length bytes) calls (if pending = [] then 0 else 1) tail
  ensures accounting :
    out ++ pending = bytes and
    (exists writes, onlyWrites writes and
      calls = writes ++ (if pending = [] then tail else report 0 :: tail))
  ensures resources :
    path cap calls heap received accepted tail heap received (accepted ++ out)
      (fun G H action =>
        { G ; [] |- action ** pack G } and
        { H ; [] |- action ** pack H })
end
