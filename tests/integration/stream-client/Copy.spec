namespace Example
import Gnosis.Stream

spec copy
  def ordered (n : nat) (cs : calls) (s : stream) : prop =
    allocationFailure 8 cs s
    or (n = 0 and bufferedInputs 8 0 1 cs s)
    or (0 < n and bufferedInputs 8 1 n cs s)

  (* A read or close error may set failed without stopping the writer. *)
  def accounted (s : stream) : prop =
    accepted s ++ pending s = received s and
      (not stopped s -> pending s = [])

  forall count calls io
  requires count < 2147483647
  requires ordered count calls io

  ensures status : runs count calls (if failed io then 1 else 0)
  ensures cleanup : { [] ; [] |- descriptorTrace calls }
  ensures buffers : memorySteps calls (received io) (accepted io)
    (fun G H action =>
      { G ; [] |- action ** pack G } and
      { H ; [] |- action ** pack H })
  ensures balance : accepted io ++ pending io = received io
  ensures drained : not stopped io -> accepted io = received io
end
