namespace Examples.Buffers
import Gnosis.Buffer

spec acquirePair
  limit 8
  def empty = heap []
  def single = heap [uninit 8]
  def both = heap [uninit 8, uninit 4]
  def releasing = heap [uninit 8, retired]
  def failed = heap [retired]
  def done = heap [retired, retired]

  requires empty
  invariant [empty, single, both, releasing, failed, done]
  ensures [0 at done, 1 at failed]

  (* Require both outcomes and a retry. No fairness assumption. *)
  witness 0 [bufferNew 8 = 1, bufferNew 4 = 2, bufferFree 2, bufferFree 1] returns 0 at done
  witness 0 [bufferNew 8 = 1, bufferNew 4 = ~1, bufferFree 1] returns 1 at failed
  witness 0 [bufferNew 8 = ~1, bufferNew 8 = 1, bufferNew 4 = ~1, bufferFree 1] returns 1 at failed
end
