namespace Streams.History
import Gnosis.Stream

(* A stopped transfer cannot be reported as successful. *)
def stopIsFailure (s : stream) : prop =
  stopped s -> failed s
