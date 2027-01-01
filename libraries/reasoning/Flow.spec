namespace Flow

(* R consequences of supplied contracts. The parameters are
   propositions about a fixed run, including its resource judgments. *)
def leads[P,Q] = P -> Q
def outcome[Ok,Error] = (Ok or Error)

theorem sequence[P,Q,R] : leads[P,Q] -> leads[Q,R] -> leads[P,R]
theorem consequence[A,P,Q,B] : leads[A,P] -> leads[P,Q] -> leads[Q,B] -> leads[A,B]
theorem fork[P,Q,R] : leads[P,Q] -> leads[P,R] -> leads[P,(Q and R)]
theorem handle[Ok,Error,Q] : leads[Ok,Q] -> leads[Error,Q] -> leads[outcome[Ok,Error],Q]
theorem continue[Ok,Error,Q] : leads[Ok,Q] -> leads[outcome[Ok,Error],outcome[Q,Error]]
theorem preserve[P] : leads[P,P]
theorem unreachable[P] : leads[bottom,P]
