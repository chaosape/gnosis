namespace Examples.Retry.Output
api [ready, afterO, afterK, complete]
  initial ready
  operation send : [i32, i64] -> i32
  step sendO : ready send 1 79 = 0 to afterO
  step sendK : afterO send 1 75 = 0 to afterK
  step finish : afterK send 1 10 = 0 to complete
  step retryO : ready send 1 79 = ~1 to ready
  step retryK : afterO send 1 75 = ~1 to afterO
  step retryEnd : afterK send 1 10 = ~1 to afterK

  def delayed = path [sendO, retryK, sendK, finish] to complete
  ensures possible : delayed
end
