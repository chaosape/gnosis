namespace Examples.Frames

executions
  def initial = [bufferNew 8 = 1, bufferNew 12 = 2, bufferNew 16 = 3]
  def normal = runs [[]] initial ++ [streamPutByte 1 65 = 0, bufferFree 3,
    streamPutByte 1 10 = 0, bufferFree 1, bufferFree 2] returns 0
  def fallback = runs [[]] initial ++ [streamPutByte 1 65 = ~1, bufferFree 2,
    streamPutByte 1 10 = ~1, streamPutByte 1 10 = 0, bufferFree 3, bufferFree 1] returns 0
  ensures bothPaths : (normal and fallback)
end

helpers
  def send = arguments h 10 takes [h]
    replies streamPutByte [~1, 0]
    case failed [streamPutByte 1 10 = ~1] returns ~1 leaves [h]
    case accepted [streamPutByte 1 10 = 0, bufferFree h] returns 0 leaves []
  end
end

loops
  def transaction = before [] buffers 16 start first
    replies streamPutByte [~1, 0]
    at first replies bufferNew [~1, 1]
    at second replies bufferNew [~1, 2]
    at third replies bufferNew [~1, 3]
    step first [bufferNew 8 = ~1] to first
    step first [bufferNew 8 = 1] to second
    step second [bufferNew 12 = ~1] to second
    step second [bufferNew 12 = 2] to third
    step third [bufferNew 16 = ~1] to third
    step third [bufferNew 16 = 3] to choose
    step choose [streamPutByte 1 65 = 0, bufferFree 3] to primary
    step choose [streamPutByte 1 65 = ~1, bufferFree 2] to alternate
    step primary via send(1).failed to primary
    step primary via send(1).accepted [bufferFree 2] to done
    step alternate via send(3).failed to alternate
    step alternate via send(3).accepted [bufferFree 1] to done
    finish done after [] returns 0
  end
  ensures cleanup : transaction
end
