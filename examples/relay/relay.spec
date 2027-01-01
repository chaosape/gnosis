namespace Examples.Relay

executions
  def initial = [bufferNew 8 = 1, bufferNew 12 = 2, bufferNew 16 = 3]
  def success = runs [[]] initial ++ [streamPutByte 1 65 = 0, bufferFree 2,
    streamPutByte 1 10 = 0, bufferFree 1, bufferFree 3] returns 0
  def failure = runs [[]] initial ++ [streamPutByte 1 65 = ~1,
    streamPutByte 1 10 = ~1, bufferFree 2, bufferFree 1, bufferFree 3] returns 2
  ensures examples : (success and failure)
end

helpers
  def offer = arguments h k takes [h, k]
    replies streamPutByte [~1, 0]
    case accepted [streamPutByte 1 65 = 0, bufferFree k] returns 0 leaves [h]
    case failed [streamPutByte 1 65 = ~1] returns ~1 leaves [k, h]
  end
  def finish = arguments h 10 takes [h]
    replies streamPutByte [~1, 0]
    case accepted [streamPutByte 1 10 = 0, bufferFree h] returns 0 leaves []
    case failed [streamPutByte 1 10 = ~1] returns ~1 leaves [h]
  end
end

loops
  def relay = before [] buffers 16 start first
    replies streamPutByte [~1, 0]
    at first replies bufferNew [~1, 1]
    at second replies bufferNew [~1, 2]
    at third replies bufferNew [~1, 3]
    step first [bufferNew 8 = ~1] to first
    step first [bufferNew 8 = 1] to second
    step second [bufferNew 12 = ~1] to second
    step second [bufferNew 12 = 2] to third
    step third [bufferNew 16 = ~1] to third
    step third [bufferNew 16 = 3] to emit
    step emit via offer(1, 2).accepted via finish(1).accepted to done
    step emit via offer(1, 2).accepted via finish(1).failed [bufferFree 1] to done
    step emit via offer(1, 2).failed via finish(1).accepted [bufferFree 2] to done
    step emit via offer(1, 2).failed via finish(1).failed [bufferFree 2, bufferFree 1] to done
    finish done after [bufferFree 3] returns count streamPutByte = ~1 mod i32
  end
  ensures accounted : relay
end
