namespace Examples.Copy

executions
  def success = runs [[]] [bufferNew 2 = 1, streamRead 0 1 2 = 2,
    streamWrite 1 1 0 2 = 1, streamWrite 1 1 1 1 = 1, streamRead 0 1 2 = 1,
    bufferByte 1 0 = 255, streamPutByte 1 255 = 0, streamRead 0 1 2 = 0,
    bufferFree 1] returns 0
  def blocked = runs [[]] [bufferNew 2 = 1, streamRead 0 1 2 = 2,
    streamWrite 1 1 0 2 = 0, bufferFree 1] returns 1
  ensures samples : (success and blocked)
end

helpers
  def receive = arguments h 2 takes [h]
    replies streamRead [~1, 0, 1, 2]
    case full [streamRead 0 h 2 = 2] returns 2 leaves [h]
    case short [streamRead 0 h 2 = 1] returns 1 leaves [h]
    case eof [streamRead 0 h 2 = 0] returns 0 leaves [h]
    case error [streamRead 0 h 2 = ~1] returns ~1 leaves [h]
  end
end

loops
  def copy = before [] windows 2 start reserve
    replies bufferNew [~1, 1]
    replies streamRead [~1, 0, 1, 2]
    replies streamPutByte [~1, 0]
    at both replies streamWrite [~1, 0, 1, 2]
    at tail replies streamWrite [~1, 0, 1]
    step reserve [bufferNew 2 = ~1] to reserve
    step reserve [bufferNew 2 = 1] to read
    step read via receive(1).full to both
    step read via receive(1).short to single
    step read via receive(1).eof to done
    step read via receive(1).error to done
    step both [streamWrite 1 1 0 2 = 2] to read
    step both [streamWrite 1 1 0 2 = 1] to tail
    step both [streamWrite 1 1 0 2 = 0] to done
    step both [streamWrite 1 1 0 2 = ~1] to done
    step tail [streamWrite 1 1 1 1 = 1] to read
    step tail [streamWrite 1 1 1 1 = 0] to done
    step tail [streamWrite 1 1 1 1 = ~1] to done
    observe single bufferByte 1 0 as b [streamPutByte 1 b = 0] to read
    observe single bufferByte 1 0 as b [streamPutByte 1 b = ~1] to done
    finish done after [bufferFree 1]
      returns count [streamRead = ~1, streamWrite = ~1, streamWrite = 0, streamPutByte = ~1] mod i32
      conserves 0 to 1
      progress [bufferNew = ~1, streamRead = 1, streamRead = 2]
  end
  ensures safeCopy : copy
end
