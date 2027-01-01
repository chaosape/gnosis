namespace Examples.Drain

executions
  def full = [bufferNew 2 = 1, streamRead 0 1 2 = 2]
  def eof = runs [[]] full ++ [streamRead 0 1 2 = 1, streamRead 0 1 2 = 0,
    bufferFree 1] returns 0
  def error = runs [[]] full ++ [streamRead 0 1 2 = ~1, bufferFree 1] returns 1
  ensures casesRun : (eof and error)
end

helpers
  def receive = arguments h 2 takes [h]
    replies streamRead [~1, 0, 1, 2]
    case full [streamRead 0 h 2 = 2] returns 1 leaves [h]
    case short [streamRead 0 h 2 = 1] returns 1 leaves [h]
    case eof [streamRead 0 h 2 = 0] returns 0 leaves [h]
    case error [streamRead 0 h 2 = ~1] returns ~1 leaves [h]
  end
end

loops
  def consume = before [] buffers 2 start reserve
    replies bufferNew [~1, 1]
    replies streamRead [~1, 0, 1, 2]
    step reserve [bufferNew 2 = ~1] to reserve
    step reserve [bufferNew 2 = 1] to read
    step read via receive(1).full to read
    step read via receive(1).short to read
    step read via receive(1).eof to done
    step read via receive(1).error to done
    finish done after [bufferFree 1] returns count streamRead = ~1 mod i32
  end
  ensures cleanup : consume
end
