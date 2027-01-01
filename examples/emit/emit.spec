namespace Examples.Emit

memory countdown
  limit 8
  def empty = runs 0 [] returns 0 clean
  def sent = runs 2 [streamPutInt 1 2 = 0, streamPutInt 1 1 = 0] returns 0 clean
  def refused = runs 2 [streamPutInt 1 2 = 0, streamPutInt 1 1 = ~1] returns 1 clean
  ensures results : (empty and (sent and refused))
end
