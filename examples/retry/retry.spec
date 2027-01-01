namespace Examples.Retry

executions
  def once = runs [[]] [streamPutText 1 "OK" = 0, streamPutByte 1 10 = 0] returns 0
  ensures example : once
end

(* An error leaves the next byte unchanged. Only success advances.
   Permanent failure is allowed to prevent termination. *)
loops
  def writes = before [] start first
    replies streamPutByte [~1, 0]
    step first  [streamPutByte 1 79 = ~1] to first
    step first  [streamPutByte 1 79 = 0] to second
    step second [streamPutByte 1 75 = ~1] to second
    step second [streamPutByte 1 75 = 0] to newline
    step newline [streamPutByte 1 10 = ~1] to newline
    step newline [streamPutByte 1 10 = 0] to done
    finish done after [] returns 0
  end
  ensures retries : writes
end
